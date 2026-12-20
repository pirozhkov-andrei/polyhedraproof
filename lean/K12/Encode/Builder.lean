import Std.Data.HashMap
import K12.Encode.Cnf

/-!
# The clause builder and the gate encodings

Port of `neighbourly/cnf/builder.py` and `neighbourly/cnf/encodings.py`. Every detail that
changes the bytes is reproduced:

* variables are numbered `1, 2, …` in allocation order;
* `addClause` removes repeated literals keeping the first occurrence (Python
  `dict.fromkeys`) and drops a clause containing a literal and its negation;
* `forbid lits bits` is the clause `[if bit then -l else l]`;
* `forbidOdd lits rhs` forbids, in `itertools.product((0,1), repeat=k)` order, every bit
  vector whose parity differs from `rhs`;
* `assertXor` cuts a chain longer than `XOR_CHUNK = 4`: the first three literals are replaced
  by a fresh helper (allocated, then its four clauses with the helper last), the helper goes
  in front of the rest;
* `defineXor` returns a single literal unchanged, otherwise allocates the output first and
  asserts `lits ++ [out]` with parity `0`;
* `defineAnd` allocates the output and emits `[-o,a]`, `[-o,b]`, `[o,-a,-b]`.

Besides the clauses, the state records for every variable a closed Boolean expression `BExpr`
over the bracket bits and the face orientation bits (its *definition*), and a memo table
from the named variables of the encoder (`Role`) to their literals. Neither affects the
emitted formula; they are what the soundness proof (`K12.Encode.Sound`) evaluates. A memo
lookup of a missing name creates the variable (`memoize`); in the encoder every lookup that
Python performs as a plain dictionary access hits, so this only matters for the proof.
-/

namespace K12.Encode

/-- A closed Boolean expression over the bracket bits `x a b c d` (sorted 4-tuples) and the
face orientation bits `s f`: the definition of an encoder variable. -/
inductive BExpr where
  | ff
  | bracket (a b c d : Nat)
  | orient (f : Nat)
  | neg (e : BExpr)
  | xor (e₁ e₂ : BExpr)
  | and (e₁ e₂ : BExpr)
  deriving Inhabited

/-- The named variables of the encoder (the keys of the Python dictionaries). -/
inductive Role where
  /-- `X_{abcd}` for `a < b < c < d`. -/
  | bracket (a b c d : Nat)
  /-- `o^{ij}_{kl}` for `i < j`, `k < l`. -/
  | order (i j k l : Nat)
  /-- `d^b_{xy}` for `x < y`. -/
  | cut (b x y : Nat)
  /-- `OnB(a,b;p)` for `a < b`. -/
  | onb (a b p : Nat)
  /-- the turn variable of the corner `(a,b)` of `f`, `(a,b)` in link-cycle order. -/
  | turn (f a b : Nat)
  /-- `s_f`. -/
  | orient (f : Nat)
  deriving DecidableEq, Hashable

/-- The builder state: variable definitions (variable `v` is `defs[v-1]`), clauses, memo. -/
structure St where
  defs : Array BExpr
  clauses : Array Clause
  memo : Std.HashMap Role Int

namespace St

/-- The empty builder. -/
def empty : St := ⟨#[], #[], {}⟩

/-- Allocate the next variable, defined by `e`. -/
def newVar (st : St) (e : BExpr) : Int × St :=
  ((st.defs.size + 1 : Nat), { st with defs := st.defs.push e })

/-- The definition of a literal as an expression. -/
def litExpr (st : St) (l : Int) : BExpr :=
  if 0 < l then st.defs.getD (l.toNat - 1) .ff else .neg (st.defs.getD (l.natAbs - 1) .ff)

/-- `dedup` with the kept entries so far, reversed. -/
def dedupAux : List Int → List Int → List Int
  | [], seen => seen.reverse
  | a :: l, seen => if seen.contains a then dedupAux l seen else dedupAux l (a :: seen)

/-- Remove repeated entries keeping the first occurrence (Python `dict.fromkeys`). -/
def dedup (l : List Int) : List Int := dedupAux l []

/-- Append a clause; repeated literals collapse, a tautology is dropped. -/
def addClause (st : St) (lits : List Int) : St :=
  let c := dedup lits
  if c.any (fun l => c.contains (-l)) then st else { st with clauses := st.clauses.push c }

/-- Forbid the assignment `bits` to `lits`. -/
def forbid (st : St) (lits : List Int) (bits : List Bool) : St :=
  st.addClause (List.zipWith (fun l b => if b then -l else l) lits bits)

end St

/-- `itertools.product((0, 1), repeat=k)`: all bit vectors of length `k`, lexicographically. -/
def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => ((allBits k).map (false :: ·)) ++ ((allBits k).map (true :: ·))

/-- The parity of a bit vector. -/
def parity (bits : List Bool) : Bool := bits.foldr (fun b acc => b ^^ acc) false

/-- The XOR of a list of expressions. -/
def xorExpr (es : List BExpr) : BExpr := es.foldr .xor .ff

namespace St

/-- Forbid every assignment of `lits` whose parity differs from `rhs`, one clause each. -/
def forbidOdd (st : St) (lits : List Int) (rhs : Bool) : St :=
  (allBits lits.length).foldl
    (fun st bits => if parity bits != rhs then st.forbid lits bits else st) st

/-- Assert that the XOR of `lits` is `rhs`, cutting chains longer than four. -/
def assertXor (st : St) : List Int → Bool → St
  | a :: b :: c :: d :: e :: rest, rhs =>
    let r := st.newVar (xorExpr [st.litExpr a, st.litExpr b, st.litExpr c])
    let st := r.2.forbidOdd [a, b, c, r.1] false
    assertXor st (r.1 :: d :: e :: rest) rhs
  | lits, rhs => st.forbidOdd lits rhs
termination_by lits => lits.length

/-- A variable equal to the XOR of `lits`; a single literal is returned unchanged. -/
def defineXor (st : St) (lits : List Int) : Int × St :=
  match lits with
  | [l] => (l, st)
  | _ =>
    let r := st.newVar (xorExpr (lits.map st.litExpr))
    (r.1, r.2.assertXor (lits ++ [r.1]) false)

/-- A fresh variable equal to the conjunction of two literals (three Tseitin clauses). -/
def defineAnd (st : St) (a b : Int) : Int × St :=
  let r := st.newVar (.and (st.litExpr a) (st.litExpr b))
  let o := r.1
  (o, ((r.2.addClause [-o, a]).addClause [-o, b]).addClause [o, -a, -b])

/-- The literal of a named variable; if it does not exist yet, `create` makes it. -/
def memoize (st : St) (r : Role) (create : St → Int × St) : Int × St :=
  match st.memo[r]? with
  | some l => (l, st)
  | none =>
    let p := create st
    (p.1, { p.2 with memo := p.2.memo.insert r p.1 })

/-- The formula built so far. -/
def toCnf (st : St) : Cnf := ⟨st.defs.size, st.clauses⟩

end St

end K12.Encode
