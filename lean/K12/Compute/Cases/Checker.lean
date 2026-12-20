import K12.Encode.Data59

/-!
# The case-list certificate checker (paper thm:59, "Recomputing the representatives")

A Boolean checker, in core Lean only, for the certificate tree of the framed search with a
minimal-key framing (`lean/scripts/gen_cases.c`, keys in `K12/Cases/Oriented.lean`); its soundness
is proved in `K12/Cases/Sound.lean`, and it is run by the kernel (`decide +kernel`) on the shards
`K12/Compute/Cases/Shard*.lean`.

**State.** A table packed into one natural number, one 4-bit field per entry: field
`idx 0 v x` holds `y + 1` when `(v, x, y)` is a placed oriented triple (`y = σ_v(x)`, the
successor of `x` in the link of `v`), field `idx 1 v y` holds `x + 1` for the same triple (the
predecessor), and `0` means "not yet known". Labels are `0..11`.

**Certificate.** A tree (`Cert`):
* `B p kids`: branch on the ordered pair `(a, b) = (p / 12, p % 12)`; the children are, in
  increasing order, the third labels `c` with `valid t a b c`, each with its subtree;
* `L k p pinv`: every ordered pair is covered; `p` (with inverse `pinv`) relabels the map of the
  table to map `k` of the release (`Encode.maps59 k`);
* `P f`: the flag `f` has a smaller key than the standard flag (pruned by minimality);
* `D j`: the subtree is shard `j`, checked separately (`sh j t`).

All recursion is structural (on fuel or on small counters), as required by the kernel.
-/

namespace K12.Cases

/-- Field `i` (4 bits) of the packed table `t`. -/
def get (t i : Nat) : Nat := (t >>> (4 * i)) &&& 15

/-- Write `w` into field `i` (by `|||`, so the field must be `0` or already `w`). -/
def put (t i w : Nat) : Nat := t ||| (w <<< (4 * i))

/-- The field of table `d` (`0`: successors, `1`: predecessors) for link `v` at `x`. -/
def idx (d v x : Nat) : Nat := 144 * d + 12 * v + x

/-- The entry for `σ_v(p)` is free or already `q`. -/
def fieldOk (t v p q : Nat) : Bool :=
  let g := get t (idx 0 v p); g == 0 || g == q + 1

/-- Walking from `x` along the known successors in the link of `v`, at most `fuel` steps,
reaches `p`. -/
def reaches (t v p : Nat) : Nat → Nat → Bool
  | 0, x => x == p
  | fuel + 1, x => x == p || (let g := get t (idx 0 v x); g != 0 && reaches t v p fuel (g - 1))

/-- The oriented triple `(a, b, c)` may be added: distinct labels, the three pairs free or
already equal, and none of the three link walks closes a cycle of length at most 10. -/
def valid (t a b c : Nat) : Bool :=
  c != a && c != b && fieldOk t a b c && fieldOk t b c a && fieldOk t c a b &&
  !reaches t a b 9 c && !reaches t b c 9 a && !reaches t c a 9 b

/-- Record `σ_v(p) = q` (successor and predecessor fields). -/
def place1 (t v p q : Nat) : Nat := put (put t (idx 0 v p) (q + 1)) (idx 1 v q) (p + 1)

/-- Place the oriented triple `(a, b, c)` with its rotations. -/
def place (t a b c : Nat) : Nat := place1 (place1 (place1 t a b c) b c a) c a b

/-- Place `(0, i, i + 1)` for `i = k, …, 1`. -/
def initAux : Nat → Nat → Nat
  | 0, t => t
  | k + 1, t => initAux k (place t 0 (k + 1) (k + 2))

/-- The initial table: the triples `(0, i, i + 1)`, `i = 1..10`, and `(0, 11, 1)` (the framing
of the link of label `0`). -/
def init : Nat := place (initAux 10 0) 0 11 1

/-- All `σ_a(b)`, `a ≠ b < 12`, are known: field `i` for `i < k`. -/
def completeAux (t : Nat) : Nat → Bool
  | 0 => true
  | i + 1 => (i / 12 == i % 12 || get t i != 0) && completeAux t i

def complete (t : Nat) : Bool := completeAux t 144

/-- Field of table `d` for link `v` at `x` (`0` or label + 1). -/
def step (t d v x : Nat) : Nat := get t (idx d v x)

/-- Walking from `x` (position `j`) along table `d` in link `v`, the position of `w`
(`0` if not found within `fuel` steps). -/
def pos (t d v w : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, x, j =>
    if x == w then j else
      let g := step t d v x
      if g == 0 then 0 else pos t d v w fuel (g - 1) (j + 1)

/-- The known prefix of the key of the flag `(v, s)` in direction `d`, continuing from `w`. -/
def keyAux (t d v s : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, w =>
    let g := step t d s w
    if g == 0 then [] else
      let p := pos t d v (g - 1) 11 s 1
      if p == 0 then [] else p :: keyAux t d v s fuel (g - 1)

/-- The known prefix of the key of the flag `(v, s)` read in table `d`: the positions, in the
framing given by the link of `v` from `s`, of the labels following `σ_v⁻¹(s)` in the link of
`s`. -/
def key (t v s d : Nat) : List Nat :=
  let u := step t (1 - d) v s
  if u == 0 then [] else keyAux t d v s 8 (u - 1)

/-- Strictly smaller at the first index where both lists have entries and differ. -/
def lexLt : List Nat → List Nat → Bool
  | x :: xs, y :: ys => x < y || (x == y && lexLt xs ys)
  | _, _ => false

/-- The prune witness `f = 2 (12 v + s) + e` (`e = 1`: forward direction, table `0`). -/
def pruneOk (t f : Nat) : Bool :=
  let e := f % 2
  let vs := f / 2
  vs / 12 != vs % 12 && vs / 12 < 12 && lexLt (key t (vs / 12) (vs % 12) (1 - e)) (key t 0 1 0)

/-! ### Leaves: the isomorphism witness -/

/-- `p` is a permutation of `0..11` with inverse `pinv`. -/
def permOk (p pinv : List Nat) : Bool :=
  p.length == 12 && pinv.length == 12 &&
  (List.range 12).all fun i => p.getD i 0 < 12 && pinv.getD (p.getD i 0) 0 == i &&
    pinv.getD i 0 < 12 && p.getD (pinv.getD i 0) 0 == i

/-- Every oriented triple `(a, b, σ_a(b))` of the table is, relabelled by `p`, a vertex of the
map `m` (faces `1..12`). -/
def fwdOk (t : Nat) (m : Encode.MapData) (p : List Nat) : Bool :=
  (List.range 144).all fun i =>
    i / 12 == i % 12 ||
      m.isReal (p.getD (i / 12) 0 + 1) (p.getD (i % 12) 0 + 1) (p.getD (get t i - 1) 0 + 1)

/-- Every vertex of `m`, relabelled by `pinv`, is a triple of the table in one of its two
cyclic orders. -/
def bwdOk (t : Nat) (m : Encode.MapData) (pinv : List Nat) : Bool :=
  m.triples.all fun tr =>
    let x := pinv.getD (tr.1 - 1) 0
    let y := pinv.getD (tr.2.1 - 1) 0
    let z := pinv.getD (tr.2.2 - 1) 0
    get t (idx 0 x y) == z + 1 || get t (idx 0 x z) == y + 1

def leafOk (t k : Nat) (p pinv : List Nat) : Bool :=
  k < 59 && complete t && permOk p pinv &&
    fwdOk t (Encode.mapList.getD k default) p && bwdOk t (Encode.mapList.getD k default) pinv

/-! ### The tree -/

/-- The certificate tree. -/
inductive Cert where
  | B (p : Nat) (kids : List Cert)
  | L (k : Nat) (p pinv : List Nat)
  | P (f : Nat)
  | D (j : Nat)

/-- The children of a branch on `(a, b)`: the third labels `c = c₀, …, c₀ + k - 1` in order;
each valid `c` consumes one subtree. -/
def kidsLoop (f : Nat → Cert → Bool) (t a b : Nat) : Nat → Nat → List Cert → Bool
  | 0, _, kids => kids.isEmpty
  | k + 1, c, kids =>
    if valid t a b c then
      match kids with
      | [] => false
      | x :: xs => f (place t a b c) x && kidsLoop f t a b k (c + 1) xs
    else kidsLoop f t a b k (c + 1) kids

/-- Check a certificate tree from the table `t`; `sh j t` decides the delegated shard `j`. -/
def check (sh : Nat → Nat → Bool) : Nat → Nat → Cert → Bool
  | 0, _, _ => false
  | fuel + 1, t, c =>
    match c with
    | .B p kids =>
      p / 12 != p % 12 && p < 144 && kidsLoop (check sh fuel) t (p / 12) (p % 12) 12 0 kids
    | .L k p pinv => leafOk t k p pinv
    | .P f => pruneOk t f
    | .D j => sh j t

/-- No delegation (used inside shards). -/
def noShards : Nat → Nat → Bool := fun _ _ => false

end K12.Cases
