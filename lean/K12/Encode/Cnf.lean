/-!
# CNF formulas, assignments and canonical DIMACS

The data type the encoder emits and the canonical DIMACS writer of `docs/SPECIFICATION.md`
§3.1 (port of `packages/neighbourly/src/neighbourly/cnf/dimacs.py`).

* A literal is a nonzero `Int`; its variable is `l.natAbs`, positive literals are true when the
  variable is.
* A clause is a `List Int`, literals in emission order (the encoder never reorders them).
* A `Cnf` is the number of variables and the clauses in emission order.

The semantics (`Cnf.Eval`, `Cnf.Satisfiable`) quantifies over all assignments `Nat → Bool`;
variables outside `1..numVars` play no role in a formula whose literals are in range.

Only Lean core is imported, so that the encoder builds quickly.
-/

namespace K12.Encode

/-- A clause: literals in order (a literal is a nonzero integer, `-v` the negation of `v`). -/
abbrev Clause := List Int

/-- A CNF formula: the number of variables and the clauses in emission order. -/
structure Cnf where
  /-- The `V` of the DIMACS header: variables are `1..numVars`. -/
  numVars : Nat
  /-- The clauses, in emission order. -/
  clauses : Array Clause
  deriving Inhabited

/-- An assignment of truth values to variables (variable `0` is unused). -/
abbrev Assignment := Nat → Bool

/-- The truth value of a literal: `l > 0` is variable `l`, `l < 0` is the negation of
variable `-l`. (`0` is not a literal; it evaluates as the negation of variable `0`.) -/
def litValue (τ : Assignment) (l : Int) : Bool :=
  if 0 < l then τ l.toNat else !τ l.natAbs

/-- A clause holds when one of its literals is true (the empty clause never holds). -/
def Clause.Eval (τ : Assignment) (c : Clause) : Prop :=
  ∃ l ∈ c, litValue τ l = true

/-- Every clause holds. -/
def Cnf.Eval (τ : Assignment) (F : Cnf) : Prop :=
  ∀ c ∈ F.clauses, Clause.Eval τ c

/-- Some assignment makes every clause true. -/
def Cnf.Satisfiable (F : Cnf) : Prop :=
  ∃ τ : Assignment, F.Eval τ

/-- One clause line of canonical DIMACS: the literals joined by one space, then ` 0\n`
(the empty clause is ` 0\n`). -/
def clauseLine : Clause → String
  | [] => " 0\n"
  | l :: c => c.foldl (fun acc l => acc ++ " " ++ toString l) (toString l) ++ " 0\n"

/-- Canonical DIMACS bytes (specification §3.1): `p cnf V M\n` and one line per clause,
in order, nothing simplified. -/
def Cnf.toDimacs (F : Cnf) : String :=
  F.clauses.foldl (fun acc c => acc ++ clauseLine c)
    ("p cnf " ++ toString F.numVars ++ " " ++ toString F.clauses.size ++ "\n")

end K12.Encode
