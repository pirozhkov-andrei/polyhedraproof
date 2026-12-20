import K12.Defs.Polyhedron
import K12.Encode.Formula
import K12.Encode.Data59

/-!
# The statement: what a reader checks

This file and what it imports are the definitions a reader has to trust as written: the definitions
in the statements of `K12.theoremA_article` and `K12.theoremA`, and `PropB`, the hypothesis. The
proofs are elsewhere; `Challenge.lean` states the two theorems with `sorry` from this file alone,
for `lake comparator`.

* `K12.PolyhedralSurface12` (`K12/Defs/Polyhedron.lean`): the hypotheses of the article's
  Theorem A; `K12.Surface12` (`K12/Defs/Surface.lean`): their intermediate form.
* `K12.PropB`: Proposition B for the formulas of the Lean encoder (`K12/Encode/Formula.lean`,
  with the map data `K12/Encode/Data59.lean`), whose satisfiability is defined in
  `K12/Encode/Cnf.lean`. The encoder and the map data need not be compared with the article:
  the proof is about exactly these formulas, and `lean/scripts/check_hashes.sh` checks that they
  are the formulas of release v1.0.0.
-/

namespace K12

/-- **Proposition B**: the 59 formulas emitted by `Encode.formula` (gauge face 1) are
unsatisfiable. `lean/scripts/check_hashes.sh` checks that they are the formulas of release
v1.0.0. -/
def PropB : Prop := ∀ k : Fin 59, ¬ (Encode.formula (Encode.maps59 k) 1).Satisfiable

end K12
