import K12.Statement

/-!
# Challenge for `lake comparator`

The two final theorems, stated from the definitions of `K12/Statement.lean` alone, with `sorry`
for the proofs. `lake comparator` (configuration `comparator.json`) checks that
`K12.TheoremAArticle` proves exactly these statements, with no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`, and that the kernel (with `--paranoid`, also the external
kernels shipped with Lean) accepts the proofs. See `README.md`, "Independent check".
-/

theorem K12.theoremA (hB : K12.PropB) : ¬ Nonempty K12.Surface12 := sorry

theorem K12.theoremA_article (hB : K12.PropB) : ¬ Nonempty K12.PolyhedralSurface12 := sorry
