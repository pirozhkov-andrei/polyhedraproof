import K12.Statement
import K12.Interface
import K12.Defs.Surface
import K12.Steps.Bridge
import K12.Steps.Orientability
import K12.Steps.Relabel
import K12.Steps.GeneralPosition
import K12.Steps.Gauge

/-!
# Theorem A, conditional on Proposition B

`PropB` (`K12/Statement.lean`) is what the computation established (paper: Proposition B): the
59 formulas `Φ_T` with gauge face 1 emitted by the encoder are unsatisfiable. `theoremA`
derives the non-existence of the surfaces of Theorem A from it (paper: cor:conditional).
-/

namespace K12

/-- **Theorem A** (conditional on Proposition B): there are no twelve simple planar polygons with
pairwise distinct supporting planes, any two of whose closed regions meet in a single common
side, every side being shared (see `K12.Surface12`). -/
theorem theoremA (hB : PropB) : ¬ Nonempty Surface12 := by
  rintro ⟨S⟩
  -- lem:inducedmap, lem:bridge: a realization of the map of corner triples
  obtain ⟨T, q, hR⟩ := SurfaceN.exists_realization S (by norm_num)
  -- prop:euler / lem:oriented: the map is orientable; thm:59: it is one of the 59
  obtain ⟨k, π, hk⟩ := caseList T hR.orientable
  have hR' : IsRealization (mapOf k) (q ∘ π.symm) := hk ▸ hR.relabel π
  -- lem:onereflex, thm:genpos
  obtain ⟨q₁, hw₁, hG₁⟩ := hR'.toWeak.exists_generalPosition
  -- cor:gauge
  obtain ⟨q₂, hw₂, hG₂, hg₂⟩ := exists_gauged hw₁ hG₁
  -- thm:necessity, contradicting Proposition B
  exact hB k (satisfiable_of_weakRealization k q₂ hw₂ hG₂ hg₂)

end K12
