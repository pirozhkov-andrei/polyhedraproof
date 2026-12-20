module

public import K12.Defs.Map
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Powerset

/-!
# Sanity checks: the definitions are not vacuous

The tetrahedron's map — all four 3-subsets of four labels — is a neighbourly map on 4 faces,
and it is orientable. The tetrahedron itself satisfies the hypotheses of Theorem A with four
faces (`tetrahedron_surface` in `K12/Polygon/Tetrahedron.lean`), so `SurfaceN` is not vacuous.
-/

@[expose] public section

namespace K12

/-- The link permutation used for `K₄`: the others of `f`, cyclically in increasing order. -/
def k4List : Fin 4 → List (Fin 4)
  | 0 => [1, 2, 3]
  | 1 => [0, 2, 3]
  | 2 => [0, 1, 3]
  | 3 => [0, 1, 2]

/-- The link permutation used for `K₄`: the others of `f`, cyclically in increasing order. -/
def k4Link (f : Fin 4) : Equiv.Perm (Fin 4) := (k4List f).formPerm

/-- The neighbourly map of the tetrahedron. -/
def tetrahedronMap : NeighbourlyMap 4 where
  four_le := le_refl 4
  triples := Finset.powersetCard 3 Finset.univ
  card_eq_three t ht := (Finset.mem_powersetCard.mp ht).2
  m1 := by decide
  m2 f := by
    refine ⟨k4Link f, ?_, ?_⟩
    · have hnd : (k4List f).Nodup := by revert f; decide
      have hset : {a | a ∈ k4List f} = {x : Fin 4 | x ≠ f} := by
        ext x
        show x ∈ k4List f ↔ x ≠ f
        revert x f; decide
      exact hset ▸ hnd.isCycleOn_formPerm
    · revert f
      decide

/-- A coherent orientation of the tetrahedron (with rotations). -/
def k4Oriented : List (Fin 4 × Fin 4 × Fin 4) :=
  [(1, 2, 3), (2, 3, 1), (3, 1, 2), (0, 3, 2), (3, 2, 0), (2, 0, 3),
   (0, 1, 3), (1, 3, 0), (3, 0, 1), (0, 2, 1), (2, 1, 0), (1, 0, 2)]

set_option synthInstance.maxSize 1000 in
/-- The tetrahedron's map is orientable. -/
theorem tetrahedronMap_orientable : tetrahedronMap.Orientable := by
  refine ⟨fun a b c => (a, b, c) ∈ k4Oriented, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · show ∀ t ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 4)), ∃ a b c : Fin 4,
      t = {a, b, c} ∧ (a, b, c) ∈ k4Oriented ∧ (a, c, b) ∉ k4Oriented
    decide
  · intro a b hab
    have h : ∀ a b : Fin 4, a ≠ b → ∃ c, (a, b, c) ∈ k4Oriented ∧
        ∀ c', (a, b, c') ∈ k4Oriented → c' = c := by decide
    obtain ⟨c, hc, hu⟩ := h a b hab
    exact ⟨c, hc, hu⟩

end K12

end
