module

public import K12.Polyhedron.Basic
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import Mathlib.Geometry.Euclidean.Projection
/-!
# The 2-manifold property: every rim point lies in a second face (BLUEPRINT step 3)

The first use of `IsSurface` (BLUEPRINT, "From the article's statement to `Surface12`", step 3;
the second is `K12/Polyhedron/Third.lean`, step 3′).
If a point `x` of the rim of `F^f` lay in no other face, then near `x` the surface would be
`F^f`, a subset of the plane `H_f`. A neighbourhood of `x` in the surface is homeomorphic to
`ℝ²`; read in the plane, by invariance of domain (Tau Ceti
`IsOpen.image_of_continuousOn_of_injOn`) it is open in `H_f`. So `x` would be an interior point of
`F^f` in `H_f`, whereas the rim is the frontier of `F^f` in `H_f` (`Polygon.frontier_regionIn`).
-/

@[expose] public section

noncomputable section

namespace K12

open Set

namespace PolyhedralSurface

variable {n : ℕ} (S : PolyhedralSurface n)

/-- **Every point of the rim of a face lies in another face** (the 2-manifold property;
paper: proof of Theorem A, "the surface is closed, so every side of a polygon is its
intersection with another polygon"). -/
theorem exists_other_face {f : Fin n} {x : Pt} (hx : x ∈ (S.face f).rim) :
    ∃ g, g ≠ f ∧ x ∈ (S.face g).carrier := by
  by_contra! hno
  set D := S.face f with hD
  have hxF : x ∈ D.carrier := D.rim_subset_carrier hx
  have hxH : x ∈ D.plane := D.carrier_subset_plane hxF
  -- the other faces form a closed set missing `x`
  set C : Set Pt := ⋃ g, ⋃ (_ : g ≠ f), (S.face g).carrier with hCdef
  have hC : IsClosed C :=
    isClosed_iUnion_of_finite fun g => isClosed_iUnion_of_finite fun _ =>
      (S.face g).isClosed_carrier
  have hxC : x ∉ C := by
    simp only [hCdef, mem_iUnion]
    rintro ⟨g, hg, hxg⟩
    exact hno g hg hxg
  have hloc : ∀ y ∈ (⋃ g, (S.face g).carrier), y ∉ C → y ∈ D.carrier := by
    intro y hy hyC
    obtain ⟨g, hg⟩ := mem_iUnion.mp hy
    by_cases hgf : g = f
    · subst hgf; exact hg
    · exact absurd (mem_iUnion₂.mpr ⟨g, hgf, hg⟩) hyC
  obtain ⟨U, -, hxU, ⟨e⟩⟩ := S.isSurface x (mem_iUnion.mpr ⟨f, hxF⟩)
  have : Nonempty D.plane := ⟨⟨x, hxH⟩⟩
  let P : Pt →ᴬ[ℝ] D.plane := EuclideanGeometry.orthogonalProjection D.plane
  let ψ : D.plane.direction ≃ₜ D.plane :=
    (AffineIsometryEquiv.vaddConst ℝ (⟨x, hxH⟩ : D.plane)).toHomeomorph
  let G : EuclideanSpace ℝ (Fin 2) → D.plane.direction := fun z => ψ.symm (P (e.symm z : Pt))
  set W : Set (EuclideanSpace ℝ (Fin 2)) := e '' {y | (y : Pt) ∉ C} with hWdef
  have hW : IsOpen W := e.isOpenMap _ (hC.isOpen_compl.preimage continuous_subtypeVal)
  have hWmem : ∀ z ∈ W, (e.symm z : Pt) ∈ D.carrier := by
    rintro _ ⟨y, hy, rfl⟩
    rw [e.symm_apply_apply]
    exact hloc _ y.2.2 hy
  have hG : Continuous G :=
    ψ.symm.continuous.comp (P.continuous.comp (continuous_subtypeVal.comp e.symm.continuous))
  have hPid : ∀ z ∈ W, (P (e.symm z : Pt) : Pt) = e.symm z := fun z hz => by
    rw [EuclideanGeometry.orthogonalProjection_eq_self_iff]
    exact D.carrier_subset_plane (hWmem z hz)
  have hinj : InjOn G W := by
    intro z hz z' hz' h
    have h1 : P (e.symm z : Pt) = P (e.symm z' : Pt) := ψ.symm.injective h
    have h2 : (e.symm z : Pt) = e.symm z' := by rw [← hPid z hz, ← hPid z' hz', h1]
    exact e.symm.injective (Subtype.ext h2)
  have hopen : IsOpen (G '' W) :=
    hW.image_of_continuousOn_of_injOn (E := EuclideanSpace ℝ (Fin 2))
      (F := D.plane.direction) hG.continuousOn hinj
      (by rw [finrank_euclideanSpace_fin, D.plane_finrank])
  -- the open set `ψ '' (G '' W)` of the plane contains `x` and lies in the face
  set A : Set D.plane := ψ '' (G '' W) with hAdef
  have hA : IsOpen A := ψ.isOpenMap _ hopen
  have hAsub : A ⊆ ((↑) : D.plane → Pt) ⁻¹' D.carrier := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    show ((ψ (ψ.symm (P (e.symm z : Pt))) : D.plane) : Pt) ∈ D.carrier
    rw [ψ.apply_symm_apply, hPid z hz]
    exact hWmem z hz
  have hxA : (⟨x, hxH⟩ : D.plane) ∈ A := by
    have hxS : x ∈ U ∩ ⋃ g, (S.face g).carrier := ⟨hxU, mem_iUnion.mpr ⟨f, hxF⟩⟩
    refine ⟨G (e ⟨x, hxS⟩), ⟨e ⟨x, hxS⟩, ⟨⟨x, hxS⟩, hxC, rfl⟩, rfl⟩, ?_⟩
    show ψ (ψ.symm (P (e.symm (e ⟨x, hxS⟩) : Pt))) = _
    rw [ψ.apply_symm_apply, e.symm_apply_apply]
    exact Subtype.ext ((EuclideanGeometry.orthogonalProjection_eq_self_iff).mpr hxH)
  have hint : (⟨x, hxH⟩ : D.plane) ∈ interior (((↑) : D.plane → Pt) ⁻¹' D.carrier) :=
    interior_maximal hAsub hA hxA
  have hfr := Polygon.frontier_regionIn D.plane_finrank D.mem_plane D.simple
  have hxfr : (⟨x, hxH⟩ : D.plane) ∈ frontier (((↑) : D.plane → Pt) ⁻¹' D.carrier) := by
    rw [PolygonalDisk.carrier_eq, hfr]
    exact hx
  exact hxfr.2 hint

end PolyhedralSurface

end K12

end

end
