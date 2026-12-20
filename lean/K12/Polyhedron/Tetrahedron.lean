module

public import K12.Polyhedron.Straight
public import K12.Polygon.Tetrahedron
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Geometry.Manifold.Instances.Sphere
/-!
# Non-vacuity of the article's hypotheses: the tetrahedron

* `SurfaceN.toPolyhedralSurface`: polygons satisfying the hypotheses `SurfaceN n` whose union is a
  surface (`IsSurface`) form a `PolyhedralSurface n`: `F^f ∩ F^g` is a side of both polygons, a
  non-degenerate segment on both rims.
* `isSurface_of_homeomorph_sphere`: a subset of `ℝ³` that a homeomorphism of `ℝ³` maps onto the
  unit sphere is a surface (stereographic projection from the antipode, Mathlib
  `stereographic'`).
* The four faces of the tetrahedron `conv(0, e₁, e₂, e₃)` form the frontier of the convex body
  `{all barycentric coordinates ≥ 0}`, which Mathlib's `gaugeRescaleHomeomorph` maps onto the unit
  sphere. Hence `tetrahedron_polyhedralSurface : Nonempty (PolyhedralSurface 4)`.
-/

@[expose] public section

noncomputable section

namespace K12

open Set Filter Topology Metric

/-! ### From `SurfaceN` to `PolyhedralSurface` -/

namespace SurfaceN

variable {n : ℕ} (S : SurfaceN n)

/-- The face `f` of `S` as a polygonal disk. -/
def disk (f : Fin n) : PolygonalDisk :=
  ⟨S.nv f, S.poly f, S.plane f, S.plane_finrank f, S.mem_plane f, S.simple f⟩

theorem disk_carrier (f : Fin n) : (S.disk f).carrier = S.face f := rfl

/-- **Polygons satisfying `SurfaceN` whose union is a surface form a surface as in the
article's Theorem A.** -/
def toPolyhedralSurface (hS : IsSurface S.carrier) : PolyhedralSurface n where
  face := S.disk
  plane_ne := S.plane_ne
  isSurface := hS
  inter f g hfg := by
    obtain ⟨i, j, hi, hj⟩ := S.inter f g hfg
    have hseg := (S.poly f).edgeSet_eq_segment i
    refine ⟨S.poly f i, S.poly f (finRotate (S.nv f) i), (S.simple f).hasNondegenerateEdges i,
      ?_, ?_, ?_⟩
    · rw [← hseg]; exact subset_iUnion (fun k => (S.poly f).edgeSet ℝ k) i
    · rw [← hseg, ← hj]; exact subset_iUnion (fun k => (S.poly g).edgeSet ℝ k) j
    · rw [disk_carrier, disk_carrier, ← hseg]
      exact hi

end SurfaceN

/-! ### Sets homeomorphic to the sphere are surfaces -/

/-- **A subset of `ℝ³` that a homeomorphism of `ℝ³` maps onto the unit sphere is a surface**:
removing a point, it is homeomorphic to the sphere minus a point, hence to `ℝ²` (stereographic
projection). -/
theorem isSurface_of_homeomorph_sphere {X : Set Pt} (Ψ : Pt ≃ₜ Pt)
    (hX : Ψ '' X = sphere (0 : Pt) 1) : IsSurface X := by
  have hsph : ∀ y ∈ X, Ψ y ∈ sphere (0 : Pt) 1 := fun y hy => by
    rw [← hX]; exact mem_image_of_mem Ψ hy
  intro x hx
  have hy : Ψ x ∈ sphere (0 : Pt) 1 := hsph x hx
  have hv : -Ψ x ∈ sphere (0 : Pt) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp hy
  have hyv : Ψ x ≠ -Ψ x := by
    intro h
    have h0 : Ψ x = 0 := by
      have : (2 : ℝ) • Ψ x = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel _
      exact (smul_eq_zero.mp this).resolve_left two_ne_zero
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hy
    exact zero_ne_one hy
  let v : sphere (0 : Pt) 1 := ⟨-Ψ x, hv⟩
  refine ⟨{Ψ.symm (-Ψ x)}ᶜ, isOpen_compl_singleton, ?_, ?_⟩
  · intro h
    apply hyv
    have := congrArg Ψ (mem_singleton_iff.mp h)
    rwa [Ψ.apply_symm_apply] at this
  have hfwd : ∀ z : ↥({Ψ.symm (-Ψ x)}ᶜ ∩ X),
      (⟨Ψ z.1, hsph z.1 z.2.2⟩ : sphere (0 : Pt) 1) ∈ ({v}ᶜ : Set (sphere (0 : Pt) 1)) := by
    intro z hz
    apply z.2.1
    have : Ψ z.1 = -Ψ x := congrArg Subtype.val (mem_singleton_iff.mp hz)
    exact mem_singleton_iff.mpr ((Ψ.symm_apply_apply _).symm.trans (congrArg Ψ.symm this))
  have hback : ∀ w : ↥({v}ᶜ : Set (sphere (0 : Pt) 1)),
      Ψ.symm w.1.1 ∈ ({Ψ.symm (-Ψ x)}ᶜ ∩ X) := by
    intro w
    obtain ⟨x', hx', hx'w⟩ : w.1.1 ∈ Ψ '' X := by rw [hX]; exact w.1.2
    refine ⟨fun h => w.2 (mem_singleton_iff.mpr (Subtype.ext ?_)), ?_⟩
    · have := congrArg Ψ (mem_singleton_iff.mp h)
      rwa [Ψ.apply_symm_apply, Ψ.apply_symm_apply] at this
    · rw [← hx'w, Ψ.symm_apply_apply]; exact hx'
  let e₁ : ↥({Ψ.symm (-Ψ x)}ᶜ ∩ X) ≃ₜ ↥({v}ᶜ : Set (sphere (0 : Pt) 1)) :=
    { toFun := fun z => ⟨⟨Ψ z.1, hsph z.1 z.2.2⟩, hfwd z⟩
      invFun := fun w => ⟨Ψ.symm w.1.1, hback w⟩
      left_inv := fun z => Subtype.ext (Ψ.symm_apply_apply z.1)
      right_inv := fun w => Subtype.ext (Subtype.ext (Ψ.apply_symm_apply w.1.1))
      continuous_toFun :=
        ((Ψ.continuous.comp continuous_subtypeVal).subtype_mk _).subtype_mk _
      continuous_invFun :=
        (Ψ.symm.continuous.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _ }
  have : Fact (Module.finrank ℝ Pt = 2 + 1) := ⟨by rw [finrank_euclideanSpace_fin]⟩
  exact ⟨e₁.trans ((Homeomorph.setCongr (stereographic'_source v)).symm.trans
    ((stereographic' 2 v).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target v)).trans (Homeomorph.Set.univ _))))⟩

/-! ### The tetrahedron -/

namespace Tetra

/-- The closed tetrahedron `{all barycentric coordinates ≥ 0}`. -/
def Kt : Set Pt := {x | ∀ j, 0 ≤ (tq j).eval x}

/-- Its interior `{all barycentric coordinates > 0}`. -/
def Kpos : Set Pt := {x | ∀ j, 0 < (tq j).eval x}

/-- Its boundary: the union of the four faces. -/
def Xt : Set Pt := {x | (∃ f, (tq f).eval x = 0) ∧ ∀ j, 0 ≤ (tq j).eval x}

theorem isClosed_Kt : IsClosed Kt := by
  have : Kt = ⋂ j, {x | 0 ≤ (tq j).eval x} := by ext x; simp [Kt]
  rw [this]
  exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_eval _)

theorem isOpen_Kpos : IsOpen Kpos := by
  have : Kpos = ⋂ j, {x | 0 < (tq j).eval x} := by ext x; simp [Kpos]
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_eval _)

theorem convex_Kt : Convex ℝ Kt := by
  intro x hx y hy a b ha hb hab j
  rw [eval_comb (tq j) x y hab]
  exact add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))

theorem isBounded_Kt : Bornology.IsBounded Kt := by
  have hK : IsCompact ((fun w : Fin 4 → ℝ => ∑ k, w k • tv k) '' Set.univ.pi fun _ => Icc 0 1) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (by fun_prop)
  refine hK.isBounded.subset fun x hx => ⟨fun k => (tq k).eval x, fun k _ => ⟨hx k, ?_⟩,
    (eq_sum x).symm⟩
  have hs := sum_eval x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hs
  have : 0 ≤ ∑ j ∈ Finset.univ.erase k, (tq j).eval x :=
    Finset.sum_nonneg fun j _ => hx j
  linarith

theorem interior_Kt : interior Kt = Kpos := by
  apply Subset.antisymm
  · intro x hx j
    have hxK : x ∈ Kt := interior_subset hx
    by_contra hneg
    have h0 : (tq j).eval x = 0 := le_antisymm (not_lt.mp hneg) (hxK j)
    set k : Fin 4 := if j = 0 then 1 else 0 with hkdef
    have hkj : k ≠ j := by
      rw [hkdef]; split_ifs with h
      · rw [h]; decide
      · exact Ne.symm h
    set v : Pt := tv k - tv j
    have hval : ∀ t : ℝ, (tq j).eval (x + t • v) = -t := by
      intro t
      rw [eval_add_smul, h0, ← Covec.eval_sub, eval_tv, eval_tv, ite_eq_right hkj, ite_eq_left rfl]
      ring
    have hcont : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
      have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
      have h0' := hc.tendsto 0
      simp only [zero_smul, add_zero] at h0'
      exact h0'.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, htpos⟩ :=
      ((hcont.eventually (isOpen_interior.mem_nhds hx)).and self_mem_nhdsWithin).exists
    have := interior_subset ht j
    rw [hval] at this
    exact absurd (htpos : (0 : ℝ) < t) (not_lt.mpr (by linarith))
  · exact interior_maximal (fun x hx j => (hx j).le) isOpen_Kpos

theorem frontier_Kt : frontier Kt = Xt := by
  rw [← closure_sdiff_interior, isClosed_Kt.closure_eq, interior_Kt]
  ext x
  simp only [Kt, Kpos, Xt, Set.mem_sdiff, Set.mem_ofPred_eq, not_forall, not_lt]
  constructor
  · rintro ⟨h, j, hj⟩
    exact ⟨⟨j, le_antisymm hj (h j)⟩, h⟩
  · rintro ⟨⟨j, hj⟩, h⟩
    exact ⟨h, j, hj.le⟩

/-- An interior point. -/
def ct : Pt := WithLp.toLp 2 ![1 / 8, 1 / 8, 1 / 8]

theorem ct_mem : ct ∈ Kpos := by
  intro j
  fin_cases j <;> norm_num [ct, tq, Covec.eval, normal, dotProduct, Fin.sum_univ_three]

/-- The translated body `{x | ct + x ∈ Kt}`, a convex bounded neighbourhood of `0`. -/
def Ks : Set Pt := (fun x => ct + x) ⁻¹' Kt

theorem convex_Ks : Convex ℝ Ks := convex_Kt.translate_preimage_right ct

theorem Ks_mem_nhds : Ks ∈ 𝓝 (0 : Pt) := by
  refine Filter.mem_of_superset (((isOpen_Kpos.preimage (by fun_prop :
    Continuous fun x : Pt => ct + x))).mem_nhds (by simpa using ct_mem)) ?_
  exact fun x hx j => (hx j).le

theorem isVonNBounded_Ks : Bornology.IsVonNBounded ℝ Ks := by
  rw [NormedSpace.isVonNBounded_iff ℝ]
  obtain ⟨R, hR⟩ := isBounded_Kt.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨R + ‖ct‖, fun x hx => ?_⟩
  have h1 := hR _ (show ct + x ∈ Kt from hx)
  calc ‖x‖ = ‖(ct + x) - ct‖ := by rw [add_sub_cancel_left]
    _ ≤ ‖ct + x‖ + ‖ct‖ := norm_sub_le _ _
    _ ≤ R + ‖ct‖ := by linarith

/-- The homeomorphism of `ℝ³` taking the boundary of the tetrahedron onto the unit sphere. -/
def Φt : Pt ≃ₜ Pt :=
  gaugeRescaleHomeomorph Ks (closedBall 0 1) convex_Ks Ks_mem_nhds isVonNBounded_Ks
    (convex_closedBall 0 1) (closedBall_mem_nhds 0 one_pos)
    ((NormedSpace.isVonNBounded_iff ℝ).mpr isBounded_closedBall)

theorem image_frontier_Ks : Φt '' frontier Ks = sphere (0 : Pt) 1 := by
  rw [← closure_sdiff_interior, image_sdiff Φt.injective, Φt,
    image_gaugeRescaleHomeomorph_closure, image_gaugeRescaleHomeomorph_interior,
    closure_sdiff_interior, frontier_closedBall (0 : Pt) one_ne_zero]

theorem image_Xt : ((Homeomorph.addLeft ct).symm.trans Φt) '' Xt = sphere (0 : Pt) 1 := by
  have h : ((Homeomorph.addLeft ct).symm.trans Φt) '' Xt =
      Φt '' ((Homeomorph.addLeft ct).symm '' Xt) := by
    rw [image_image]; rfl
  rw [h, Homeomorph.image_symm, ← frontier_Kt, Homeomorph.preimage_frontier]
  exact image_frontier_Ks

theorem isSurface_Xt : IsSurface Xt := isSurface_of_homeomorph_sphere _ image_Xt

theorem carrier_tetrahedronSurface : tetrahedronSurface.carrier = Xt := by
  ext x
  simp only [SurfaceN.carrier, SurfaceN.face, tetrahedronSurface, regionIn_face, mem_iUnion, Fc,
    Xt, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨⟨f, hf⟩, h⟩
  · rintro ⟨⟨f, hf⟩, h⟩
    exact ⟨f, hf, h⟩

end Tetra

/-- **Non-vacuity of the article-level hypotheses of Theorem A**: the four triangles of the
tetrahedron `conv(0, e₁, e₂, e₃)` form a `PolyhedralSurface 4`. -/
theorem tetrahedron_polyhedralSurface : Nonempty (PolyhedralSurface 4) :=
  ⟨tetrahedronSurface.toPolyhedralSurface
    (Tetra.carrier_tetrahedronSurface ▸ Tetra.isSurface_Xt)⟩

end K12

end

end
