module

public import K12.Polygon.Region
public import K12.Defs.Surface
/-!
# The tetrahedron satisfies the hypotheses of Theorem A with four faces

The tetrahedron `conv(0, e₁, e₂, e₃)`. The barycentric coordinates are the affine forms of four
covectors `tq k`; face `k` lies in `plane (tq k)` and is the triangle of the other three vertices.
Its region is `{λ_k = 0, all λ ≥ 0}` (`regionIn_face`), so two faces meet in the common edge
`{λ_f = λ_g = 0, all λ ≥ 0}`. This gives `tetrahedron_surface`.
-/

@[expose] public section

noncomputable section

namespace K12

namespace Tetra

open Set Metric Filter Topology

/-- Covectors of the four face planes: `(tq k).eval` is the `k`-th barycentric coordinate. -/
def tq : Fin 4 → Covec := ![![-1, -1, -1, 1], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]]

/-- The vertices `0, e₁, e₂, e₃`. -/
def tv : Fin 4 → Pt :=
  ![0, WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1]]

theorem eval_tv (k j : Fin 4) : (tq k).eval (tv j) = if j = k then 1 else 0 := by
  fin_cases k <;> fin_cases j <;>
    simp [tq, tv, Covec.eval, normal, dotProduct, Fin.sum_univ_three]

theorem sum_eval (x : Pt) : ∑ k, (tq k).eval x = 1 := by
  simp [Fin.sum_univ_four, tq, Covec.eval, normal, dotProduct, Fin.sum_univ_three]
  ring

theorem eq_sum (x : Pt) : x = ∑ k, (tq k).eval x • tv k := by
  ext i
  fin_cases i <;>
    simp [Fin.sum_univ_four, tq, tv, Covec.eval, normal, dotProduct, Fin.sum_univ_three]

theorem normal_ne (k : Fin 4) : normal (tq k) ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  fin_cases k <;> simp [normal, tq] at h0 h1 h2

theorem continuous_eval (q : Covec) : Continuous q.eval := by
  unfold Covec.eval
  exact (continuous_const.dotProduct (PiLp.continuous_ofLp 2 _)).add continuous_const

theorem eval_add_smul (q : Covec) (x v : Pt) (t : ℝ) :
    q.eval (x + t • v) = q.eval x + t * normalForm q v := by
  have := Covec.eval_sub q (x + t • v) x
  rw [add_sub_cancel_left, map_smul, smul_eq_mul] at this
  linarith

theorem eval_comb (q : Covec) (x y : Pt) {s t : ℝ} (hst : s + t = 1) :
    q.eval (s • x + t • y) = s * q.eval x + t * q.eval y := by
  have h := eval_add_smul q x (y - x) t
  rw [← Covec.eval_sub] at h
  have : s • x + t • y = x + t • (y - x) := by
    rw [show s = 1 - t by linarith]; module
  rw [this, h, show s = 1 - t by linarith]; ring

/-! ### Faces, edges and regions as coordinate sets -/

/-- The closed face `{λ_f = 0, all λ ≥ 0}`. -/
def Fc (f : Fin 4) : Set Pt := {x | (tq f).eval x = 0 ∧ ∀ j, 0 ≤ (tq j).eval x}

/-- The closed edge `{λ_c = λ_d = 0, all λ ≥ 0}`. -/
def Seg (c d : Fin 4) : Set Pt :=
  {x | (tq c).eval x = 0 ∧ (tq d).eval x = 0 ∧ ∀ j, 0 ≤ (tq j).eval x}

theorem Seg_comm (c d : Fin 4) : Seg c d = Seg d c := by
  ext x; simp only [Seg, mem_ofPred_eq]; tauto

theorem Fc_inter (f g : Fin 4) : Fc f ∩ Fc g = Seg f g := by
  ext x; simp only [Fc, Seg, mem_inter_iff, mem_ofPred_eq]; tauto

theorem Seg_subset (f g : Fin 4) : Seg f g ⊆ Fc f := fun _ hx => ⟨hx.1, hx.2.2⟩

theorem segment_eq {a b c d : Fin 4} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a)
    (hdb : d ≠ b) (hall : ∀ j, j = a ∨ j = b ∨ j = c ∨ j = d) :
    segment ℝ (tv a) (tv b) = Seg c d := by
  ext x
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨?_, ?_, fun j => ?_⟩
    · rw [eval_comb _ _ _ hst, eval_tv, eval_tv, ite_eq_right hca.symm, ite_eq_right hcb.symm]; ring
    · rw [eval_comb _ _ _ hst, eval_tv, eval_tv, ite_eq_right hda.symm, ite_eq_right hdb.symm]; ring
    · rw [eval_comb _ _ _ hst, eval_tv, eval_tv]
      split_ifs <;> nlinarith
  · rintro ⟨hc, hd, hpos⟩
    have hz : ∀ k, k ≠ a ∧ k ≠ b → (tq k).eval x = 0 := by
      intro k hk
      rcases hall k with h | h | h | h
      · exact absurd h hk.1
      · exact absurd h hk.2
      · rw [h]; exact hc
      · rw [h]; exact hd
    have hsum := sum_eval x
    rw [Finset.sum_eq_add_of_mem a b (Finset.mem_univ _) (Finset.mem_univ _) hab
      (fun k _ hk => hz k hk)] at hsum
    refine ⟨(tq a).eval x, (tq b).eval x, hpos a, hpos b, hsum, ?_⟩
    conv_rhs => rw [eq_sum x]
    rw [Finset.sum_eq_add_of_mem a b (Finset.mem_univ _) (Finset.mem_univ _) hab
      (fun k _ hk => by rw [hz k hk, zero_smul])]

/-- The polygon of face `f`: the other three vertices in increasing order. -/
def polyT (f : Fin 4) : Polygon Pt 3 := ⟨fun i => tv (f.succAbove i)⟩

theorem polyT_apply (f : Fin 4) (i : Fin 3) : polyT f i = tv (f.succAbove i) := rfl

theorem edgeSet_polyT (f : Fin 4) (i : Fin 3) :
    (polyT f).edgeSet ℝ i = Seg f (f.succAbove (i + 1 + 1)) := by
  rw [Polygon.edgeSet, affineSegment_eq_segment, polyT_apply, polyT_apply, finRotate_apply]
  have key : ∀ (f : Fin 4) (i : Fin 3),
      f.succAbove i ≠ f.succAbove (i + 1) ∧ f ≠ f.succAbove i ∧ f ≠ f.succAbove (i + 1) ∧
      f.succAbove (i + 1 + 1) ≠ f.succAbove i ∧ f.succAbove (i + 1 + 1) ≠ f.succAbove (i + 1) ∧
      ∀ j, j = f.succAbove i ∨ j = f.succAbove (i + 1) ∨ j = f ∨ j = f.succAbove (i + 1 + 1) := by
    decide
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := key f i
  exact segment_eq h1 h2 h3 h4 h5 h6

theorem exists_edgeSet_eq {f g : Fin 4} (h : g ≠ f) : ∃ i, (polyT f).edgeSet ℝ i = Seg f g := by
  have key : ∀ f g : Fin 4, g ≠ f → ∃ i : Fin 3, f.succAbove (i + 1 + 1) = g := by decide
  obtain ⟨i, hi⟩ := key f g h
  exact ⟨i, by rw [edgeSet_polyT, hi]⟩

theorem boundary_subset (f : Fin 4) : (polyT f).boundary ℝ ⊆ Fc f := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  rw [edgeSet_polyT] at hi
  exact Seg_subset _ _ hi

theorem Seg_subset_boundary {f g : Fin 4} (h : g ≠ f) : Seg f g ⊆ (polyT f).boundary ℝ := by
  obtain ⟨i, hi⟩ := exists_edgeSet_eq h
  rw [← hi]
  exact subset_iUnion (fun i => (polyT f).edgeSet ℝ i) i

theorem isClosed_Fc (f : Fin 4) : IsClosed (Fc f) := by
  have : Fc f = {x | (tq f).eval x = 0} ∩ ⋂ j, {x | 0 ≤ (tq j).eval x} := by
    ext x; simp [Fc]
  rw [this]
  exact (isClosed_eq (continuous_eval _) continuous_const).inter
    (isClosed_iInter fun j => isClosed_le continuous_const (continuous_eval _))

theorem isBounded_Fc (f : Fin 4) : Bornology.IsBounded (Fc f) := by
  have hK : IsCompact ((fun w : Fin 4 → ℝ => ∑ k, w k • tv k) '' Set.univ.pi fun _ => Icc 0 1) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (by fun_prop)
  refine hK.isBounded.subset fun x hx => ⟨fun k => (tq k).eval x, fun k _ => ⟨hx.2 k, ?_⟩,
    (eq_sum x).symm⟩
  have hs := sum_eval x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hs
  have : 0 ≤ ∑ j ∈ Finset.univ.erase k, (tq j).eval x :=
    Finset.sum_nonneg fun j _ => hx.2 j
  linarith

theorem Fc_subset_plane (f : Fin 4) : Fc f ⊆ plane (tq f) := fun _ hx => mem_plane.mpr hx.1

/-- The region of face `f` is `{λ_f = 0, all λ ≥ 0}`. -/
theorem regionIn_face (f : Fin 4) : regionIn (plane (tq f)) ((polyT f).boundary ℝ) = Fc f := by
  apply Subset.antisymm
  · intro x hx
    have hxH : (tq f).eval x = 0 := mem_plane.mp (regionIn_subset _ _ hx)
    refine ⟨hxH, fun j => ?_⟩
    by_contra hneg
    push Not at hneg
    have hjf : j ≠ f := by rintro rfl; linarith
    obtain ⟨a, haj, haf⟩ : ∃ a, a ≠ j ∧ a ≠ f := by
      have key : ∀ j f : Fin 4, ∃ a, a ≠ j ∧ a ≠ f := by decide
      exact key j f
    have hnf : ∀ k, normalForm (tq k) (tv a - tv j) =
        (if a = k then 1 else 0) - (if j = k then 1 else 0) := by
      intro k; rw [← Covec.eval_sub, eval_tv, eval_tv]
    apply notMem_regionIn_of_ray (v := tv a - tv j) (regionIn_subset _ _ hx) ?_ ?_ ?_ hx
    · rw [direction_plane (normal_ne f), LinearMap.mem_ker, hnf, ite_eq_right haf,
        ite_eq_right hjf]
      ring
    · intro h0
      have := hnf j
      rw [h0, map_zero, ite_eq_right haj, ite_eq_left rfl] at this
      norm_num at this
    · intro t ht hC
      have := (boundary_subset f hC).2 j
      rw [eval_add_smul, hnf, ite_eq_right haj, ite_eq_left rfl] at this
      linarith
  · intro x hx
    refine subset_regionIn_of_frontier (isClosed_Fc f) (isBounded_Fc f) ?_
      ⟨Fc_subset_plane f hx, hx⟩
    intro y hy _ hyC
    have hpos : ∀ j, j ≠ f → 0 < (tq j).eval y := by
      intro j hj
      refine lt_of_le_of_ne (hy.2 j) fun h0 => hyC ?_
      exact Seg_subset_boundary hj ⟨hy.1, h0.symm, hy.2⟩
    have hU : ∀ᶠ z in 𝓝 y, ∀ j, j ≠ f → 0 < (tq j).eval z := by
      rw [Filter.eventually_all]
      intro j
      by_cases hj : j = f
      · exact Filter.Eventually.of_forall fun _ h => absurd hj h
      · exact (continuousAt_const.eventually_lt (continuous_eval (tq j)).continuousAt
          (hpos j hj)).mono fun z hz _ => hz
    refine ⟨_, hU, fun z hz => ⟨mem_plane.mp hz.2, fun j => ?_⟩⟩
    by_cases hj : j = f
    · rw [hj, mem_plane.mp hz.2]
    · exact (hz.1 j hj).le

/-! ### The four faces -/

theorem not_collinear_of_eval {X Y Z : Pt} {qb qc : Covec} (h1 : qb.eval X = 0)
    (h2 : qb.eval Y = 1) (h3 : qc.eval X = 0) (h4 : qc.eval Y = 0) (h5 : qc.eval Z = 1) :
    ¬ Collinear ℝ ({X, Y, Z} : Set Pt) := by
  intro hcol
  rw [collinear_iff_of_mem (p₀ := X) (by simp)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨r₁, hr₁⟩ := hv Y (by simp)
  obtain ⟨r₂, hr₂⟩ := hv Z (by simp)
  rw [vadd_eq_add, add_comm] at hr₁ hr₂
  have e1 := eval_add_smul qb X v r₁
  have e2 := eval_add_smul qc X v r₁
  have e3 := eval_add_smul qc X v r₂
  rw [← hr₁] at e1 e2
  rw [← hr₂] at e3
  rw [h1, h2] at e1
  rw [h3, h4] at e2
  rw [h3, h5] at e3
  have hr : r₁ ≠ 0 := by rintro rfl; norm_num at e1
  have : normalForm qc v = 0 := by
    rcases mul_eq_zero.mp (by linarith : r₁ * normalForm qc v = 0) with h | h
    · exact absurd h hr
    · exact h
  rw [this, mul_zero] at e3
  norm_num at e3

theorem affineIndependent_face (f : Fin 4) :
    AffineIndependent ℝ (fun i : Fin 3 => tv (f.succAbove i)) := by
  have hpts : (fun i : Fin 3 => tv (f.succAbove i)) =
      ![tv (f.succAbove 0), tv (f.succAbove 1), tv (f.succAbove 2)] := by
    funext i; fin_cases i <;> rfl
  rw [hpts, affineIndependent_iff_not_collinear_set]
  have key : ∀ f : Fin 4, f.succAbove 0 ≠ f.succAbove 1 ∧ f.succAbove 0 ≠ f.succAbove 2 ∧
      f.succAbove 1 ≠ f.succAbove 2 := by decide
  obtain ⟨h01, h02, h12⟩ := key f
  refine not_collinear_of_eval (qb := tq (f.succAbove 1)) (qc := tq (f.succAbove 2)) ?_ ?_ ?_ ?_ ?_
  all_goals rw [eval_tv]
  · exact ite_eq_right h01
  · exact ite_eq_left rfl
  · exact ite_eq_right h02
  · exact ite_eq_right h12
  · exact ite_eq_left rfl

/-- The triangle of face `f`. -/
def triangle (f : Fin 4) : Affine.Triangle ℝ Pt := ⟨_, affineIndependent_face f⟩

theorem triangle_toPolygon (f : Fin 4) : (triangle f).toPolygon = polyT f := rfl

theorem polyT_isSimple (f : Fin 4) : (polyT f).IsSimple ℝ := by
  rw [← triangle_toPolygon]; exact (triangle f).toPolygon_isSimple

theorem polyT_hasNoStraightAngles (f : Fin 4) : (polyT f).HasNoStraightAngles := by
  rw [Polygon.hasNoStraightAngles_iff, ← triangle_toPolygon]
  exact (triangle f).toPolygon_hasNondegenerateVertices

theorem polyT_mem (f : Fin 4) (i : Fin 3) : polyT f i ∈ plane (tq f) := by
  rw [mem_plane, polyT_apply, eval_tv, ite_eq_right (Fin.succAbove_ne f i)]

theorem plane_ne {f g : Fin 4} (h : f ≠ g) : plane (tq f) ≠ plane (tq g) := by
  intro he
  have hg : tv g ∈ plane (tq f) := by rw [mem_plane, eval_tv, ite_eq_right (Ne.symm h)]
  rw [he, mem_plane, eval_tv, ite_eq_left rfl] at hg
  norm_num at hg

end Tetra

open Tetra in
/-- **Non-vacuity of the hypotheses of Theorem A**: the tetrahedron `conv(0, e₁, e₂, e₃)`. -/
def tetrahedronSurface : SurfaceN 4 where
  nv _ := 3
  poly := polyT
  plane f := plane (tq f)
  plane_finrank f := finrank_direction_plane (normal_ne f)
  mem_plane := polyT_mem
  simple := polyT_isSimple
  minimal := polyT_hasNoStraightAngles
  plane_ne _ _ h := Tetra.plane_ne h
  inter f g h := by
    obtain ⟨i, hi⟩ := exists_edgeSet_eq (Ne.symm h)
    obtain ⟨j, hj⟩ := exists_edgeSet_eq h
    refine ⟨i, j, ?_, ?_⟩
    · rw [regionIn_face, regionIn_face, Fc_inter, hi]
    · rw [hi, hj, Seg_comm]
  closed f i := by
    refine ⟨f.succAbove (i + 1 + 1), Fin.succAbove_ne _ _, ?_⟩
    obtain ⟨j, hj⟩ := exists_edgeSet_eq (Ne.symm (Fin.succAbove_ne f (i + 1 + 1)))
    exact ⟨j, by rw [hj, edgeSet_polyT, Seg_comm]⟩

/-- **Non-vacuity of the hypotheses of Theorem A**: the four triangles of a tetrahedron satisfy
them with `n = 4`. -/
theorem tetrahedron_surface : Nonempty (SurfaceN 4) := ⟨tetrahedronSurface⟩

end K12

end

end
