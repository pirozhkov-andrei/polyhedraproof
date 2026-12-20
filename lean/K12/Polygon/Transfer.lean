module

public import K12.Polygon.PlanarPolygon
/-!
# Transfer of the planar polygon theory to planes of `ℝ³`

A polygon `p` in an affine plane `H ⊆ ℝ³` is the image `P.map φ` of a polygon `P` in `ℂ` under
an affine chart `φ : ℂ → H` (`exists_polygon_chart`). Its boundary, region, simplicity and
reflexness are the images of those of `P` (`PolygonChart.*`), and its turns are a fixed non-zero
multiple of the planar cross products (`PolygonChart.turnAt_eq`). This gives the `ℝ³` forms of
the corner results: `isReflexCorner_iff_prev'`, `exists_reflex_iff_turn'` (lem:sf), and
`regionIn_eq_affineSpan'` (a simple polygon spans its plane).
-/

@[expose] public section

noncomputable section

namespace K12

open Set Metric Filter Topology TauCeti Complex Matrix Planar

variable {m : ℕ}

/-! ### A simple polygon is not contained in a line -/

/-- **A simple polygon is not contained in a line**: the vertex farthest along the line would
have its two edges overlapping. -/
theorem not_collinear_of_isSimple {V : Type*} [AddCommGroup V] [Module ℝ V] [NeZero m]
    {p : Polygon V m} (hs : p.IsSimple ℝ) : ¬ Collinear ℝ (Set.range p) := by
  intro hcol
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (mem_range_self (0 : Fin m))).mp hcol
  choose t ht using fun i => hv (p i) (mem_range_self i)
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
  set a := prevIdx k
  set b := nextIdx k
  have hak : finRotate m a = k := (finRotate m).apply_symm_apply k
  have hne_a : p a ≠ p k := by rw [← hak]; exact hs.hasNondegenerateEdges a
  have hne_b : p k ≠ p b := hs.hasNondegenerateEdges k
  have hv0 : v ≠ 0 := by
    rintro rfl
    apply hne_a
    rw [ht a, ht k]; simp
  have hta : t a < t k := by
    refine lt_of_le_of_ne (hk a (Finset.mem_univ _)) fun e => hne_a ?_
    rw [ht a, ht k, e]
  have htb : t b < t k := by
    refine lt_of_le_of_ne (hk b (Finset.mem_univ _)) fun e => hne_b ?_
    rw [ht b, ht k, e]
  set α := t k - t a
  set β := t k - t b
  set μ := min α β / 2
  have hμ : 0 < μ := by positivity
  have eα : α = t k - t a := rfl
  have eβ : β = t k - t b := rfl
  have eμ : μ = min α β / 2 := rfl
  have hμα : μ < α := by have := min_le_left α β; linarith
  have hμβ : μ < β := by have := min_le_right α β; linarith
  set x : V := (t k - μ) • v + p 0
  have hxa : x ∈ p.edgeSet ℝ a := by
    refine ⟨1 - μ / α, ⟨by rw [sub_nonneg, div_le_one (by linarith)]; exact hμα.le,
      by have : 0 < μ / α := by positivity
         linarith⟩, ?_⟩
    rw [AffineMap.lineMap_apply_module', hak, ht a, ht k]
    simp only [x, vadd_eq_add]
    have hα : α ≠ 0 := by linarith
    have e : (1 - μ / α) * (t k - t a) = t k - t a - μ := by
      field_simp; ring
    rw [show (1 - μ / α) • (t k • v + p 0 - (t a • v + p 0)) + (t a • v + p 0) =
      ((1 - μ / α) * (t k - t a) + t a) • v + p 0 by module, e]
    congr 1; ring_nf
  have hxk : x ∈ p.edgeSet ℝ k := by
    refine ⟨μ / β, ⟨by positivity, by rw [div_le_one (by linarith)]; exact hμβ.le⟩, ?_⟩
    rw [AffineMap.lineMap_apply_module', ht (finRotate m k), ht k]
    simp only [x, vadd_eq_add]
    have hβ : β ≠ 0 := by linarith
    have e : μ / β * (t (finRotate m k) - t k) = -μ := by
      simp only [β, b, nextIdx] at hβ ⊢
      field_simp
      ring
    rw [show (μ / β) • (t (finRotate m k) • v + p 0 - (t k • v + p 0)) + (t k • v + p 0) =
      (μ / β * (t (finRotate m k) - t k) + t k) • v + p 0 by module, e]
    congr 1; ring_nf
  have hak' : a ≠ k := fun e => hne_a (by rw [e])
  rcases hs.eq_vertex_of_mem_edgeSet hak' hxa hxk with ⟨-, h⟩ | ⟨-, h⟩
  · -- `x = p k`
    rw [ht k] at h
    simp only [x, vadd_eq_add, add_left_inj] at h
    have : (μ : ℝ) • v = 0 := by
      have := congrArg (fun w => t k • v - w) h
      simp only [sub_smul, sub_sub_cancel, sub_self] at this
      exact this
    rcases smul_eq_zero.mp this with h0 | h0
    · exact hμ.ne' h0
    · exact hv0 h0
  · -- `x = p a`
    rw [ht a] at h
    simp only [x, vadd_eq_add, add_left_inj] at h
    have : (t k - μ - t a) • v = 0 := by rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.mp this with h0 | h0
    · have : t k - μ - t a = α - μ := by ring
      linarith
    · exact hv0 h0

/-! ### Charts of polygons -/

/-- A polygon in a plane is the image of a polygon in `ℂ` under an affine chart. -/
theorem exists_polygon_chart {p : Polygon Pt m} {H : AffineSubspace ℝ Pt}
    (hH : Module.finrank ℝ H.direction = 2) (hmem : ∀ i, p i ∈ H) :
    ∃ φ : ℂ →ᵃ[ℝ] Pt, ∃ P : Polygon ℂ m, Function.Injective φ ∧ Set.range φ = H ∧
      p = P.map φ := by
  obtain ⟨φ, hφ, hrange⟩ := exists_chart hH
  have : ∀ i, ∃ z, φ z = p i := fun i => by
    have : p i ∈ Set.range φ := by rw [hrange]; exact hmem i
    exact this
  choose z hz using this
  refine ⟨φ, ⟨z⟩, hφ, hrange, ?_⟩
  have hv : p.vertices = (Polygon.map φ ⟨z⟩).vertices := by
    funext i
    rw [Polygon.map_apply]
    exact (hz i).symm
  show Polygon.mk p.vertices = Polygon.mk (Polygon.map φ ⟨z⟩).vertices
  rw [hv]

namespace PolygonChart

variable {p : Polygon Pt m} {H : AffineSubspace ℝ Pt} {φ : ℂ →ᵃ[ℝ] Pt} {P : Polygon ℂ m}

theorem boundary_eq (heq : p = P.map φ) : p.boundary ℝ = φ '' P.boundary ℝ := by
  rw [heq, Polygon.boundary_map]

theorem regionIn_eq (hφ : Function.Injective φ) (hrange : Set.range φ = H) (heq : p = P.map φ) :
    p.regionIn H = φ '' filledHull (P.boundary ℝ) := by
  rw [Polygon.regionIn, boundary_eq heq, regionIn_chart' φ hφ hrange]

theorem isSimple_iff (hφ : Function.Injective φ) (heq : p = P.map φ) :
    p.IsSimple ℝ ↔ P.IsSimple ℝ := by
  rw [heq]; exact Polygon.isSimple_map_iff hφ

theorem germ_iff (hφ : Function.Injective φ) (S : Set ℂ) (v w : ℂ) :
    GermAwayIn (φ '' S) (φ v) (φ w) ↔ ∀ᶠ t in 𝓝[>] (0 : ℝ), v + t • (v - w) ∈ S := by
  have key : ∀ t : ℝ, φ v + t • (φ v - φ w) = φ (v + t • (v - w)) := by
    intro t
    have h1 := φ.linear_apply_vsub (v + t • (v - w)) v
    have h2 := φ.linear_apply_vsub v w
    simp only [vsub_eq_sub, add_sub_cancel_left, map_smul] at h1 h2
    rw [← h2, h1]
    abel
  simp only [GermAwayIn, key, hφ.mem_set_image]

theorem isReflexAtIn_iff (hφ : Function.Injective φ) (hrange : Set.range φ = H)
    (heq : p = P.map φ) (k : Fin m) (w : ℂ) :
    IsReflexAtIn H (p.boundary ℝ) (p k) (φ w) ↔ ReflexAt P k w := by
  have hr : regionIn H (p.boundary ℝ) \ p.boundary ℝ =
      φ '' (filledHull (P.boundary ℝ) \ P.boundary ℝ) := by
    rw [← Polygon.regionIn, regionIn_eq hφ hrange heq, boundary_eq heq, Set.image_sdiff hφ]
  rw [IsReflexAtIn, hr, show p k = φ (P k) by rw [heq, Polygon.map_apply], germ_iff hφ]
  rfl

theorem isReflexCorner_iff (hφ : Function.Injective φ) (hrange : Set.range φ = H)
    (heq : p = P.map φ) (k : Fin m) :
    p.IsReflexCorner H k ↔ ReflexAt P k (P (nextIdx k)) := by
  rw [Polygon.IsReflexCorner, show p (nextIdx k) = φ (P (nextIdx k)) by rw [heq, Polygon.map_apply],
    isReflexAtIn_iff hφ hrange heq]

/-- No straight angles in `ℝ³` gives non-zero planar cross products at the corners. -/
theorem cross_ne_zero (hs : P.IsSimple ℝ) (heq : p = P.map φ) (hns : p.HasNoStraightAngles)
    (k : Fin m) : cross (vA P k) (vB P k) ≠ 0 := by
  intro h0
  set A := vA P k
  set B := vB P k
  have hA : A ≠ 0 := by
    have := hs.hasNondegenerateEdges (prevIdx k)
    rw [finRotate_prevIdx] at this
    exact sub_ne_zero.mpr this
  -- `B` is a real multiple of `A`
  set c := (A.re * B.re + A.im * B.im) / (A.re * A.re + A.im * A.im)
  have hn : A.re * A.re + A.im * A.im ≠ 0 := by
    rw [← Complex.normSq_apply]; exact (Complex.normSq_pos.mpr hA).ne'
  have hB : B = c • A := by
    simp only [cross] at h0
    apply Complex.ext
    · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, c,
        zero_mul, sub_zero]
      rw [div_mul_eq_mul_div, eq_div_iff hn]
      linear_combination (-A.im) * h0
    · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, c,
        zero_mul, add_zero]
      rw [div_mul_eq_mul_div, eq_div_iff hn]
      linear_combination A.re * h0
  -- then the three vertices are collinear in `ℝ³`
  apply hns k
  have hpk : ∀ j, p j = φ (P j) := fun j => by rw [heq, Polygon.map_apply]
  have hlin : ∀ u : ℂ, φ (P k + u) = φ.linear u + φ (P k) := fun u => by
    rw [add_comm, ← vadd_eq_add, φ.map_vadd, vadd_eq_add]
  rw [collinear_iff_of_mem (p₀ := p k) (by simp)]
  refine ⟨φ.linear A, ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, vadd_eq_add]
  rintro x (rfl | rfl | rfl)
  · refine ⟨1, ?_⟩
    rw [one_smul, hpk, hpk, ← hlin]; congr 1; simp [A, vA]
  · exact ⟨0, by simp⟩
  · refine ⟨c, ?_⟩
    rw [hpk, hpk, ← map_smul, ← hB, ← hlin]; congr 1; simp [B, vB]

/-- The image of a complex number under the linear part of a chart, in coordinates. -/
theorem ofLp_linear_eq (φ : ℂ →ᵃ[ℝ] Pt) (u : ℂ) :
    WithLp.ofLp (φ.linear u) =
      u.re • WithLp.ofLp (φ.linear 1) + u.im • WithLp.ofLp (φ.linear I) := by
  have e : u = u.re • (1 : ℂ) + u.im • I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_smul, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul]

theorem cross_comb (x y : Fin 3 → ℝ) (a b c d : ℝ) :
    (a • x + b • y) ⨯₃ (c • x + d • y) = (a * d - b * c) • (x ⨯₃ y) := by
  ext i
  fin_cases i <;> simp [cross_apply] <;> ring

/-- The constant relating turns in `ℝ³` (with respect to `N`) to planar cross products. -/
def normalConst (φ : ℂ →ᵃ[ℝ] Pt) (N : Fin 3 → ℝ) : ℝ :=
  (WithLp.ofLp (φ.linear 1) ⨯₃ WithLp.ofLp (φ.linear I)) ⬝ᵥ N

theorem sub_eq_linear (φ : ℂ →ᵃ[ℝ] Pt) (u w : ℂ) : φ u - φ w = φ.linear (u - w) := by
  rw [← vsub_eq_sub, ← vsub_eq_sub, φ.linear_apply_vsub]

/-- **Turns are planar cross products times a constant.** -/
theorem turnAt_eq (heq : p = P.map φ) (N : Fin 3 → ℝ) (k : Fin m) :
    p.turnAt N k = cross (P k - P (prevIdx k)) (P (nextIdx k) - P k) * normalConst φ N := by
  have hpk : ∀ j, p j = φ (P j) := fun j => by rw [heq, Polygon.map_apply]
  rw [Polygon.turnAt, hpk, hpk, hpk, sub_eq_linear, sub_eq_linear,
    ofLp_linear_eq φ (P k - P (prevIdx k)), ofLp_linear_eq φ (P (nextIdx k) - P k), cross_comb,
    smul_dotProduct, smul_eq_mul,
    normalConst, cross]

theorem normalConst_ne_zero (hφ : Function.Injective φ) (hrange : Set.range φ = H)
    {N : Fin 3 → ℝ} (hN : N ≠ 0) (hperp : ∀ v ∈ H.direction, N ⬝ᵥ WithLp.ofLp v = 0) :
    normalConst φ N ≠ 0 := by
  have hmemH : ∀ z, φ z ∈ H := fun z => by
    rw [← SetLike.mem_coe, ← hrange]; exact mem_range_self z
  have hdir : ∀ z, φ.linear z ∈ H.direction := fun z => by
    have := AffineSubspace.vsub_mem_direction (hmemH z) (hmemH 0)
    rwa [← φ.linear_apply_vsub, vsub_eq_sub, sub_zero] at this
  have hL : Function.Injective φ.linear := (φ.linear_injective_iff).mpr hφ
  set x := WithLp.ofLp (φ.linear 1)
  set y := WithLp.ofLp (φ.linear I)
  have hx : N ⬝ᵥ x = 0 := hperp _ (hdir 1)
  have hy : N ⬝ᵥ y = 0 := hperp _ (hdir I)
  have hxy : x ⨯₃ y ≠ 0 := by
    rw [crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff]
    intro a b hab
    have h1 : WithLp.ofLp (φ.linear (a • (1 : ℂ) + b • I)) = 0 := by
      rw [map_add, map_smul, map_smul, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul]
      exact hab
    have h2 : φ.linear (a • (1 : ℂ) + b • I) = 0 := by
      have := congrArg (WithLp.toLp 2) h1
      simpa using this
    have h3 : a • (1 : ℂ) + b • I = 0 := hL (by rw [h2, map_zero])
    have h4 := congrArg Complex.re h3
    have h5 := congrArg Complex.im h3
    simp at h4 h5
    exact ⟨h4, h5⟩
  intro h0
  have hcc : (x ⨯₃ y) ⨯₃ N = 0 := by
    rw [cross_cross_eq_smul_sub_smul, dotProduct_comm x N, dotProduct_comm y N, hx, hy,
      zero_smul, zero_smul, sub_zero]
  have hlag := cross_dot_cross (x ⨯₃ y) N (x ⨯₃ y) N
  rw [hcc, dotProduct_zero, show (x ⨯₃ y) ⬝ᵥ N = 0 from h0, zero_mul, sub_zero] at hlag
  rcases mul_eq_zero.mp hlag.symm with h | h
  · exact hxy (dotProduct_self_eq_zero.mp h)
  · exact hN (dotProduct_self_eq_zero.mp h)

end PolygonChart

/-! ### The `ℝ³` statements -/

section Statements

variable {p : Polygon Pt m} {H : AffineSubspace ℝ Pt}

/-- `ℝ³` form of `Polygon.isReflexCorner_iff_prev`. -/
theorem isReflexCorner_iff_prev' (hH : Module.finrank ℝ H.direction = 2) (hmem : ∀ i, p i ∈ H)
    (hs : p.IsSimple ℝ) (hns : p.HasNoStraightAngles) (i : Fin m) :
    p.IsReflexCorner H i ↔ IsReflexAtIn H (p.boundary ℝ) (p i) (p (prevIdx i)) := by
  obtain ⟨φ, P, hφ, hrange, heq⟩ := exists_polygon_chart hH hmem
  have hsP := (PolygonChart.isSimple_iff hφ heq).mp hs
  rw [PolygonChart.isReflexCorner_iff hφ hrange heq,
    show p (prevIdx i) = φ (P (prevIdx i)) by rw [heq, Polygon.map_apply],
    PolygonChart.isReflexAtIn_iff hφ hrange heq]
  exact reflexAt_next_iff_prev hsP i (PolygonChart.cross_ne_zero hsP heq hns i)

/-- `ℝ³` form of lem:sf, with the non-vanishing of the turns. -/
theorem exists_reflex_iff_turn' {N : Fin 3 → ℝ} (hH : Module.finrank ℝ H.direction = 2)
    (hN : N ≠ 0) (hperp : ∀ v ∈ H.direction, N ⬝ᵥ WithLp.ofLp v = 0) (hmem : ∀ i, p i ∈ H)
    (hs : p.IsSimple ℝ) (hns : p.HasNoStraightAngles) :
    ∃ s : Bool, ∀ i, p.turnAt N i ≠ 0 ∧
      (p.IsReflexCorner H i ↔ (negBit (p.turnAt N i) ^^ s) = true) := by
  classical
  obtain ⟨φ, P, hφ, hrange, heq⟩ := exists_polygon_chart hH hmem
  have hsP := (PolygonChart.isSimple_iff hφ heq).mp hs
  have hD := PolygonChart.cross_ne_zero hsP heq hns
  obtain ⟨L, hL⟩ := exists_reflex_iff_cross hsP hD
  have hc := PolygonChart.normalConst_ne_zero hφ hrange hN hperp
  set c := PolygonChart.normalConst φ N
  have hturn : ∀ i, p.turnAt N i = -(cross (vA P i) (vB P i) * c) := by
    intro i
    rw [PolygonChart.turnAt_eq heq, vA, vB, show P i - P (prevIdx i) = -(P (prevIdx i) - P i) by
      ring, cross_neg_left, neg_mul]
  refine ⟨if 0 < c then !decide L else decide L, fun i => ⟨?_, ?_⟩⟩
  · rw [hturn i, neg_ne_zero]; exact mul_ne_zero (hD i) hc
  · rw [PolygonChart.isReflexCorner_iff hφ hrange heq, hL i]
    have key : p.turnAt N i < 0 ↔ (0 < c ↔ 0 < cross (vA P i) (vB P i)) := by
      rw [hturn i, neg_lt_zero]
      set D := cross (vA P i) (vB P i)
      rcases lt_or_gt_of_ne hc with hc' | hc' <;>
        rcases lt_or_gt_of_ne (hD i) with hd | hd
      · have : 0 < D * c := mul_pos_of_neg_of_neg hd hc'
        simp only [this, true_iff]
        exact ⟨fun h => absurd h (not_lt.mpr hc'.le), fun h => absurd h (not_lt.mpr hd.le)⟩
      · have : D * c < 0 := mul_neg_of_pos_of_neg hd hc'
        simp only [not_lt.mpr this.le, false_iff]
        intro h; exact absurd (h.mpr hd) (not_lt.mpr hc'.le)
      · have : D * c < 0 := mul_neg_of_neg_of_pos hd hc'
        simp only [not_lt.mpr this.le, false_iff]
        intro h; exact absurd (h.mp hc') (not_lt.mpr hd.le)
      · have : 0 < D * c := mul_pos hd hc'
        simp only [this, true_iff]
        exact ⟨fun _ => hd, fun _ => hc'⟩
    have hnb : negBit (p.turnAt N i) = decide (0 < c ↔ 0 < cross (vA P i) (vB P i)) := by
      simp only [negBit]; exact decide_eq_decide.mpr key
    rw [hnb]
    by_cases hc' : 0 < c <;> by_cases hLL : L <;>
      by_cases hDD : 0 < cross (vA P i) (vB P i) <;> simp [hc', hLL, hDD]

/-- `ℝ³` form of `Polygon.regionIn_eq_affineSpan`. -/
theorem regionIn_eq_affineSpan' (hH : Module.finrank ℝ H.direction = 2) (hmem : ∀ i, p i ∈ H)
    (hs : p.IsSimple ℝ) : p.regionIn H = p.regionIn (affineSpan ℝ (Set.range p)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- no vertices: both regions are empty
    have hb : p.boundary ℝ = ∅ := by simp [Polygon.boundary]
    have h1 : affineSpan ℝ (Set.range p) = ⊥ := by simp
    rw [Polygon.regionIn, Polygon.regionIn, hb, h1]
    have e2 : regionIn (⊥ : AffineSubspace ℝ Pt) ∅ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have := regionIn_subset _ _ hx
      simp at this
    rw [e2, Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hxH := regionIn_subset _ _ hx
    obtain ⟨v, hv, hv0⟩ : ∃ v ∈ H.direction, v ≠ 0 := by
      by_contra h
      push Not at h
      have : H.direction = ⊥ := (Submodule.eq_bot_iff _).mpr h
      rw [this, finrank_bot] at hH
      exact absurd hH (by norm_num)
    exact notMem_regionIn_of_ray hxH hv hv0 (fun t _ => by simp) hx
  have : NeZero m := ⟨hm.ne'⟩
  have hle : affineSpan ℝ (Set.range p) ≤ H := by
    rw [affineSpan_le]; rintro _ ⟨i, rfl⟩; exact hmem i
  have hdir : (affineSpan ℝ (Set.range p)).direction = H.direction := by
    apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
    apply le_antisymm (hH ▸ Submodule.finrank_mono (AffineSubspace.direction_le hle))
    rw [hH, direction_affineSpan]
    have := not_collinear_of_isSimple hs
    rw [collinear_iff_finrank_le_one] at this
    omega
  have : affineSpan ℝ (Set.range p) = H :=
    AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir
      ((Set.range_nonempty p).mono (subset_affineSpan ℝ _)) hle
  rw [this]

end Statements

end K12

end

end
