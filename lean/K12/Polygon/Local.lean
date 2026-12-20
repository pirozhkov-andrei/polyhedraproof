module

public import K12.Polygon.Transfer
public import K12.Polygon.Parity
public import K12.Polygon.Stable
public import TauCeti.Analysis.Complex.PlaneSeparation.Inside
/-!
# Local structure of the region of a simple polygon

* The germ of the ray from a vertex away from a neighbour is eventually off the polygon, and lies
  in the region iff the corner is reflex (`Polygon.eventually_mem_regionIn_iff_isReflexCorner`,
  `…_prev`; paper: lem:parity, its use of the corner germs).
* The region is compact (`Polygon.isCompact_regionIn`), its frontier within the plane is the
  polygon (`Polygon.frontier_regionIn`), and near an interior point of a side it is a half-disc
  (`Polygon.exists_halfDisk`).
* The open interior `regionIn \ boundary` is open in the plane (`Polygon.exists_ball_regionIn`)
  and preconnected (`Polygon.isPreconnected_regionIn_sdiff`); the
  polygon lies in its region (`Polygon.boundary_subset_regionIn`).
* One side bit per polygon (`exists_side'`, the bit `L` of lem:sf): the inside is on the
  `ℓ`-side of the left normal `N × d` of every edge.
-/

@[expose] public section

noncomputable section

namespace K12

open Set Metric Filter Topology TauCeti Complex Matrix Planar

namespace Planar

namespace CornerBall

variable {C : Set ℂ} {v A B : ℂ} {r : ℝ}

/-- The germs of the rays from the corner opposite to `A` and to `B` are eventually off the curve
and inside iff `Q⁻` is. -/
theorem eventually_germ (h : CornerBall C v A B r) (hD : cross A B ≠ 0) {W : ℂ}
    (hW : W = A ∨ W = B) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), v + t • (-W) ∉ C ∧
      (v + t • (-W) ∈ filledHull C ↔ zm v A B r ∈ filledHull C) := by
  have hr := h.1
  set T := r / (‖W‖ + 1) with hT
  have hTp : 0 < T := by positivity
  have hmem : ∀ t ∈ Ioo 0 T, v + t • (-W) ∈ Qm v A B r := by
    intro t ht
    have hb : v + t • (-W) ∈ ball v r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_neg, Real.norm_eq_abs,
        abs_of_pos ht.1]
      have h1 : t * ‖W‖ ≤ T * ‖W‖ := mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg _)
      have h2 : T * ‖W‖ < r := by
        rw [hT, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg W]
      linarith
    rcases hW with rfl | rfl
    · refine Or.inl ⟨hb, ?_⟩
      rw [mem_ofPred_eq, show v + t • (-W) = v + (-t) • W + (0 : ℝ) • B by simp [smul_neg],
        fα_vadd hD]
      linarith [ht.1]
    · refine Or.inr ⟨hb, ?_⟩
      rw [mem_ofPred_eq, show v + t • (-W) = v + (0 : ℝ) • A + (-t) • W by simp [smul_neg],
        fβ_vadd hD]
      linarith [ht.1]
  filter_upwards [Ioo_mem_nhdsGT hTp] with t ht
  exact ⟨Set.disjoint_left.mp (disjoint_Qm h) (hmem t ht), Qm_iff h hD (hmem t ht)⟩

end CornerBall

variable {m : ℕ} {P : Polygon ℂ m}

theorem eventually_germ_next (hs : P.IsSimple ℝ) (k : Fin m)
    (hD : cross (vA P k) (vB P k) ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), P k + t • (P k - P (nextIdx k)) ∉ P.boundary ℝ ∧
      (P k + t • (P k - P (nextIdx k)) ∈ filledHull (P.boundary ℝ) ↔
        ReflexAt P k (P (nextIdx k))) := by
  obtain ⟨r, hr⟩ := exists_cornerBall hs k hD
  have e : ∀ t : ℝ, P k + t • (P k - P (nextIdx k)) = P k + t • (-(vB P k)) := fun t => by
    simp [vB]
  simp only [e, (reflexAt_iff_zm hr hD).1]
  exact hr.eventually_germ hD (Or.inr rfl)

theorem eventually_germ_prev (hs : P.IsSimple ℝ) (k : Fin m)
    (hD : cross (vA P k) (vB P k) ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), P k + t • (P k - P (prevIdx k)) ∉ P.boundary ℝ ∧
      (P k + t • (P k - P (prevIdx k)) ∈ filledHull (P.boundary ℝ) ↔
        ReflexAt P k (P (nextIdx k))) := by
  obtain ⟨r, hr⟩ := exists_cornerBall hs k hD
  have e : ∀ t : ℝ, P k + t • (P k - P (prevIdx k)) = P k + t • (-(vA P k)) := fun t => by
    simp [vA]
  simp only [e, reflexAt_next_iff_prev hs k hD, (reflexAt_iff_zm hr hD).2]
  exact hr.eventually_germ hD (Or.inl rfl)


/-! ### Half-discs at interior points of edges -/

theorem nonneg_iff_pos_of_ne {a : ℝ} (ha : a ≠ 0) : 0 ≤ a ↔ 0 < a :=
  ⟨fun h => lt_of_le_of_ne h (Ne.symm ha), le_of_lt⟩

theorem pos_mul_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : 0 < a * b ↔ (0 < a ↔ 0 < b) := by
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
  · exact iff_of_true (mul_pos_of_neg_of_neg ha hb) (iff_of_false (by linarith) (by linarith))
  · exact iff_of_false (not_lt.mpr (mul_neg_of_neg_of_pos ha hb).le)
      (fun h => by linarith [h.mpr hb])
  · exact iff_of_false (not_lt.mpr (mul_neg_of_pos_of_neg ha hb).le)
      (fun h => by linarith [h.mp ha])
  · exact iff_of_true (mul_pos ha hb) (iff_of_true ha hb)

/-- **Half-disc in `ℂ`.** Near a point `y` of edge `i` that is not a vertex, the polygon is the
line of the edge and the filled hull is one closed half-disc. -/
theorem exists_halfDisk_C (hs : P.IsSimple ℝ) {i : Fin m} {y : ℂ} (hy : y ∈ P.edgeSet ℝ i)
    (hyv : ∀ j, y ≠ P j) : ∃ ρ > 0, ∃ σ : ℝ, σ ≠ 0 ∧ ∀ z ∈ ball y ρ,
      (z ∈ P.boundary ℝ ↔ cross (vB P i) (z - y) = 0) ∧
      (z ∈ filledHull (P.boundary ℝ) ↔ 0 ≤ σ * cross (vB P i) (z - y)) := by
  have : NeZero m := ⟨fun h => by subst h; exact i.elim0⟩
  obtain ⟨ρ, hρ, hline⟩ := exists_ball_eq_line hs hy hyv
  set B := vB P i
  set C := P.boundary ℝ
  have hB0 : B ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges i).symm
  have hB := norm_pos_iff.mpr hB0
  have hJ := hs.isJordanCurve_boundary
  -- the two open half-discs
  have hlin : IsLinearMap ℝ (fun z : ℂ => cross B z) :=
    ⟨fun a b => cross_add_right B a b, fun c a => by rw [cross_smul_right, smul_eq_mul]⟩
  let U : ℝ → Set ℂ := fun e => ball y ρ ∩ {z | 0 < e * cross B (z - y)}
  have hU : ∀ e : ℝ, IsPreconnected (U e) := by
    intro e
    refine ((convex_ball y ρ).inter ?_).isPreconnected
    have : {z | 0 < e * cross B (z - y)} = {z | e * cross B y < e * cross B z} := by
      ext z; simp only [mem_ofPred_eq, cross_sub_right]; constructor <;> intro h <;> linarith
    rw [this]
    exact convex_halfSpace_gt ⟨fun a b => by rw [cross_add_right]; ring,
      fun c a => by rw [cross_smul_right, smul_eq_mul]; ring⟩ _
  have hUC : ∀ e : ℝ, Disjoint (U e) C := by
    intro e
    rw [Set.disjoint_left]
    rintro z ⟨hz, hpos⟩ hzC
    have h0 := (hline z hz).mp hzC
    rw [mem_ofPred_eq, h0, mul_zero] at hpos
    exact lt_irrefl _ hpos
  -- two test points
  set δ := ρ / (2 * ‖B‖)
  have hδ : 0 < δ := by positivity
  set a := y + δ • (I * B)
  set b := y + (-δ) • (I * B)
  have hnorm : ∀ c : ℝ, ‖c • (I * B)‖ = |c| * ‖B‖ := fun c => by
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Real.norm_eq_abs]
  have hδρ : δ * ‖B‖ < ρ := by
    have : δ * ‖B‖ = ρ / 2 := by simp only [δ]; field_simp
    linarith
  have haB : a ∈ ball y ρ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hnorm, abs_of_pos hδ]; exact hδρ
  have hbB : b ∈ ball y ρ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hnorm, abs_neg, abs_of_pos hδ]; exact hδρ
  have hca : cross B (a - y) = δ * ‖B‖ ^ 2 := by
    rw [add_sub_cancel_left, cross_smul_right, cross_I_mul_self]
  have hcb : cross B (b - y) = -(δ * ‖B‖ ^ 2) := by
    rw [add_sub_cancel_left, cross_smul_right, cross_I_mul_self]; ring
  have hq : 0 < δ * ‖B‖ ^ 2 := by positivity
  have hline' : ∀ z ∈ ball y ρ, z ∈ C ↔ (starRingEnd ℂ B * (z - y)).im = 0 := by
    intro z hz; rw [← cross_eq_im]; exact hline z hz
  have hsep : a ∈ filledHull C ↔ b ∉ filledHull C :=
    hJ.mem_filledHull_iff_notMem_filledHull_of_locally_eq_line hline' haB hbB
      (by rw [← cross_eq_im, hca]; exact hq) (by rw [← cross_eq_im, hcb]; linarith)
  classical
  refine ⟨ρ, hρ, if a ∈ filledHull C then 1 else -1, by split_ifs <;> norm_num, fun z hz => ?_⟩
  refine ⟨hline z hz, ?_⟩
  rcases lt_trichotomy (cross B (z - y)) 0 with hneg | hzero | hpos
  · have hzU : z ∈ U (-1) := ⟨hz, by rw [mem_ofPred_eq]; linarith⟩
    have hbU : b ∈ U (-1) := ⟨hbB, by rw [mem_ofPred_eq, hcb]; linarith⟩
    rw [mem_filledHull_iff_of_isPreconnected (hU _) (hUC _) hzU hbU]
    split_ifs with ha
    · rw [one_mul]; exact iff_of_false (hsep.mp ha) (not_le.mpr hneg)
    · refine iff_of_true (by by_contra hb; exact ha (hsep.mpr hb)) (by linarith)
  · rw [hzero, mul_zero]
    exact iff_of_true (subset_filledHull ((hline z hz).mpr hzero)) le_rfl
  · have hzU : z ∈ U 1 := ⟨hz, by rw [mem_ofPred_eq]; linarith⟩
    have haU : a ∈ U 1 := ⟨haB, by rw [mem_ofPred_eq, hca]; linarith⟩
    rw [mem_filledHull_iff_of_isPreconnected (hU _) (hUC _) hzU haU]
    split_ifs with ha
    · rw [one_mul]; exact iff_of_true ha hpos.le
    · exact iff_of_false ha (by linarith)

/-- A point just to the left of edge `j`, at any parameter `t₀ ∈ (0, 1)` and as close to the edge
as wanted, lies inside iff the corner at `P j` is reflex exactly when it turns left. -/
theorem exists_left_point (hs : P.IsSimple ℝ) (j : Fin m) (hD : cross (vA P j) (vB P j) ≠ 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ, 0 < δ ∧ δ * ‖vB P j‖ < ρ ∧ P j + t₀ • vB P j + δ • (I * vB P j) ∉ P.boundary ℝ ∧
      (P j + t₀ • vB P j + δ • (I * vB P j) ∈ filledHull (P.boundary ℝ) ↔
        (ReflexAt P j (P (nextIdx j)) ↔ 0 < cross (vA P j) (vB P j))) := by
  have : NeZero m := ⟨fun h => by subst h; exact j.elim0⟩
  have hJ := hs.isJordanCurve_boundary
  obtain ⟨r, hr⟩ := exists_cornerBall hs j hD
  set A := vA P j
  set B := vB P j
  have hA0 := norm_pos_iff.mpr (ne_zero_left_of_cross_ne_zero hD)
  have hB0 := norm_pos_iff.mpr (ne_zero_right_of_cross_ne_zero hD)
  have hr0 := hr.1
  have ht1 : 0 < 1 - t₀ := by linarith [ht₀.2]
  have ht0 := ht₀.1
  set η := min (r / (2 * (‖A‖ + ‖B‖))) (min t₀ (1 - t₀))
  have hη : 0 < η := by positivity
  set κ := min 1 (min (|cross A B| / (‖A‖ * ‖B‖ + 1)) (ρ / (2 * ‖B‖)))
  have hκ : 0 < κ := by have := abs_pos.mpr hD; positivity
  obtain ⟨ε, δ, hε, hεη, hε1, hδ, hδκ, htube⟩ := exists_tube hs j hη hκ
  have hεt : ε < t₀ := lt_of_lt_of_le hεη ((min_le_right _ _).trans (min_le_left _ _))
  have hεt' : ε < 1 - t₀ := lt_of_lt_of_le hεη ((min_le_right _ _).trans (min_le_right _ _))
  have hδε : δ ≤ ε := hδκ.trans (by
    have : κ ≤ 1 := min_le_left _ _
    nlinarith)
  have c1 : δ * (‖A‖ * ‖B‖ + 1) ≤ ε * |cross A B| := by
    have hN : 0 < ‖A‖ * ‖B‖ + 1 := by positivity
    have hκAB : κ ≤ |cross A B| / (‖A‖ * ‖B‖ + 1) := (min_le_right _ _).trans (min_le_left _ _)
    calc δ * (‖A‖ * ‖B‖ + 1) ≤ κ * ε * (‖A‖ * ‖B‖ + 1) :=
          mul_le_mul_of_nonneg_right hδκ hN.le
      _ ≤ |cross A B| / (‖A‖ * ‖B‖ + 1) * ε * (‖A‖ * ‖B‖ + 1) := by gcongr
      _ = ε * |cross A B| := by field_simp
  have c2 : (ε + δ) * (‖A‖ + ‖B‖) < r := by
    have hS : 0 < ‖A‖ + ‖B‖ := by positivity
    have h1 : ε < r / (2 * (‖A‖ + ‖B‖)) := lt_of_lt_of_le hεη (min_le_left _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith
  have hl := hr.left_out hD hJ hε hδ c1 c2
  let T := (fun t : ℝ => P j + t • B + δ • (I * B)) '' Icc ε (1 - ε)
  have hT : IsPreconnected T := isPreconnected_Icc.image _ (by fun_prop)
  have hTC : Disjoint T (P.boundary ℝ) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩
    exact htube t ht
  have ht₀T : t₀ ∈ Icc ε (1 - ε) := ⟨hεt.le, by linarith⟩
  have h1 : P j + ε • B + δ • (I * B) ∈ T := ⟨ε, ⟨le_rfl, hε1⟩, rfl⟩
  have h2 : P j + t₀ • B + δ • (I * B) ∈ T := ⟨t₀, ht₀T, rfl⟩
  have hδρ : δ * ‖B‖ < ρ := by
    have hκρ : κ ≤ ρ / (2 * ‖B‖) := (min_le_right _ _).trans (min_le_right _ _)
    have hε1' : ε < 1 := by linarith
    have : δ < ρ / (2 * ‖B‖) := lt_of_le_of_lt hδκ
      (lt_of_lt_of_le (by nlinarith) hκρ)
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith
  refine ⟨δ, hδ, hδρ, htube t₀ ht₀T, ?_⟩
  rw [← mem_filledHull_iff_of_isPreconnected hT hTC h1 h2, hl.2, (reflexAt_iff_zm hr hD).1]

/-- **One side bit in `ℂ`** (the bit `L` of lem:sf, exported): there is `L` such that at every
point `x` of an edge that is not a vertex and in every direction `Z` transversal to the edge, the
germ `x + δ Z` is off the polygon and inside iff `L ↔ (Z points to the left)`. -/
theorem exists_side_C (hs : P.IsSimple ℝ) (hD : ∀ k, cross (vA P k) (vB P k) ≠ 0) :
    ∃ L : Prop, ∀ j, ∀ x ∈ P.edgeSet ℝ j, (∀ k, x ≠ P k) → ∀ Z : ℂ, cross (vB P j) Z ≠ 0 →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), x + δ • Z ∉ P.boundary ℝ ∧
        (x + δ • Z ∈ filledHull (P.boundary ℝ) ↔ (L ↔ 0 < cross (vB P j) Z)) := by
  obtain ⟨L, hL⟩ := exists_reflex_iff_cross hs hD
  refine ⟨L, fun j x hx hxv Z hZ => ?_⟩
  set B := vB P j
  obtain ⟨ρ, hρ, σ, hσ, hdisk⟩ := exists_halfDisk_C hs hx hxv
  obtain ⟨t₀, ht₀, rfl⟩ := mem_edgeSet_iff.mp hx
  have ht₀' : t₀ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht₀.1 fun h => hxv j ?_,
      lt_of_le_of_ne ht₀.2 fun h => hxv (finRotate m j) ?_⟩
    · rw [← h, zero_smul, add_zero]
    · rw [h, one_smul]; abel
  obtain ⟨δ₁, hδ₁, hδ₁ρ, -, hmem⟩ := exists_left_point hs j (hD j) ht₀' hρ
  set x := P j + t₀ • (P (finRotate m j) - P j)
  have hxe : P j + t₀ • B + δ₁ • (I * B) = x + δ₁ • (I * B) := rfl
  rw [hxe] at hmem
  have hB0 : B ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges j).symm
  have hB := norm_pos_iff.mpr hB0
  have hy₁ : x + δ₁ • (I * B) ∈ ball x ρ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_mul, Complex.norm_I,
      one_mul, Real.norm_eq_abs, abs_of_pos hδ₁]; exact hδ₁ρ
  have hσL : 0 < σ ↔ L := by
    have h := (hdisk _ hy₁).2
    rw [add_sub_cancel_left, cross_smul_right, cross_I_mul_self, hmem, hL j] at h
    have hq : 0 < δ₁ * ‖B‖ ^ 2 := by positivity
    rw [mul_nonneg_iff_of_pos_right hq, nonneg_iff_pos_of_ne hσ] at h
    rw [← h]
    tauto
  have hT : 0 < ρ / (‖Z‖ + 1) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hT] with δ hδ
  have hzB : x + δ • Z ∈ ball x ρ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hδ.1]
    have := hδ.2
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith [norm_nonneg Z]
  have hc : cross B (x + δ • Z - x) = δ * cross B Z := by
    rw [add_sub_cancel_left, cross_smul_right]
  have hcne : δ * cross B Z ≠ 0 := mul_ne_zero hδ.1.ne' hZ
  refine ⟨fun hC => hcne (hc ▸ ((hdisk _ hzB).1.mp hC)), ?_⟩
  rw [(hdisk _ hzB).2, hc, nonneg_iff_pos_of_ne (mul_ne_zero hσ hcne), ← mul_assoc,
    mul_comm σ δ, mul_assoc, mul_pos_iff_of_pos_left hδ.1, pos_mul_iff hσ hZ, hσL]

end Planar

namespace PolygonChart

theorem map_germ (φ : ℂ →ᵃ[ℝ] Pt) (v w : ℂ) (t : ℝ) :
    φ v + t • (φ v - φ w) = φ (v + t • (v - w)) := by
  have h1 := φ.linear_apply_vsub (v + t • (v - w)) v
  have h2 := φ.linear_apply_vsub v w
  simp only [vsub_eq_sub, add_sub_cancel_left, map_smul] at h1 h2
  rw [← h2, h1]
  abel

end PolygonChart

section Statements

variable {m : ℕ} {p : Polygon Pt m} {H : AffineSubspace ℝ Pt}

/-- **Corner germs** (`ℝ³`): the germ of the ray from vertex `i` away from the next vertex is
eventually off the polygon, and it lies in the region iff the corner is reflex. -/
theorem _root_.Polygon.eventually_mem_regionIn_iff_isReflexCorner
    (hH : Module.finrank ℝ H.direction = 2) (hmem : ∀ i, p i ∈ H) (hs : p.IsSimple ℝ)
    (hns : p.HasNoStraightAngles) (i : Fin m) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), p i + t • (p i - p (nextIdx i)) ∉ p.boundary ℝ ∧
      (p i + t • (p i - p (nextIdx i)) ∈ regionIn H (p.boundary ℝ) ↔ p.IsReflexCorner H i) := by
  obtain ⟨φ, P, hφ, hrange, heq⟩ := exists_polygon_chart hH hmem
  have hsP := (PolygonChart.isSimple_iff hφ heq).mp hs
  have hpk : ∀ j, p j = φ (P j) := fun j => by rw [heq, Polygon.map_apply]
  have hreg : regionIn H (p.boundary ℝ) = φ '' filledHull (P.boundary ℝ) :=
    PolygonChart.regionIn_eq hφ hrange heq
  rw [hreg, PolygonChart.isReflexCorner_iff hφ hrange heq, PolygonChart.boundary_eq heq]
  simp only [hpk, PolygonChart.map_germ, hφ.mem_set_image]
  exact eventually_germ_next hsP i (PolygonChart.cross_ne_zero hsP heq hns i)

/-- **Corner germs** (`ℝ³`), read along the incoming edge. -/
theorem _root_.Polygon.eventually_mem_regionIn_iff_isReflexCorner_prev
    (hH : Module.finrank ℝ H.direction = 2) (hmem : ∀ i, p i ∈ H) (hs : p.IsSimple ℝ)
    (hns : p.HasNoStraightAngles) (i : Fin m) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), p i + t • (p i - p (prevIdx i)) ∉ p.boundary ℝ ∧
      (p i + t • (p i - p (prevIdx i)) ∈ regionIn H (p.boundary ℝ) ↔ p.IsReflexCorner H i) := by
  obtain ⟨φ, P, hφ, hrange, heq⟩ := exists_polygon_chart hH hmem
  have hsP := (PolygonChart.isSimple_iff hφ heq).mp hs
  have hpk : ∀ j, p j = φ (P j) := fun j => by rw [heq, Polygon.map_apply]
  have hreg : regionIn H (p.boundary ℝ) = φ '' filledHull (P.boundary ℝ) :=
    PolygonChart.regionIn_eq hφ hrange heq
  rw [hreg, PolygonChart.isReflexCorner_iff hφ hrange heq, PolygonChart.boundary_eq heq]
  simp only [hpk, PolygonChart.map_germ, hφ.mem_set_image]
  exact eventually_germ_prev hsP i (PolygonChart.cross_ne_zero hsP heq hns i)

end Statements


/-! ### Chart helpers -/

namespace PolygonChart

theorem map_add_smul (φ : ℂ →ᵃ[ℝ] Pt) (x Z : ℂ) (s : ℝ) :
    φ x + s • φ.linear Z = φ (x + s • Z) := by
  have := φ.map_vadd x (s • Z)
  rw [vadd_eq_add, vadd_eq_add, map_smul] at this
  rw [add_comm x, this, add_comm]

theorem cross_linear_dot (φ : ℂ →ᵃ[ℝ] Pt) (u w : ℂ) (N : Fin 3 → ℝ) :
    (WithLp.ofLp (φ.linear u) ⨯₃ WithLp.ofLp (φ.linear w)) ⬝ᵥ N =
      cross u w * normalConst φ N := by
  rw [ofLp_linear_eq φ u, ofLp_linear_eq φ w, cross_comb, smul_dotProduct, smul_eq_mul,
    normalConst, cross]

theorem preimage_val_image {H : AffineSubspace ℝ Pt} {φ : ℂ →ᵃ[ℝ] Pt}
    (hφ : Function.Injective φ) (hrange : Set.range φ = H) (S : Set ℂ) :
    ((↑) : H → Pt) ⁻¹' (φ '' S) = chartHomeomorph φ hφ hrange '' S := by
  ext ⟨y, hy⟩
  simp only [mem_preimage, mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, Subtype.ext rfl⟩
  · rintro ⟨z, hz, hzy⟩; exact ⟨z, hz, congrArg Subtype.val hzy⟩

theorem filledHull_boundary_zero (P : Polygon ℂ 0) : filledHull (P.boundary ℝ) = ∅ := by
  have hb : P.boundary ℝ = ∅ := by simp [Polygon.boundary]
  rw [hb, Set.eq_empty_iff_forall_notMem]
  intro z
  exact notMem_filledHull_of_ray one_ne_zero fun t _ h => h

theorem isCompact_filledHull {m : ℕ} (P : Polygon ℂ m) : IsCompact (filledHull (P.boundary ℝ)) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_boundary (P := P)).isClosed_filledHull
    (isBounded_filledHull.mpr (isCompact_iUnion fun j => isCompact_edgeSet (P := P) j).isBounded)

end PolygonChart

/-! ### The region in `ℝ³` -/

section Region

variable {m : ℕ} {p : Polygon Pt m} {H : AffineSubspace ℝ Pt}

/-- The region of a planar polygon is compact. -/
theorem _root_.Polygon.isCompact_regionIn (hH : Module.finrank ℝ H.direction = 2)
    (hmem : ∀ i, p i ∈ H) : IsCompact (p.regionIn H) := by
  obtain ⟨φ, P, hφ, hrange, heq⟩ := exists_polygon_chart hH hmem
  rw [PolygonChart.regionIn_eq hφ hrange heq]
  exact (PolygonChart.isCompact_filledHull P).image (AffineMap.continuous_of_finiteDimensional φ)

/-- The region of a planar polygon is closed. -/
theorem _root_.Polygon.isClosed_regionIn (hH : Module.finrank ℝ H.direction = 2)
    (hmem : ∀ i, p i ∈ H) : IsClosed (p.regionIn H) :=
  (Polygon.isCompact_regionIn hH hmem).isClosed

/-- **The frontier of the region within its plane is the polygon.** -/
theorem _root_.Polygon.frontier_regionIn (hH : Module.finrank ℝ H.direction = 2)
    (hmem : ∀ i, p i ∈ H) (hs : p.IsSimple ℝ) :
    frontier (((↑) : H → Pt) ⁻¹' p.regionIn H) = ((↑) : H → Pt) ⁻¹' p.boundary ℝ := by
  obtain ⟨φ, P, hφ, hrange, heq⟩ := exists_polygon_chart hH hmem
  have hsP := (PolygonChart.isSimple_iff hφ heq).mp hs
  rw [PolygonChart.regionIn_eq hφ hrange heq, PolygonChart.boundary_eq heq,
    PolygonChart.preimage_val_image hφ hrange, PolygonChart.preimage_val_image hφ hrange,
    ← Homeomorph.image_frontier]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [PolygonChart.filledHull_boundary_zero, frontier_empty, image_empty]
    simp [Polygon.boundary]
  · have : NeZero m := ⟨hm.ne'⟩
    rw [hsP.isJordanCurve_boundary.frontier_filledHull]

/-- **Half-disc at an interior point of a side** (`ℝ³`). Near a point `x` of edge `i` that is not
a vertex, within the plane, the polygon is the line of the edge and the region is one closed
half-disc: with the side function `y ↦ ((p (i+1) - p i) × (y - x)) · N`, there is `σ ≠ 0` such
that `y` is on the polygon iff the side function vanishes, and in the region iff
`σ · side ≥ 0`. -/
theorem _root_.Polygon.exists_halfDisk {N : Fin 3 → ℝ} (hH : Module.finrank ℝ H.direction = 2)
    (hN : N ≠ 0) (hperp : ∀ v ∈ H.direction, N ⬝ᵥ WithLp.ofLp v = 0) (hmem : ∀ i, p i ∈ H)
    (hs : p.IsSimple ℝ) {i : Fin m} {x : Pt} (hx : x ∈ p.edgeSet ℝ i) (hxv : ∀ j, x ≠ p j) :
    ∃ ρ > 0, ∃ σ : ℝ, σ ≠ 0 ∧ ∀ y ∈ H, dist y x < ρ →
      (y ∈ p.boundary ℝ ↔
        (WithLp.ofLp (p (nextIdx i) - p i) ⨯₃ WithLp.ofLp (y - x)) ⬝ᵥ N = 0) ∧
      (y ∈ p.regionIn H ↔
        0 ≤ σ * ((WithLp.ofLp (p (nextIdx i) - p i) ⨯₃ WithLp.ofLp (y - x)) ⬝ᵥ N)) := by
  obtain ⟨φ, P, hφ, hrange, heq⟩ := exists_polygon_chart hH hmem
  have hsP := (PolygonChart.isSimple_iff hφ heq).mp hs
  have hpk : ∀ j, p j = φ (P j) := fun j => by rw [heq, Polygon.map_apply]
  have hE : p.edgeSet ℝ i = φ '' P.edgeSet ℝ i := by rw [heq, Polygon.edgeSet_map]
  rw [hE] at hx
  obtain ⟨x', hx', rfl⟩ := hx
  have hxv' : ∀ j, x' ≠ P j := fun j h => hxv j (by rw [h, hpk])
  obtain ⟨ρ, hρ, σ, hσ, hdisk⟩ := exists_halfDisk_C hsP hx' hxv'
  obtain ⟨K, hK⟩ := affineMap_exists_antilipschitzWith φ hφ
  set c := PolygonChart.normalConst φ N
  have hc : c ≠ 0 := PolygonChart.normalConst_ne_zero hφ hrange hN hperp
  have hcc : 0 < c * c := mul_self_pos.mpr hc
  refine ⟨ρ / (K + 1), by positivity, σ * c, mul_ne_zero hσ hc, fun y hy hyx => ?_⟩
  obtain ⟨z, rfl⟩ : y ∈ Set.range φ := by rw [hrange]; exact hy
  have hz : z ∈ ball x' ρ := by
    rw [mem_ball]
    have h1 := hK.le_mul_dist z x'
    rw [lt_div_iff₀ (by positivity)] at hyx
    have hK0 : (0 : ℝ) ≤ K := K.2
    nlinarith [dist_nonneg (x := φ z) (y := φ x')]
  have hside : (WithLp.ofLp (p (nextIdx i) - p i) ⨯₃ WithLp.ofLp (φ z - φ x')) ⬝ᵥ N =
      cross (vB P i) (z - x') * c := by
    rw [hpk, hpk, PolygonChart.sub_eq_linear, PolygonChart.sub_eq_linear,
      PolygonChart.cross_linear_dot]
    rfl
  rw [hside, PolygonChart.boundary_eq heq, hφ.mem_set_image, Polygon.regionIn,
    PolygonChart.boundary_eq heq, regionIn_chart' φ hφ hrange, hφ.mem_set_image,
    (hdisk z hz).1, (hdisk z hz).2, mul_eq_zero, or_iff_left hc,
    show σ * c * (cross (vB P i) (z - x') * c) = σ * cross (vB P i) (z - x') * (c * c) by ring,
    mul_nonneg_iff_of_pos_right hcc]
  exact ⟨Iff.rfl, Iff.rfl⟩

end Region


/-! ### The open interior and the side bit (used for orientability) -/

section Interior

variable {m : ℕ} {p : Polygon Pt m} {H : AffineSubspace ℝ Pt}

/-- The polygon lies in its region. -/
theorem _root_.Polygon.boundary_subset_regionIn (hmem : ∀ i, p i ∈ H) :
    p.boundary ℝ ⊆ p.regionIn H := by
  intro x hx
  obtain ⟨i, s, -, rfl⟩ := mem_iUnion.mp hx
  have hxH : AffineMap.lineMap (p i) (p (finRotate m i)) s ∈ H :=
    AffineMap.lineMap_mem s (hmem i) (hmem _)
  exact ⟨⟨_, hxH⟩, subset_filledHull (show _ ∈ p.boundary ℝ from hx), rfl⟩

theorem regionIn_sdiff_eq_image {φ : ℂ →ᵃ[ℝ] Pt} {P : Polygon ℂ m} (hφ : Function.Injective φ)
    (hrange : Set.range φ = H) (heq : p = P.map φ) :
    p.regionIn H \ p.boundary ℝ = φ '' (filledHull (P.boundary ℝ) \ P.boundary ℝ) := by
  rw [PolygonChart.regionIn_eq hφ hrange heq, PolygonChart.boundary_eq heq, Set.image_sdiff hφ]

/-- **The open interior is open in the plane**, metric form. -/
theorem _root_.Polygon.exists_ball_regionIn (hH : Module.finrank ℝ H.direction = 2)
    (hmem : ∀ i, p i ∈ H) {x : Pt} (hx : x ∈ p.regionIn H \ p.boundary ℝ) :
    ∃ r > 0, ∀ z ∈ H, dist z x < r → z ∈ p.regionIn H \ p.boundary ℝ := by
  obtain ⟨φ, P, hφ, hrange, heq⟩ := exists_polygon_chart hH hmem
  rw [regionIn_sdiff_eq_image hφ hrange heq] at hx ⊢
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp (isClosed_boundary (P := P)).isOpen_filledHull_sdiff x' hx'
  obtain ⟨K, hK⟩ := affineMap_exists_antilipschitzWith φ hφ
  refine ⟨r / (K + 1), by positivity, fun y hy hyx => ?_⟩
  obtain ⟨z, rfl⟩ : y ∈ Set.range φ := by rw [hrange]; exact hy
  refine mem_image_of_mem φ (hball ?_)
  rw [mem_ball]
  have h1 := hK.le_mul_dist z x'
  rw [lt_div_iff₀ (by positivity)] at hyx
  have hK0 : (0 : ℝ) ≤ K := K.2
  nlinarith [dist_nonneg (x := φ z) (y := φ x')]

/-- **The open interior is preconnected.** -/
theorem _root_.Polygon.isPreconnected_regionIn_sdiff (hH : Module.finrank ℝ H.direction = 2)
    (hmem : ∀ i, p i ∈ H) (hs : p.IsSimple ℝ) :
    IsPreconnected (p.regionIn H \ p.boundary ℝ) := by
  obtain ⟨φ, P, hφ, hrange, heq⟩ := exists_polygon_chart hH hmem
  have hsP := (PolygonChart.isSimple_iff hφ heq).mp hs
  rw [regionIn_sdiff_eq_image hφ hrange heq]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [PolygonChart.filledHull_boundary_zero, empty_sdiff, image_empty]
    exact isPreconnected_empty
  · have : NeZero m := ⟨hm.ne'⟩
    exact hsP.isJordanCurve_boundary.isConnected_filledHull_sdiff.isPreconnected.image _
      (AffineMap.continuous_of_finiteDimensional φ).continuousOn

/-- The left normal `N × v` of a vector `v` of a plane with normal `N`. -/
def leftNormal (N : Fin 3 → ℝ) (v : Pt) : Pt := WithLp.toLp 2 (N ⨯₃ WithLp.ofLp v)

/-- A plane direction is exactly a vector orthogonal to the normal. -/
theorem mem_direction_iff_dot {N : Fin 3 → ℝ} (hH : Module.finrank ℝ H.direction = 2)
    (hN : N ≠ 0) (hperp : ∀ v ∈ H.direction, N ⬝ᵥ WithLp.ofLp v = 0) (v : Pt) :
    v ∈ H.direction ↔ N ⬝ᵥ WithLp.ofLp v = 0 := by
  set q : Covec := ![N 0, N 1, N 2, 0]
  have hq : normal q = N := by
    funext k; fin_cases k <;> rfl
  have hq0 : normal q ≠ 0 := by rw [hq]; exact hN
  have hle : H.direction ≤ (plane q).direction := by
    intro w hw
    rw [direction_plane hq0, LinearMap.mem_ker]
    show normal q ⬝ᵥ WithLp.ofLp w = 0
    rw [hq]; exact hperp w hw
  have heqd := Submodule.eq_of_le_of_finrank_eq hle (by rw [hH, finrank_direction_plane hq0])
  rw [heqd, direction_plane hq0, LinearMap.mem_ker]
  show normal q ⬝ᵥ WithLp.ofLp v = 0 ↔ _
  rw [hq]

/-- **One side bit per polygon** (`ℝ³`; the bit `L` of lem:sf, exported): there is `ℓ = ±1` such
that at every point `x` of an edge `i` that is not a vertex, the germ of `x + ℓ δ (N × d)`,
`d = p (i+1) - p i`, lies in the open interior, and the germ on the other side is outside the
region. -/
theorem exists_side' {N : Fin 3 → ℝ} (hH : Module.finrank ℝ H.direction = 2) (hN : N ≠ 0)
    (hperp : ∀ v ∈ H.direction, N ⬝ᵥ WithLp.ofLp v = 0) (hmem : ∀ i, p i ∈ H)
    (hs : p.IsSimple ℝ) (hns : p.HasNoStraightAngles) :
    ∃ ℓ : ℝ, (ℓ = 1 ∨ ℓ = -1) ∧ ∀ i, ∀ x ∈ p.edgeSet ℝ i, (∀ j, x ≠ p j) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        x + (ℓ * δ) • leftNormal N (p (nextIdx i) - p i) ∈ p.regionIn H \ p.boundary ℝ ∧
        x - (ℓ * δ) • leftNormal N (p (nextIdx i) - p i) ∉ p.regionIn H := by
  classical
  obtain ⟨φ, P, hφ, hrange, heq⟩ := exists_polygon_chart hH hmem
  have hsP := (PolygonChart.isSimple_iff hφ heq).mp hs
  have hpk : ∀ j, p j = φ (P j) := fun j => by rw [heq, Polygon.map_apply]
  obtain ⟨L, hL⟩ := exists_side_C hsP (PolygonChart.cross_ne_zero hsP heq hns)
  set c := PolygonChart.normalConst φ N
  have hc : c ≠ 0 := PolygonChart.normalConst_ne_zero hφ hrange hN hperp
  set ℓ : ℝ := (if L then 1 else -1) * (if 0 < c then 1 else -1)
  refine ⟨ℓ, by simp only [ℓ]; split_ifs <;> norm_num, fun i x hx hxv => ?_⟩
  have hE : p.edgeSet ℝ i = φ '' P.edgeSet ℝ i := by rw [heq, Polygon.edgeSet_map]
  rw [hE] at hx
  obtain ⟨x', hx', rfl⟩ := hx
  have hxv' : ∀ j, x' ≠ P j := fun j h => hxv j (by rw [h, hpk])
  set B := vB P i
  set d := p (nextIdx i) - p i
  have hd : d = φ.linear B := by
    simp only [d]; rw [hpk, hpk, PolygonChart.sub_eq_linear]; rfl
  have hdH : d ∈ H.direction := AffineSubspace.vsub_mem_direction (hmem _) (hmem _)
  set w := leftNormal N d
  have hwH : w ∈ H.direction := by
    rw [mem_direction_iff_dot hH hN hperp]
    exact dot_self_cross N (WithLp.ofLp d)
  -- `w` is the image of a direction `Z` of the chart
  obtain ⟨Z, hZ⟩ : ∃ Z, φ.linear Z = w := by
    have h0 : φ 0 ∈ H := by rw [← SetLike.mem_coe, ← hrange]; exact mem_range_self 0
    have h1 := AffineSubspace.vadd_mem_of_mem_direction hwH h0
    obtain ⟨z, hz⟩ : w +ᵥ φ 0 ∈ Set.range φ := by rw [hrange]; exact h1
    refine ⟨z - 0, ?_⟩
    rw [← PolygonChart.sub_eq_linear, hz, vadd_eq_add, add_sub_cancel_right]
  -- the sign of `cross B Z` is the sign of `c`
  have hw0 : WithLp.ofLp w ≠ 0 := by
    show N ⨯₃ WithLp.ofLp d ≠ 0
    rw [crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff]
    intro a b hab
    have hdN : N ⬝ᵥ WithLp.ofLp d = 0 := hperp d hdH
    have hd0 : WithLp.ofLp d ≠ 0 := by
      intro h0
      apply hs.hasNondegenerateEdges i
      have : d = 0 := WithLp.ofLp_injective 2 (by rw [h0]; rfl)
      exact (sub_eq_zero.mp this).symm
    have h1 := congrArg (fun v => N ⬝ᵥ v) hab
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hdN, mul_zero, add_zero,
      dotProduct_zero] at h1
    have hNN := Stable.dotProduct_self_pos hN
    have ha : a = 0 := (mul_eq_zero.mp h1).resolve_right hNN.ne'
    rw [ha, zero_smul, zero_add, smul_eq_zero] at hab
    exact ⟨ha, hab.resolve_right hd0⟩
  have hpos : 0 < cross B Z * c := by
    rw [← PolygonChart.cross_linear_dot, ← hd, hZ, dotProduct_comm, triple_product_permutation,
      triple_product_permutation]
    exact Stable.dotProduct_self_pos hw0
  have hcZ : cross B Z ≠ 0 := fun h => by rw [h, zero_mul] at hpos; exact lt_irrefl _ hpos
  have hℓ : ℓ ≠ 0 := by simp only [ℓ]; split_ifs <;> norm_num
  have hgood : (L ↔ 0 < cross B (ℓ • Z)) := by
    rw [cross_smul_right]
    simp only [ℓ]
    by_cases hLL : L <;> by_cases hc' : 0 < c <;> simp only [hLL, hc', ite_true, ite_false] <;>
      constructor <;> intro h <;> first | trivial | nlinarith
  have hbad : ¬ (L ↔ 0 < cross B (-ℓ • Z)) := by
    rw [cross_smul_right]
    simp only [ℓ]
    by_cases hLL : L <;> by_cases hc' : 0 < c <;> simp only [hLL, hc', ite_true, ite_false] <;>
      intro h
    all_goals first
      | exact absurd (h.mp trivial) (by nlinarith)
      | exact h.mpr (by nlinarith)
  have hcl : cross B (ℓ • Z) ≠ 0 := by rw [cross_smul_right]; exact mul_ne_zero hℓ hcZ
  have hcl' : cross B (-ℓ • Z) ≠ 0 := by
    rw [cross_smul_right]; exact mul_ne_zero (neg_ne_zero.mpr hℓ) hcZ
  filter_upwards [hL i x' hx' hxv' _ hcl, hL i x' hx' hxv' _ hcl'] with δ h1 h2
  have e1 : φ x' + (ℓ * δ) • w = φ (x' + δ • (ℓ • Z)) := by
    rw [← hZ, PolygonChart.map_add_smul, smul_smul, mul_comm]
  have e2 : φ x' - (ℓ * δ) • w = φ (x' + δ • (-ℓ • Z)) := by
    rw [sub_eq_add_neg, ← neg_smul, ← hZ, PolygonChart.map_add_smul, smul_smul]
    congr 2; ring_nf
  rw [e1, e2, regionIn_sdiff_eq_image hφ hrange heq, hφ.mem_set_image, Polygon.regionIn,
    PolygonChart.boundary_eq heq, regionIn_chart' φ hφ hrange, hφ.mem_set_image]
  exact ⟨⟨h1.2.mpr hgood, h1.1⟩, fun h => hbad (h2.2.mp h)⟩

end Interior

end K12

end

end
