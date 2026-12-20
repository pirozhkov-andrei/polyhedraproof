module

public import K12.Polygon.Corner
/-!
# Simple polygons in `ℂ`: corners, the orientation bit

For a simple polygon `P` in `ℂ` with no straight angles:
* every vertex has a corner ball (`exists_cornerBall`), so the two readings of reflexness at a
  corner agree (`reflexAt_next_iff_prev`);
* the side of the edges on which the inside lies is the same for all edges (edge tubes,
  `exists_tube`), so there is one bit `L` with
  `reflex k ↔ (L ↔ cross (P k - P (k-1)) (P (k+1) - P k) < 0)` (`exists_reflex_iff_cross`;
  paper: lem:sf).
-/

@[expose] public section

noncomputable section

namespace K12.Planar

open Set Metric Filter Topology TauCeti Complex

/-! ### Cyclic induction on `Fin m` -/

open Fin.NatCast in
theorem fin_cyclic_induction {m : ℕ} [NeZero m] (p : Fin m → Prop)
    (h : ∀ j, p j → p (finRotate m j)) (j₀ : Fin m) (hj₀ : p j₀) : ∀ k, p k := by
  have key : ∀ i : ℕ, p (j₀ + (Nat.cast i : Fin m)) := by
    intro i
    induction i with
    | zero => simpa using hj₀
    | succ i ih =>
      have := h _ ih
      rwa [finRotate_apply, add_assoc, ← Nat.cast_one, ← Nat.cast_add] at this
  intro k
  have := key (k - j₀).val
  rwa [Fin.cast_val_eq_self, add_sub_cancel] at this

theorem finRotate_prevIdx {m : ℕ} (k : Fin m) : finRotate m (prevIdx k) = k :=
  (finRotate m).apply_symm_apply k

theorem prevIdx_finRotate {m : ℕ} (k : Fin m) : prevIdx (finRotate m k) = k :=
  (finRotate m).symm_apply_apply k

variable {m : ℕ} (P : Polygon ℂ m)

/-- The vector from vertex `k` back to the previous vertex. -/
def vA (k : Fin m) : ℂ := P (prevIdx k) - P k

/-- The vector from vertex `k` to the next vertex. -/
def vB (k : Fin m) : ℂ := P (nextIdx k) - P k

/-- Reflexness in `ℂ`: a germ of the ray from `P k` away from `w` lies inside the boundary. -/
def ReflexAt (k : Fin m) (w : ℂ) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), P k + t • (P k - w) ∈ filledHull (P.boundary ℝ) \ P.boundary ℝ

variable {P}

theorem mem_edgeSet_iff {j : Fin m} {z : ℂ} :
    z ∈ P.edgeSet ℝ j ↔ ∃ s ∈ Icc (0 : ℝ) 1, z = P j + s • (P (finRotate m j) - P j) := by
  simp only [Polygon.edgeSet, affineSegment, mem_image, AffineMap.lineMap_apply_module']
  constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, by abel⟩
  · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, by abel⟩

theorem isClosed_edgeSet (j : Fin m) : IsClosed (P.edgeSet ℝ j) :=
  (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed

theorem isCompact_edgeSet (j : Fin m) : IsCompact (P.edgeSet ℝ j) :=
  isCompact_Icc.image AffineMap.lineMap_continuous

theorem isClosed_boundary : IsClosed (P.boundary ℝ) :=
  isClosed_iUnion_of_finite fun j => isClosed_edgeSet j

/-- On a ray `v + s • W` with `s ∈ [0,1)`: membership in the frame coordinates. -/
theorem mem_ray_iff_A {v A B z : ℂ} (hD : cross A B ≠ 0) (hα : |fα v A B z| < 1) :
    (∃ s ∈ Icc (0 : ℝ) 1, z = v + s • A) ↔ fβ v A B z = 0 ∧ 0 ≤ fα v A B z := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    have e : v + s • A = v + s • A + (0 : ℝ) • B := by simp
    rw [e, fα_vadd hD, fβ_vadd hD]
    exact ⟨rfl, hs.1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fα v A B z, ⟨h2, (lt_of_abs_lt hα).le⟩, ?_⟩
    conv_lhs => rw [eq_frame (v := v) hD z]
    rw [h1, zero_smul, add_zero]

theorem mem_ray_iff_B {v A B z : ℂ} (hD : cross A B ≠ 0) (hβ : |fβ v A B z| < 1) :
    (∃ s ∈ Icc (0 : ℝ) 1, z = v + s • B) ↔ fα v A B z = 0 ∧ 0 ≤ fβ v A B z := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    have e : v + s • B = v + (0 : ℝ) • A + s • B := by simp
    rw [e, fα_vadd hD, fβ_vadd hD]
    exact ⟨rfl, hs.1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fβ v A B z, ⟨h2, (lt_of_abs_lt hβ).le⟩, ?_⟩
    conv_lhs => rw [eq_frame (v := v) hD z]
    rw [h1, zero_smul, add_zero]

/-- **Every vertex of a simple polygon with a non-straight angle has a corner ball.** -/
theorem exists_cornerBall (hs : P.IsSimple ℝ) (k : Fin m) (hD : cross (vA P k) (vB P k) ≠ 0) :
    ∃ r, CornerBall (P.boundary ℝ) (P k) (vA P k) (vB P k) r := by
  set A := vA P k
  set B := vB P k
  have hA := norm_pos_iff.mpr (ne_zero_left_of_cross_ne_zero hD)
  have hB := norm_pos_iff.mpr (ne_zero_right_of_cross_ne_zero hD)
  have hDa := abs_pos.mpr hD
  -- the other edges stay away from `P k`
  set D := ⋃ (j : Fin m) (_ : j ≠ prevIdx k ∧ j ≠ k), P.edgeSet ℝ j
  have hDc : IsClosed D :=
    isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => isClosed_edgeSet j
  have hkD : P k ∉ D := by
    simp only [D, mem_iUnion, not_exists]
    rintro j ⟨hj1, hj2⟩
    refine hs.apply_notMem_edgeSet (Ne.symm hj2) ?_
    intro e
    apply hj1
    rw [e, prevIdx_finRotate]
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hDc.isOpen_compl (P k) hkD
  set r₂ := |cross A B| / (‖A‖ + ‖B‖)
  have hr₂ : 0 < r₂ := by positivity
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun z hz => ?_⟩
  have hz₁ : z ∈ ball (P k) r₁ := ball_subset_ball (min_le_left _ _) hz
  have hz₂ : ‖z - P k‖ < r₂ := by
    rw [mem_ball, dist_eq_norm] at hz; exact lt_of_lt_of_le hz (min_le_right _ _)
  have hα : |fα (P k) A B z| < 1 := by
    refine lt_of_le_of_lt (abs_fα_le z) ?_
    rw [div_lt_one hDa]
    calc ‖z - P k‖ * ‖B‖ < r₂ * ‖B‖ := mul_lt_mul_of_pos_right hz₂ hB
      _ ≤ r₂ * (‖A‖ + ‖B‖) := mul_le_mul_of_nonneg_left (by linarith) hr₂.le
      _ = |cross A B| := div_mul_cancel₀ _ (by positivity)
  have hβ : |fβ (P k) A B z| < 1 := by
    refine lt_of_le_of_lt (abs_fβ_le z) ?_
    rw [div_lt_one hDa]
    calc ‖A‖ * ‖z - P k‖ < ‖A‖ * r₂ := mul_lt_mul_of_pos_left hz₂ hA
      _ ≤ (‖A‖ + ‖B‖) * r₂ := mul_le_mul_of_nonneg_right (by linarith) hr₂.le
      _ = |cross A B| := mul_div_cancel₀ _ (by positivity)
  have hzD : z ∉ D := hball₁ hz₁
  -- in the ball, the boundary is the union of the two edges at `P k`
  have hC : z ∈ P.boundary ℝ ↔ z ∈ P.edgeSet ℝ (prevIdx k) ∨ z ∈ P.edgeSet ℝ k := by
    constructor
    · intro hzC
      obtain ⟨j, hj⟩ := mem_iUnion.mp hzC
      by_cases h1 : j = prevIdx k
      · exact Or.inl (h1 ▸ hj)
      by_cases h2 : j = k
      · exact Or.inr (h2 ▸ hj)
      exact absurd (mem_iUnion₂.mpr ⟨j, ⟨h1, h2⟩, hj⟩) hzD
    · rintro (h | h) <;> exact mem_iUnion.mpr ⟨_, h⟩
  rw [hC, ← mem_ray_iff_A hD hα, ← mem_ray_iff_B hD hβ, mem_edgeSet_iff, mem_edgeSet_iff,
    finRotate_prevIdx]
  have e1 : (∃ s ∈ Icc (0 : ℝ) 1, z = P (prevIdx k) + s • (P k - P (prevIdx k))) ↔
      ∃ s ∈ Icc (0 : ℝ) 1, z = P k + s • A := by
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simp only [A, vA]; module⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simp only [A, vA]; module⟩
  rw [e1]
  rfl

/-- **The two readings of reflexness at a corner agree** (ℂ form of
`Polygon.isReflexCorner_iff_prev`), and both say that `Q⁻` is inside. -/
theorem reflexAt_iff_zm {k : Fin m} {r : ℝ}
    (hr : CornerBall (P.boundary ℝ) (P k) (vA P k) (vB P k) r)
    (hD : cross (vA P k) (vB P k) ≠ 0) :
    (ReflexAt P k (P (nextIdx k)) ↔ CornerBall.zm (P k) (vA P k) (vB P k) r ∈
        filledHull (P.boundary ℝ)) ∧
      (ReflexAt P k (P (prevIdx k)) ↔ CornerBall.zm (P k) (vA P k) (vB P k) r ∈
        filledHull (P.boundary ℝ)) := by
  constructor
  · rw [← hr.germ_iff hD (Or.inr rfl)]
    simp only [ReflexAt, vB, neg_sub]
  · rw [← hr.germ_iff hD (Or.inl rfl)]
    simp only [ReflexAt, vA, neg_sub]

theorem reflexAt_next_iff_prev (hs : P.IsSimple ℝ) (k : Fin m)
    (hD : cross (vA P k) (vB P k) ≠ 0) :
    ReflexAt P k (P (nextIdx k)) ↔ ReflexAt P k (P (prevIdx k)) := by
  obtain ⟨r, hr⟩ := exists_cornerBall hs k hD
  rw [(reflexAt_iff_zm hr hD).1, (reflexAt_iff_zm hr hD).2]

/-! ### Edge tubes -/

/-- **Edge tube.** Next to the edge `j`, away from its end points, a parallel segment just to
its left misses the polygon. -/
theorem exists_tube (hs : P.IsSimple ℝ) (j : Fin m) {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ) :
    ∃ ε δ : ℝ, 0 < ε ∧ ε < η ∧ ε ≤ 1 - ε ∧ 0 < δ ∧ δ ≤ κ * ε ∧
      ∀ t ∈ Icc ε (1 - ε), P j + t • vB P j + δ • (I * vB P j) ∉ P.boundary ℝ := by
  set B := vB P j
  have hB0 : B ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges j).symm
  have hB := norm_pos_iff.mpr hB0
  set ε := min (η / 2) (1 / 4)
  have hε : 0 < ε := by positivity
  have hεη : ε < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε4 : ε ≤ 1 / 4 := min_le_right _ _
  set S := (fun t : ℝ => P j + t • B) '' Icc ε (1 - ε)
  have hSc : IsCompact S := isCompact_Icc.image (by fun_prop)
  set D := ⋃ (i : Fin m) (_ : i ≠ j), P.edgeSet ℝ i
  have hDc : IsClosed D :=
    isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => isClosed_edgeSet i
  have hSD : S ⊆ Dᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hD
    obtain ⟨i, hi, hiD⟩ := mem_iUnion₂.mp hD
    have hj : P j + t • B ∈ P.edgeSet ℝ j :=
      mem_edgeSet_iff.mpr ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
    rcases hs.eq_vertex_of_mem_edgeSet hi hiD hj with ⟨-, h⟩ | ⟨hij, h⟩
    · -- the point would be `P j`
      have : t • B = 0 := by
        have := congrArg (· - P j) h; simpa using this
      rcases smul_eq_zero.mp this with h0 | h0
      · linarith [ht.1]
      · exact hB0 h0
    · -- the point would be the end `P (finRotate j)` of edge `j`
      subst hij
      have : (t - 1) • B = 0 := by
        rw [sub_smul, one_smul, sub_eq_zero]
        have := congrArg (· - P j) h
        simp only [add_sub_cancel_left] at this
        rw [this]; rfl
      rcases smul_eq_zero.mp this with h0 | h0
      · linarith [ht.2]
      · exact hB0 h0
  obtain ⟨ρ, hρ, hthick⟩ := hSc.exists_thickening_subset_open hDc.isOpen_compl hSD
  set δ := min (κ * ε) (ρ / (2 * ‖B‖))
  have hδ : 0 < δ := by positivity
  refine ⟨ε, δ, hε, hεη, by linarith, hδ, min_le_left _ _, fun t ht hC => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hC
  by_cases hij : i = j
  · -- not on edge `j`: it is strictly to the left of its line
    subst hij
    obtain ⟨s, -, hs'⟩ := mem_edgeSet_iff.mp hi
    have h1 := congrArg (fun z => cross B (z - P i)) hs'
    simp only [show P i + t • B + δ • (I * B) - P i = t • B + δ • (I * B) by abel,
      add_sub_cancel_left, cross_add_right, cross_smul_right, cross_self,
      cross_I_mul_self] at h1
    have : 0 < δ * ‖B‖ ^ 2 := by positivity
    have e : P (finRotate m i) - P i = B := rfl
    rw [e, cross_self, mul_zero] at h1
    linarith
  · -- not on another edge: it is close to `S`
    have hS : P j + t • B ∈ S := mem_image_of_mem _ ht
    have hth : P j + t • B + δ • (I * B) ∈ Metric.thickening ρ S := by
      rw [Metric.mem_thickening_iff]
      refine ⟨_, hS, ?_⟩
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_mul, Complex.norm_I, one_mul,
        Real.norm_eq_abs, abs_of_pos hδ]
      calc δ * ‖B‖ ≤ ρ / (2 * ‖B‖) * ‖B‖ := mul_le_mul_of_nonneg_right (min_le_right _ _)
            (norm_nonneg _)
        _ = ρ / 2 := by field_simp
        _ < ρ := by linarith
    exact hthick hth (mem_iUnion₂.mpr ⟨i, hij, hi⟩)

/-! ### One orientation bit -/

/-- **lem:sf in `ℂ`.** For a simple polygon with no straight angles there is one proposition
`L` ("the inside is on the left of every edge") such that the corner at `P k` is reflex iff
`L ↔ cross (vA P k) (vB P k) > 0`. -/
theorem exists_reflex_iff_cross (hs : P.IsSimple ℝ) (hD : ∀ k, cross (vA P k) (vB P k) ≠ 0) :
    ∃ L : Prop, ∀ k, ReflexAt P k (P (nextIdx k)) ↔ (L ↔ 0 < cross (vA P k) (vB P k)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨True, fun k => k.elim0⟩
  have : NeZero m := ⟨hm.ne'⟩
  have hJ := hs.isJordanCurve_boundary
  choose r hr using fun k => exists_cornerBall hs k (hD k)
  set R := filledHull (P.boundary ℝ)
  let σ : Fin m → Prop := fun k =>
    (CornerBall.zm (P k) (vA P k) (vB P k) (r k) ∈ R ↔ 0 < cross (vA P k) (vB P k))
  have step : ∀ j, σ j ↔ σ (finRotate m j) := by
    intro j
    set k := finRotate m j
    set Aj := vA P j
    set Bj := vB P j
    set Ak := vA P k
    set Bk := vB P k
    have hPk : P k = P j + Bj := by simp only [Bj, vB, nextIdx, k]; abel
    have hAk : Ak = -Bj := by
      simp only [Ak, vA, k, prevIdx_finRotate, hPk]; abel
    have hrj := (hr j).1
    have hrk := (hr k).1
    have hAj0 := norm_pos_iff.mpr (ne_zero_left_of_cross_ne_zero (hD j))
    have hAk0 := norm_pos_iff.mpr (ne_zero_left_of_cross_ne_zero (hD k))
    set η := min (r j / (2 * (‖Aj‖ + ‖Bj‖))) (r k / (2 * (‖Ak‖ + ‖Bk‖)))
    have hη : 0 < η := by positivity
    set κ := min 1 (min (|cross Aj Bj| / (‖Aj‖ * ‖Bj‖ + 1))
      (|cross Ak Bk| / (‖Ak‖ * ‖Bk‖ + 1)))
    have hκ : 0 < κ := by
      have := abs_pos.mpr (hD j); have := abs_pos.mpr (hD k); positivity
    obtain ⟨ε, δ, hε, hεη, hε1, hδ, hδκ, htube⟩ := exists_tube hs j hη hκ
    have hδε : δ ≤ ε := hδκ.trans (by
      have : κ ≤ 1 := min_le_left _ _
      nlinarith)
    have c1 : ∀ (A B : ℂ), κ ≤ |cross A B| / (‖A‖ * ‖B‖ + 1) →
        δ * (‖A‖ * ‖B‖ + 1) ≤ ε * |cross A B| := by
      intro A B hκAB
      have hN : 0 < ‖A‖ * ‖B‖ + 1 := by positivity
      calc δ * (‖A‖ * ‖B‖ + 1) ≤ κ * ε * (‖A‖ * ‖B‖ + 1) :=
            mul_le_mul_of_nonneg_right hδκ hN.le
        _ ≤ |cross A B| / (‖A‖ * ‖B‖ + 1) * ε * (‖A‖ * ‖B‖ + 1) := by gcongr
        _ = ε * |cross A B| := by field_simp
    have c2 : ∀ (A B : ℂ) (ρ : ℝ), 0 < ‖A‖ → η ≤ ρ / (2 * (‖A‖ + ‖B‖)) →
        (ε + δ) * (‖A‖ + ‖B‖) < ρ := by
      intro A B ρ hA hηρ
      have hS : 0 < ‖A‖ + ‖B‖ := by positivity
      have h1 : ε < ρ / (2 * (‖A‖ + ‖B‖)) := lt_of_lt_of_le hεη hηρ
      rw [lt_div_iff₀ (by positivity)] at h1
      nlinarith
    have hl := (hr j).left_out (hD j) hJ hε hδ
      (c1 Aj Bj ((min_le_right _ _).trans (min_le_left _ _)))
      (c2 Aj Bj (r j) hAj0 (min_le_left _ _))
    have hm := (hr k).left_in (hD k) hJ hε hδ
      (c1 Ak Bk ((min_le_right _ _).trans (min_le_right _ _)))
      (c2 Ak Bk (r k) hAk0 (min_le_right _ _))
    let T := (fun t : ℝ => P j + t • Bj + δ • (I * Bj)) '' Icc ε (1 - ε)
    have hT : IsPreconnected T := isPreconnected_Icc.image _ (by fun_prop)
    have hTC : Disjoint T (P.boundary ℝ) := by
      rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩
      exact htube t ht
    have h1 : P j + ε • Bj + δ • (I * Bj) ∈ T := ⟨ε, ⟨le_rfl, hε1⟩, rfl⟩
    have h2 : P k + ε • Ak - δ • (I * Ak) ∈ T := by
      refine ⟨1 - ε, ⟨hε1, le_rfl⟩, ?_⟩
      simp only [hPk, hAk, mul_neg, smul_neg]
      module
    have := mem_filledHull_iff_of_isPreconnected hT hTC h1 h2
    rw [hl.2, hm.2] at this
    exact this
  set j₀ : Fin m := ⟨0, hm⟩
  have hall : ∀ k, σ k ↔ σ j₀ :=
    fin_cyclic_induction (fun k => σ k ↔ σ j₀) (fun j hj => (step j).symm.trans hj) j₀
      Iff.rfl
  refine ⟨σ j₀, fun k => ?_⟩
  rw [(reflexAt_iff_zm (hr k) (hD k)).1]
  have := hall k
  simp only [σ] at this
  tauto

end K12.Planar

end

end
