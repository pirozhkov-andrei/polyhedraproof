module

public import K12.Polygon.Transfer
/-!
# Ray parity for simple polygons (paper: lem:parity)

For a simple polygon `P` in `ℂ`, a point `x` off `P` and a ray `x + t d`, `t > 0`, containing no
vertex, the number of edges met by the ray is odd iff `x` is inside (`odd_card_crossed_iff_C`).
Proof: follow the ray from `x`. Each edge met is met once, transversally, in its relative
interior, and distinct edges are met at distinct parameters. Membership in the filled hull is
constant on pieces of the ray missing the polygon, flips at each crossing (Tau Ceti's local
separation at an interior point of an edge), and is `false` beyond the last crossing. The
`ℝ³` statement (`odd_card_crossed_iff'`) follows by a chart.
-/

@[expose] public section

noncomputable section

namespace K12

open Set Metric Filter Topology TauCeti Complex Planar

namespace Planar

/-- If `cross A B = 0` and `A ≠ 0`, then `B` is a real multiple of `A`. -/
theorem eq_smul_of_cross_eq_zero {A B : ℂ} (hA : A ≠ 0) (h0 : cross A B = 0) :
    B = ((A.re * B.re + A.im * B.im) / (A.re * A.re + A.im * A.im)) • A := by
  have hn : A.re * A.re + A.im * A.im ≠ 0 := by
    rw [← Complex.normSq_apply]; exact (Complex.normSq_pos.mpr hA).ne'
  simp only [cross] at h0
  apply Complex.ext
  · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rw [div_mul_eq_mul_div, eq_div_iff hn]
    linear_combination (-A.im) * h0
  · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    rw [div_mul_eq_mul_div, eq_div_iff hn]
    linear_combination A.re * h0

/-- An unbounded ray missing `C` leaves the filled hull. -/
theorem notMem_filledHull_of_ray {C : Set ℂ} {z w : ℂ} (hw : w ≠ 0)
    (h : ∀ t : ℝ, 0 ≤ t → z + t • w ∉ C) : z ∉ filledHull C := by
  intro hz
  let g : ℝ → ℂ := fun t => z + t • w
  have hg : Continuous g := by fun_prop
  have hS : IsPreconnected (g '' Ici 0) := isPreconnected_Ici.image g hg.continuousOn
  have hz0 : z ∈ g '' Ici 0 := ⟨0, self_mem_Ici, by simp [g]⟩
  have hsub : g '' Ici 0 ⊆ Cᶜ := by
    rintro _ ⟨t, ht, rfl⟩; exact h t ht
  have hb : Bornology.IsBounded (g '' Ici 0) :=
    (mem_filledHull_iff.mp hz).subset (hS.subset_connectedComponentIn hz0 hsub)
  obtain ⟨c, hc⟩ := Metric.isBounded_iff.mp hb
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have ht : 0 ≤ (|c| + 1) / ‖w‖ := by positivity
  have := hc hz0 (mem_image_of_mem g (mem_Ici.mpr ht))
  simp only [g, dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at this
  rw [div_mul_cancel₀ _ hwn.ne'] at this
  linarith [le_abs_self c]

variable {m : ℕ} {P : Polygon ℂ m}

/-- Near a point of an edge that is not a vertex, the polygon is the line of that edge. -/
theorem exists_ball_eq_line (hs : P.IsSimple ℝ) {i : Fin m} {y : ℂ} (hy : y ∈ P.edgeSet ℝ i)
    (hyv : ∀ j, y ≠ P j) : ∃ ρ > 0, ∀ z ∈ ball y ρ,
      z ∈ P.boundary ℝ ↔ cross (vB P i) (z - y) = 0 := by
  set B := vB P i
  have hB0 : B ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges i).symm
  have hB := norm_pos_iff.mpr hB0
  obtain ⟨s, hs01, hys⟩ := mem_edgeSet_iff.mp hy
  have hs0 : s ≠ 0 := by rintro rfl; exact hyv i (by simp [hys])
  have hs1 : s ≠ 1 := by
    rintro rfl
    exact hyv (finRotate m i) (by rw [hys, one_smul]; abel)
  have hs0' : 0 < s := lt_of_le_of_ne hs01.1 (Ne.symm hs0)
  have hs1' : s < 1 := lt_of_le_of_ne hs01.2 hs1
  set D := ⋃ (j : Fin m) (_ : j ≠ i), P.edgeSet ℝ j
  have hDc : IsClosed D :=
    isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => isClosed_edgeSet j
  have hyD : y ∉ D := by
    simp only [D, mem_iUnion, not_exists]
    intro j hj hyj
    rcases hs.eq_vertex_of_mem_edgeSet hj hyj hy with ⟨-, h⟩ | ⟨-, h⟩
    · exact hyv i h
    · exact hyv j h
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.isOpen_iff.mp hDc.isOpen_compl y hyD
  set ρ₂ := min s (1 - s) * ‖B‖
  have hρ₂ : 0 < ρ₂ := by have : 0 < min s (1 - s) := lt_min hs0' (by linarith); positivity
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun z hz => ?_⟩
  have hzD : z ∉ D := hball₁ (ball_subset_ball (min_le_left _ _) hz)
  have hz₂ : ‖z - y‖ < ρ₂ := by
    rw [mem_ball, dist_eq_norm] at hz; exact lt_of_lt_of_le hz (min_le_right _ _)
  have hC : z ∈ P.boundary ℝ ↔ z ∈ P.edgeSet ℝ i := by
    constructor
    · intro hzC
      obtain ⟨j, hj⟩ := mem_iUnion.mp hzC
      by_cases hji : j = i
      · exact hji ▸ hj
      · exact absurd (mem_iUnion₂.mpr ⟨j, hji, hj⟩) hzD
    · intro h; exact mem_iUnion.mpr ⟨i, h⟩
  rw [hC, mem_edgeSet_iff]
  constructor
  · rintro ⟨s', -, rfl⟩
    rw [hys, show P i + s' • (P (finRotate m i) - P i) - (P i + s • (P (finRotate m i) - P i)) =
      (s' - s) • B by simp only [B, vB, nextIdx]; module, cross_smul_right, cross_self, mul_zero]
  · intro h0
    have hpar := eq_smul_of_cross_eq_zero hB0 h0
    set μ := (B.re * (z - y).re + B.im * (z - y).im) / (B.re * B.re + B.im * B.im)
    have hμ : |μ| < min s (1 - s) := by
      have : ‖z - y‖ = |μ| * ‖B‖ := by rw [hpar, norm_smul, Real.norm_eq_abs]
      rw [this] at hz₂
      exact lt_of_mul_lt_mul_right hz₂ hB.le
    refine ⟨s + μ, ⟨?_, ?_⟩, ?_⟩
    · have := lt_of_lt_of_le hμ (min_le_left _ _)
      linarith [neg_abs_le μ]
    · have := lt_of_lt_of_le hμ (min_le_right _ _)
      linarith [le_abs_self μ]
    · have : z = y + μ • B := by rw [← hpar]; abel
      rw [this, hys, add_smul]
      simp only [B, vB, nextIdx]
      abel

/-! ### Crossings of a ray -/

section Ray

variable (P) (x d : ℂ)

/-- The ray `x + t d` meets edge `i` at some `t > 0`. -/
def Crosses (i : Fin m) : Prop := ∃ t : ℝ, 0 < t ∧ x + t • d ∈ P.edgeSet ℝ i

open Classical in
/-- The crossing parameter of edge `i` (junk `0` if the ray does not meet edge `i`). -/
def crossT (i : Fin m) : ℝ :=
  if h : Crosses P x d i then Classical.choose h else 0

variable {P x d}

/-- Hypotheses of the ray-parity lemma. -/
structure RayHyp (P : Polygon ℂ m) (x d : ℂ) : Prop where
  simple : P.IsSimple ℝ
  off : x ∉ P.boundary ℝ
  ne_zero : d ≠ 0
  no_vertex : ∀ i, ∀ t : ℝ, 0 < t → x + t • d ≠ P i

theorem crossT_spec {i : Fin m} (h : Crosses P x d i) :
    0 < crossT P x d i ∧ x + crossT P x d i • d ∈ P.edgeSet ℝ i := by
  simp only [crossT, dite_eq_left h]
  exact Classical.choose_spec h

/-- A crossed edge is not parallel to the ray. -/
theorem RayHyp.cross_ne_zero (hr : RayHyp P x d) {i : Fin m} {t : ℝ} (ht : 0 < t)
    (hx : x + t • d ∈ P.edgeSet ℝ i) : cross (vB P i) d ≠ 0 := by
  intro h0
  set B := vB P i
  have hB0 : B ≠ 0 := sub_ne_zero.mpr (hr.simple.hasNondegenerateEdges i).symm
  obtain ⟨s, hs, hxs⟩ := mem_edgeSet_iff.mp hx
  -- `B` is a multiple `λ d` of `d`
  have h0' : cross d B = 0 := by rw [cross_anti, h0, neg_zero]
  have hpar := eq_smul_of_cross_eq_zero hr.ne_zero h0'
  set l := (d.re * B.re + d.im * B.im) / (d.re * d.re + d.im * d.im)
  have hPi : P i = x + (t - s * l) • d := by
    have : P i = x + t • d - s • B := by
      rw [hxs, show B = P (finRotate m i) - P i from rfl]; abel
    rw [this, hpar, smul_smul, sub_smul]; abel
  have hPj : P (finRotate m i) = x + (t + (1 - s) * l) • d := by
    have : P (finRotate m i) = P i + B := by simp only [B, vB, nextIdx]; abel
    rw [this, hPi, hpar, add_assoc, ← add_smul]
    congr 2; ring
  have h1 : t - s * l ≤ 0 := by
    by_contra hc; exact hr.no_vertex i _ (lt_of_not_ge hc) hPi.symm
  have h2 : t + (1 - s) * l ≤ 0 := by
    by_contra hc; exact hr.no_vertex _ _ (lt_of_not_ge hc) hPj.symm
  have : t = (1 - s) * (t - s * l) + s * (t + (1 - s) * l) := by ring
  nlinarith [hs.1, hs.2]

/-- A crossed edge is met at exactly one parameter. -/
theorem RayHyp.eq_of_crosses (hr : RayHyp P x d) {i : Fin m} {t t' : ℝ} (ht : 0 < t)
    (hx : x + t • d ∈ P.edgeSet ℝ i) (hx' : x + t' • d ∈ P.edgeSet ℝ i) : t = t' := by
  have hc := hr.cross_ne_zero ht hx
  obtain ⟨s, -, hs⟩ := mem_edgeSet_iff.mp hx
  obtain ⟨s', -, hs'⟩ := mem_edgeSet_iff.mp hx'
  have := congrArg (fun z => cross (vB P i) z) (show (x + t • d) - (x + t' • d) =
    (s - s') • vB P i by rw [hs, hs']; simp only [vB, nextIdx]; module)
  simp only [show x + t • d - (x + t' • d) = (t - t') • d by module, cross_smul_right,
    cross_self, mul_zero] at this
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h hc

theorem RayHyp.crossT_eq (hr : RayHyp P x d) {i : Fin m} {t : ℝ} (ht : 0 < t)
    (hx : x + t • d ∈ P.edgeSet ℝ i) : crossT P x d i = t :=
  hr.eq_of_crosses (crossT_spec ⟨t, ht, hx⟩).1 (crossT_spec ⟨t, ht, hx⟩).2 hx

/-- Distinct edges are crossed at distinct parameters. -/
theorem RayHyp.crossT_injOn (hr : RayHyp P x d) {i j : Fin m} (hi : Crosses P x d i)
    (hj : Crosses P x d j) (hij : crossT P x d i = crossT P x d j) : i = j := by
  by_contra hne
  have h1 := crossT_spec hi
  have h2 := crossT_spec hj
  rw [hij] at h1
  rcases hr.simple.eq_vertex_of_mem_edgeSet hne h1.2 h2.2 with ⟨-, h⟩ | ⟨-, h⟩
  · exact hr.no_vertex _ _ h2.1 h
  · exact hr.no_vertex _ _ h2.1 h

open Classical in
/-- The edges crossed beyond the parameter `s`. -/
def crossedAfter (P : Polygon ℂ m) (x d : ℂ) (s : ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun i => Crosses P x d i ∧ s < crossT P x d i

theorem mem_boundary_ray (hr : RayHyp P x d) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (h : x + t • d ∈ P.boundary ℝ) : ∃ i ∈ crossedAfter P x d s, crossT P x d i = t := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  have ht : 0 < t := lt_of_le_of_lt hs hst
  refine ⟨i, ?_, hr.crossT_eq ht hi⟩
  simp only [crossedAfter, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨⟨t, ht, hi⟩, by rw [hr.crossT_eq ht hi]; exact hst⟩

/-- **The parity step.** -/
theorem RayHyp.mem_iff_odd (hr : RayHyp P x d) :
    ∀ N : ℕ, ∀ s : ℝ, 0 ≤ s → x + s • d ∉ P.boundary ℝ → (crossedAfter P x d s).card = N →
      (x + s • d ∈ filledHull (P.boundary ℝ) ↔ Odd N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro s hs hsC hN
  set C := P.boundary ℝ
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · -- no crossing beyond `s`: the ray escapes
    simp only [Nat.not_odd_zero, iff_false]
    apply notMem_filledHull_of_ray (z := x + s • d) hr.ne_zero
    intro t ht hC
    rw [show x + s • d + t • d = x + (s + t) • d by module] at hC
    rcases ht.lt_or_eq with ht' | ht'
    · obtain ⟨i, hi, -⟩ := mem_boundary_ray hr hs (by linarith) hC
      rw [Finset.card_eq_zero] at hN
      simp [hN] at hi
    · rw [← ht', add_zero] at hC; exact hsC hC
  -- the first crossing beyond `s`
  have hne : (crossedAfter P x d s).Nonempty := Finset.card_pos.mp (hN ▸ hNpos)
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image _ (crossT P x d) hne
  simp only [crossedAfter, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
  set t₀ := crossT P x d i₀
  have ht₀ := crossT_spec hi₀.1
  set y := x + t₀ • d
  have hyv : ∀ j, y ≠ P j := fun j => hr.no_vertex j t₀ ht₀.1
  obtain ⟨ρ, hρ, hline⟩ := exists_ball_eq_line hr.simple ht₀.2 hyv
  set B := vB P i₀
  have hcB : cross B d ≠ 0 := hr.cross_ne_zero ht₀.1 ht₀.2
  -- the gap to the next crossing
  set others := (crossedAfter P x d s).erase i₀
  have hgap : ∃ g > 0, ∀ j ∈ others, t₀ + g < crossT P x d j := by
    by_cases ho : others.Nonempty
    · obtain ⟨j₁, hj₁, hmin₁⟩ := Finset.exists_min_image _ (crossT P x d) ho
      have hj₁' := Finset.mem_of_mem_erase hj₁
      simp only [crossedAfter, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁'
      have hlt : t₀ < crossT P x d j₁ := by
        refine lt_of_le_of_ne (hmin j₁ (Finset.mem_of_mem_erase hj₁)) fun e => ?_
        exact Finset.ne_of_mem_erase hj₁ (hr.crossT_injOn hj₁'.1 hi₀.1 e.symm)
      refine ⟨(crossT P x d j₁ - t₀) / 2, by linarith, fun j hj => ?_⟩
      have := hmin₁ j hj
      linarith
    · exact ⟨1, one_pos, fun j hj => absurd ⟨j, hj⟩ ho⟩
  obtain ⟨g, hg, hgap⟩ := hgap
  -- a small step `η`
  have hdn := norm_pos_iff.mpr hr.ne_zero
  set η := min (min g ((t₀ - s) / 2)) (ρ / (2 * ‖d‖))
  have hη : 0 < η := by
    have : 0 < t₀ - s := by linarith [hi₀.2]
    positivity
  have hηg : η ≤ g := (min_le_left _ _).trans (min_le_left _ _)
  have hηs : η ≤ (t₀ - s) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hηρ : η * ‖d‖ < ρ := by
    have : η ≤ ρ / (2 * ‖d‖) := min_le_right _ _
    calc η * ‖d‖ ≤ ρ / (2 * ‖d‖) * ‖d‖ := mul_le_mul_of_nonneg_right this hdn.le
      _ = ρ / 2 := by field_simp
      _ < ρ := by linarith
  set a := x + (t₀ - η) • d
  set b := x + (t₀ + η) • d
  have ha : a = y + (-η) • d := by simp only [a, y]; module
  have hb : b = y + η • d := by simp only [b, y]; module
  have haB : a ∈ ball y ρ := by
    rw [mem_ball, dist_eq_norm, ha, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos hη]; exact hηρ
  have hbB : b ∈ ball y ρ := by
    rw [mem_ball, dist_eq_norm, hb, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hη]; exact hηρ
  -- local separation: `a` and `b` have opposite membership
  have : NeZero m := ⟨fun h => by subst h; exact i₀.elim0⟩
  have hJ := hr.simple.isJordanCurve_boundary
  have hline' : ∀ z ∈ ball y ρ, z ∈ C ↔ (starRingEnd ℂ B * (z - y)).im = 0 := by
    intro z hz; rw [← cross_eq_im]; exact hline z hz
  have hcab : cross B (a - y) = -(η * cross B d) := by
    rw [ha, add_sub_cancel_left, cross_smul_right]; ring
  have hcbb : cross B (b - y) = η * cross B d := by
    rw [hb, add_sub_cancel_left, cross_smul_right]
  have hsep : a ∈ filledHull C ↔ b ∉ filledHull C := by
    rcases lt_or_gt_of_ne hcB with hneg | hpos
    · have h1 : 0 < (starRingEnd ℂ B * (a - y)).im := by
        rw [← cross_eq_im, hcab, neg_pos]; exact mul_neg_of_pos_of_neg hη hneg
      have h2 : (starRingEnd ℂ B * (b - y)).im < 0 := by
        rw [← cross_eq_im, hcbb]; exact mul_neg_of_pos_of_neg hη hneg
      exact hJ.mem_filledHull_iff_notMem_filledHull_of_locally_eq_line hline' haB hbB h1 h2
    · have h1 : 0 < (starRingEnd ℂ B * (b - y)).im := by
        rw [← cross_eq_im, hcbb]; positivity
      have h2 : (starRingEnd ℂ B * (a - y)).im < 0 := by
        rw [← cross_eq_im, hcab, neg_lt_zero]; positivity
      have := hJ.mem_filledHull_iff_notMem_filledHull_of_locally_eq_line hline' hbB haB h1 h2
      tauto
  -- from `x + s d` to `a`: no crossing in between
  have hseg : ∀ t ∈ Icc s (t₀ - η), x + t • d ∉ C := by
    intro t ht hC
    rcases ht.1.lt_or_eq with hst | rfl
    · obtain ⟨j, hj, hjt⟩ := mem_boundary_ray hr hs hst hC
      have := hmin j hj
      linarith [ht.2]
    · exact hsC hC
  have hsa : x + s • d ∈ filledHull C ↔ a ∈ filledHull C := by
    have hT : IsPreconnected ((fun t : ℝ => x + t • d) '' Icc s (t₀ - η)) :=
      isPreconnected_Icc.image _ (by fun_prop)
    refine mem_filledHull_iff_of_isPreconnected hT ?_ ⟨s, ⟨le_rfl, by linarith⟩, rfl⟩
      ⟨t₀ - η, ⟨by linarith, le_rfl⟩, rfl⟩
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩
    exact hseg t ht
  -- beyond `b`: one crossing fewer
  have hbs : 0 ≤ t₀ + η := by linarith [ht₀.1]
  have hbC : b ∉ C := by
    intro hC
    obtain ⟨j, hj, hjt⟩ := mem_boundary_ray hr hs (by linarith : s < t₀ + η) hC
    by_cases hji : j = i₀
    · rw [hji] at hjt; linarith
    · have := hgap j (Finset.mem_erase.mpr ⟨hji, hj⟩); linarith
  have hcard : (crossedAfter P x d (t₀ + η)) = others := by
    ext j
    simp only [crossedAfter, others, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    constructor
    · rintro ⟨hj, hjt⟩
      refine ⟨fun e => ?_, hj, by linarith⟩
      rw [e] at hjt; linarith
    · rintro ⟨hji, hj, hjs⟩
      have := hgap j (Finset.mem_erase.mpr ⟨hji, by
        simp only [crossedAfter, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hj, hjs⟩⟩)
      exact ⟨hj, by linarith⟩
  have hcard' : (crossedAfter P x d (t₀ + η)).card = N - 1 := by
    rw [hcard, Finset.card_erase_of_mem (by
      simp only [crossedAfter, Finset.mem_filter, Finset.mem_univ, true_and]; exact hi₀), hN]
  have hih := ih (N - 1) (by omega) (t₀ + η) hbs hbC hcard'
  rw [hsa, hsep, hih]
  rcases Nat.even_or_odd (N - 1) with he | ho
  · have : Odd N := by
      obtain ⟨k, hk⟩ := he; exact ⟨k, by omega⟩
    simp only [this, iff_true, Nat.not_odd_iff_even]; exact he
  · have : ¬ Odd N := by
      rw [Nat.not_odd_iff_even]; obtain ⟨k, hk⟩ := ho; exact ⟨k + 1, by omega⟩
    simp only [this, iff_false, not_not]; exact ho

end Ray

open Classical in
/-- **Ray parity in `ℂ`** (paper: lem:parity). -/
theorem odd_card_crossed_iff_C (hs : P.IsSimple ℝ) {x d : ℂ} (hx : x ∉ P.boundary ℝ)
    (hd : d ≠ 0) (hvert : ∀ i, ∀ t : ℝ, 0 < t → x + t • d ≠ P i) :
    Odd (Finset.univ.filter (fun i => ∃ t : ℝ, 0 < t ∧ x + t • d ∈ P.edgeSet ℝ i)).card ↔
      x ∈ filledHull (P.boundary ℝ) := by
  have hr : RayHyp P x d := ⟨hs, hx, hd, hvert⟩
  have h := hr.mem_iff_odd _ 0 le_rfl (by simpa using hx) rfl
  rw [zero_smul, add_zero] at h
  rw [h]
  have : crossedAfter P x d 0 =
      Finset.univ.filter (fun i => ∃ t : ℝ, 0 < t ∧ x + t • d ∈ P.edgeSet ℝ i) := by
    ext i
    simp only [crossedAfter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, -⟩; exact h
    · intro h; exact ⟨h, (crossT_spec h).1⟩
  rw [this]

end Planar

open Classical in
/-- `ℝ³` form of lem:parity. -/
theorem odd_card_crossed_iff' {m : ℕ} {p : Polygon Pt m} {H : AffineSubspace ℝ Pt}
    (hH : Module.finrank ℝ H.direction = 2) (hmem : ∀ i, p i ∈ H) (hs : p.IsSimple ℝ)
    {x d : Pt} (hx : x ∈ H) (hxC : x ∉ p.boundary ℝ) (hd : d ∈ H.direction) (hd0 : d ≠ 0)
    (hvert : ∀ i, ∀ t : ℝ, 0 < t → x + t • d ≠ p i) :
    Odd (Finset.univ.filter (fun i => ∃ t : ℝ, 0 < t ∧ x + t • d ∈ p.edgeSet ℝ i)).card ↔
      x ∈ p.regionIn H := by
  obtain ⟨φ, P, hφ, hrange, heq⟩ := exists_polygon_chart hH hmem
  have hsP := (PolygonChart.isSimple_iff hφ heq).mp hs
  -- coordinates of `x` and `d`
  obtain ⟨x', rfl⟩ : x ∈ Set.range φ := by rw [hrange]; exact hx
  obtain ⟨z, hz⟩ : φ x' + d ∈ Set.range φ := by
    rw [hrange]
    have := AffineSubspace.vadd_mem_of_mem_direction hd hx
    rwa [vadd_eq_add, add_comm] at this
  set d' := z - x'
  have hdd : d = φ.linear d' := by
    rw [← PolygonChart.sub_eq_linear, hz]; abel
  have hlin : ∀ t : ℝ, φ x' + t • d = φ (x' + t • d') := by
    intro t
    have := φ.map_vadd x' (t • d')
    rw [vadd_eq_add, vadd_eq_add, map_smul] at this
    rw [add_comm x', this, hdd, add_comm]
  have hd'0 : d' ≠ 0 := by rintro h; apply hd0; rw [hdd, h, map_zero]
  have hpi : ∀ i, p i = φ (P i) := fun i => by rw [heq, Polygon.map_apply]
  have hE : ∀ i, p.edgeSet ℝ i = φ '' P.edgeSet ℝ i := fun i => by
    rw [heq, Polygon.edgeSet_map]
  have hfilter : (Finset.univ.filter (fun i => ∃ t : ℝ, 0 < t ∧ φ x' + t • d ∈ p.edgeSet ℝ i)) =
      Finset.univ.filter (fun i => ∃ t : ℝ, 0 < t ∧ x' + t • d' ∈ P.edgeSet ℝ i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlin, hE, hφ.mem_set_image]
  rw [hfilter, PolygonChart.regionIn_eq hφ hrange heq, hφ.mem_set_image]
  refine Planar.odd_card_crossed_iff_C hsP ?_ hd'0 ?_
  · intro h; apply hxC; rw [PolygonChart.boundary_eq heq]; exact mem_image_of_mem φ h
  · intro i t ht h; apply hvert i t ht; rw [hlin, hpi, h]

end K12

end

end
