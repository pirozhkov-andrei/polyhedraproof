module

public import K12.Polygon.Region
public import TauCeti.Geometry.Polygon.Simple
public import TauCeti.Analysis.Complex.PlaneSeparation.LocalSeparation
/-!
# Corners of a Jordan curve in `ℂ` that is locally a wedge

Let `C ⊆ ℂ` be a Jordan curve which, in a ball around `v`, is the union of the two rays from `v`
in the independent directions `A` and `B` (`CornerBall`). With the coordinates `z - v = α A + β B`
the ball minus `C` is the union of two connected pieces, `Q⁺ = {α > 0, β > 0}` and
`Q⁻ = {α < 0} ∪ {β < 0}`. Membership in `filledHull C` is constant on each piece, and the two
pieces have opposite membership (Tau Ceti's local separation,
`TauCeti.IsJordanCurve.mem_filledHull_iff_notMem_filledHull_of_locally_eq_line`).

This gives the facts used for polygons (paper: proofs of lem:onereflex, lem:sf):
* the germs of the rays opposite to `A` and to `B` both lie in `Q⁻`, so they agree on being
  inside (`CornerBall.germ_iff`);
* the points just to the left of the two edges near `v` lie in `Q⁻` iff `cross A B > 0`
  (`CornerBall.left_out`, `CornerBall.left_in`).
-/

@[expose] public section

noncomputable section

namespace K12.Planar

open Set Metric Filter Topology TauCeti Complex

/-! ### The planar cross product -/

/-- The planar cross product `u × v = u.re v.im - u.im v.re`. -/
def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

theorem cross_eq_im (u v : ℂ) : cross u v = (starRingEnd ℂ u * v).im := by
  simp [cross, Complex.mul_im]; ring

@[simp] theorem cross_self (u : ℂ) : cross u u = 0 := by unfold cross; ring

@[simp] theorem cross_zero_left (u : ℂ) : cross 0 u = 0 := by unfold cross; simp

@[simp] theorem cross_zero_right (u : ℂ) : cross u 0 = 0 := by unfold cross; simp

theorem cross_anti (u v : ℂ) : cross v u = - cross u v := by simp [cross]; ring

@[simp] theorem cross_add_left (u v w : ℂ) : cross (u + v) w = cross u w + cross v w := by
  simp [cross]; ring

@[simp] theorem cross_add_right (u v w : ℂ) : cross u (v + w) = cross u v + cross u w := by
  simp [cross]; ring

@[simp] theorem cross_sub_left (u v w : ℂ) : cross (u - v) w = cross u w - cross v w := by
  simp [cross]; ring

@[simp] theorem cross_sub_right (u v w : ℂ) : cross u (v - w) = cross u v - cross u w := by
  simp [cross]; ring

@[simp] theorem cross_neg_left (u v : ℂ) : cross (-u) v = - cross u v := by
  simp [cross]; ring

@[simp] theorem cross_neg_right (u v : ℂ) : cross u (-v) = - cross u v := by
  simp [cross]; ring

@[simp] theorem cross_smul_left (c : ℝ) (u v : ℂ) : cross (c • u) v = c * cross u v := by
  simp [cross]; ring

@[simp] theorem cross_smul_right (c : ℝ) (u v : ℂ) : cross u (c • v) = c * cross u v := by
  simp [cross]; ring

theorem cross_I_mul_self (u : ℂ) : cross u (I * u) = ‖u‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [cross]

theorem cross_I_mul_self_left (u : ℂ) : cross (I * u) u = -‖u‖ ^ 2 := by
  rw [cross_anti, cross_I_mul_self]

theorem abs_cross_le (u v : ℂ) : |cross u v| ≤ ‖u‖ * ‖v‖ := by
  rw [cross_eq_im]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj]

theorem abs_cross_I_mul_le (u v : ℂ) : |cross u (I * v)| ≤ ‖u‖ * ‖v‖ := by
  refine (abs_cross_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]

theorem abs_cross_I_mul_le' (u v : ℂ) : |cross (I * u) v| ≤ ‖u‖ * ‖v‖ := by
  refine (abs_cross_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]

theorem ne_zero_left_of_cross_ne_zero {u v : ℂ} (h : cross u v ≠ 0) : u ≠ 0 := by
  rintro rfl; simp [cross] at h

theorem ne_zero_right_of_cross_ne_zero {u v : ℂ} (h : cross u v ≠ 0) : v ≠ 0 := by
  rintro rfl; simp [cross] at h

/-! ### Coordinates in the frame `(v; A, B)` -/

/-- The `A`-coordinate of `z` in the frame `(v; A, B)`. -/
def fα (v A B z : ℂ) : ℝ := cross (z - v) B / cross A B

/-- The `B`-coordinate of `z` in the frame `(v; A, B)`. -/
def fβ (v A B z : ℂ) : ℝ := cross A (z - v) / cross A B

section Frame

variable {v A B : ℂ}

theorem eq_frame (hD : cross A B ≠ 0) (z : ℂ) :
    z = v + fα v A B z • A + fβ v A B z • B := by
  apply Complex.ext <;>
  · simp only [fα, fβ, cross, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
    have hD' : B.im * A.re - B.re * A.im ≠ 0 := by
      simp only [cross] at hD; intro h; apply hD; linarith
    field_simp
    ring

theorem fα_comb (a b : ℝ) (hab : a + b = 1) (x y : ℂ) :
    fα v A B (a • x + b • y) = a * fα v A B x + b * fα v A B y := by
  have hv : v = a • v + b • v := by rw [← add_smul, hab, one_smul]
  simp only [fα]
  conv_lhs => rw [hv]
  rw [show a • x + b • y - (a • v + b • v) = a • (x - v) + b • (y - v) by
    simp only [smul_sub]; abel]
  simp only [cross_add_left, cross_smul_left]
  ring

theorem fβ_comb (a b : ℝ) (hab : a + b = 1) (x y : ℂ) :
    fβ v A B (a • x + b • y) = a * fβ v A B x + b * fβ v A B y := by
  have hv : v = a • v + b • v := by rw [← add_smul, hab, one_smul]
  simp only [fβ]
  conv_lhs => rw [hv]
  rw [show a • x + b • y - (a • v + b • v) = a • (x - v) + b • (y - v) by
    simp only [smul_sub]; abel]
  simp only [cross_add_right, cross_smul_right]
  ring

theorem fα_add (hD : cross A B ≠ 0) (s t : ℝ) (w : ℂ) :
    fα v A B (v + s • A + t • B + w) = s + cross w B / cross A B := by
  simp only [fα, show v + s • A + t • B + w - v = s • A + t • B + w by ring, cross_add_left,
    cross_smul_left, cross_self]
  field_simp
  ring

theorem fβ_add (hD : cross A B ≠ 0) (s t : ℝ) (w : ℂ) :
    fβ v A B (v + s • A + t • B + w) = t + cross A w / cross A B := by
  simp only [fβ, show v + s • A + t • B + w - v = s • A + t • B + w by ring, cross_add_right,
    cross_smul_right, cross_self]
  field_simp
  ring

theorem fα_vadd (hD : cross A B ≠ 0) (s t : ℝ) :
    fα v A B (v + s • A + t • B) = s := by
  simpa using fα_add hD s t (v := v) 0

theorem fβ_vadd (hD : cross A B ≠ 0) (s t : ℝ) :
    fβ v A B (v + s • A + t • B) = t := by
  simpa using fβ_add hD s t (v := v) 0

theorem abs_fα_le (z : ℂ) : |fα v A B z| ≤ ‖z - v‖ * ‖B‖ / |cross A B| := by
  rw [fα, abs_div]
  exact div_le_div_of_nonneg_right (abs_cross_le _ _) (abs_nonneg _)

theorem abs_fβ_le (z : ℂ) : |fβ v A B z| ≤ ‖A‖ * ‖z - v‖ / |cross A B| := by
  rw [fβ, abs_div]
  exact div_le_div_of_nonneg_right (abs_cross_le _ _) (abs_nonneg _)

theorem convex_fα_lt (c : ℝ) : Convex ℝ {z | fα v A B z < c} := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, fα_comb a b hab] at hx hy ⊢
  have e : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_lt_mul_of_pos_left hx ha, mul_lt_mul_of_pos_left hy hb]

theorem convex_fβ_lt (c : ℝ) : Convex ℝ {z | fβ v A B z < c} := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, fβ_comb a b hab] at hx hy ⊢
  have e : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_lt_mul_of_pos_left hx ha, mul_lt_mul_of_pos_left hy hb]

theorem convex_lt_fα (c : ℝ) : Convex ℝ {z | c < fα v A B z} := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, fα_comb a b hab] at hx hy ⊢
  have e : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_lt_mul_of_pos_left hx ha, mul_lt_mul_of_pos_left hy hb]

theorem convex_lt_fβ (c : ℝ) : Convex ℝ {z | c < fβ v A B z} := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, fβ_comb a b hab] at hx hy ⊢
  have e : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_lt_mul_of_pos_left hx ha, mul_lt_mul_of_pos_left hy hb]

end Frame

/-! ### Membership is constant on connected sets off the curve -/

theorem mem_filledHull_iff_of_isPreconnected {C S : Set ℂ} (hS : IsPreconnected S)
    (hSC : Disjoint S C) {z z' : ℂ} (hz : z ∈ S) (hz' : z' ∈ S) :
    z ∈ filledHull C ↔ z' ∈ filledHull C :=
  ⟨fun h => hS.subset_filledHull hSC ⟨z, hz, h⟩ hz',
    fun h => hS.subset_filledHull hSC ⟨z', hz', h⟩ hz⟩

/-! ### Corner balls -/

/-- In the ball `ball v r`, the set `C` is the union of the rays from `v` in the directions `A`
and `B`, written in the coordinates of the frame `(v; A, B)`. -/
def CornerBall (C : Set ℂ) (v A B : ℂ) (r : ℝ) : Prop :=
  0 < r ∧ ∀ z ∈ ball v r, z ∈ C ↔
    ((fβ v A B z = 0 ∧ 0 ≤ fα v A B z) ∨ (fα v A B z = 0 ∧ 0 ≤ fβ v A B z))

namespace CornerBall

variable {C : Set ℂ} {v A B : ℂ} {r : ℝ}

/-- The piece `Q⁺ = {α > 0, β > 0}` of the ball. -/
def Qp (v A B : ℂ) (r : ℝ) : Set ℂ := ball v r ∩ {z | 0 < fα v A B z} ∩ {z | 0 < fβ v A B z}

/-- The piece `Q⁻ = {α < 0} ∪ {β < 0}` of the ball. -/
def Qm (v A B : ℂ) (r : ℝ) : Set ℂ :=
  (ball v r ∩ {z | fα v A B z < 0}) ∪ (ball v r ∩ {z | fβ v A B z < 0})

theorem disjoint_Qp (h : CornerBall C v A B r) : Disjoint (Qp v A B r) C := by
  rw [Set.disjoint_left]
  rintro z ⟨⟨hz, ha⟩, hb⟩ hzC
  rcases (h.2 z hz).mp hzC with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact (ne_of_gt hb) h1
  · exact (ne_of_gt ha) h1

theorem disjoint_Qm (h : CornerBall C v A B r) : Disjoint (Qm v A B r) C := by
  rw [Set.disjoint_left]
  rintro z (⟨hz, ha⟩ | ⟨hz, hb⟩) hzC
  · rcases (h.2 z hz).mp hzC with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact absurd ha (not_lt.mpr h1)
    · exact (ne_of_lt ha) h1
  · rcases (h.2 z hz).mp hzC with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact (ne_of_lt hb) h1
    · exact absurd hb (not_lt.mpr h1)

theorem isPreconnected_Qp : IsPreconnected (Qp v A B r) :=
  (((convex_ball v r).inter (convex_lt_fα 0)).inter (convex_lt_fβ 0)).isPreconnected

/-- The point `v - c (A + B)`, `c = r / (2 (‖A‖ + ‖B‖))`, of `Q⁻`. -/
def zm (v A B : ℂ) (r : ℝ) : ℂ := v + (-(r / (2 * (‖A‖ + ‖B‖)))) • A +
  (-(r / (2 * (‖A‖ + ‖B‖)))) • B

theorem zm_mem (h : CornerBall C v A B r) (hD : cross A B ≠ 0) :
    zm v A B r ∈ ball v r ∩ {z | fα v A B z < 0} ∩ {z | fβ v A B z < 0} := by
  have hA := norm_pos_iff.mpr (ne_zero_left_of_cross_ne_zero hD)
  have hB := norm_pos_iff.mpr (ne_zero_right_of_cross_ne_zero hD)
  have hc : 0 < r / (2 * (‖A‖ + ‖B‖)) := by have := h.1; positivity
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [mem_ball, dist_eq_norm, zm, show v + (-(r / (2 * (‖A‖ + ‖B‖)))) • A +
      (-(r / (2 * (‖A‖ + ‖B‖)))) • B - v = (-(r / (2 * (‖A‖ + ‖B‖)))) • (A + B) by
        rw [smul_add]; ring]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hc]
    calc r / (2 * (‖A‖ + ‖B‖)) * ‖A + B‖ ≤ r / (2 * (‖A‖ + ‖B‖)) * (‖A‖ + ‖B‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hc.le
      _ = r / 2 := by field_simp
      _ < r := by linarith [h.1]
  · simp only [mem_ofPred_eq, zm, fα_vadd hD]; linarith
  · simp only [mem_ofPred_eq, zm, fβ_vadd hD]; linarith

theorem isPreconnected_Qm (h : CornerBall C v A B r) (hD : cross A B ≠ 0) :
    IsPreconnected (Qm v A B r) := by
  have hz := zm_mem h hD
  exact IsPreconnected.union (zm v A B r) ⟨hz.1.1, hz.1.2⟩ ⟨hz.1.1, hz.2⟩
    ((convex_ball v r).inter (convex_fα_lt 0)).isPreconnected
    ((convex_ball v r).inter (convex_fβ_lt 0)).isPreconnected

theorem zm_mem_Qm (h : CornerBall C v A B r) (hD : cross A B ≠ 0) :
    zm v A B r ∈ Qm v A B r := Or.inl ⟨(zm_mem h hD).1.1, (zm_mem h hD).1.2⟩

theorem Qm_iff (h : CornerBall C v A B r) (hD : cross A B ≠ 0) {z : ℂ}
    (hz : z ∈ Qm v A B r) : z ∈ filledHull C ↔ zm v A B r ∈ filledHull C :=
  mem_filledHull_iff_of_isPreconnected (isPreconnected_Qm h hD) (disjoint_Qm h) hz
    (zm_mem_Qm h hD)

/-- **Local separation at a corner**: `Q⁺` and `Q⁻` have opposite membership. -/
theorem Qp_iff (h : CornerBall C v A B r) (hD : cross A B ≠ 0) (hC : IsJordanCurve C) {z : ℂ}
    (hz : z ∈ Qp v A B r) : z ∈ filledHull C ↔ zm v A B r ∉ filledHull C := by
  have hA := norm_pos_iff.mpr (ne_zero_left_of_cross_ne_zero hD)
  have hB := norm_pos_iff.mpr (ne_zero_right_of_cross_ne_zero hD)
  have hDa := abs_pos.mpr hD
  have hr := h.1
  -- a point `p₀` of the ray along `B`, and a ball around it where `C` is that ray's line
  set ε₀ := r / (4 * ‖B‖) with hε₀
  have hε₀p : 0 < ε₀ := by positivity
  set p₀ := v + ε₀ • B with hp₀
  set r' := min (r / 4) (ε₀ * |cross A B| / ‖A‖) with hr'
  have hr'p : 0 < r' := by positivity
  have hnp : ‖ε₀ • B‖ = r / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε₀p, hε₀]; field_simp
  have hball : ∀ w ∈ ball p₀ r', w ∈ ball v r := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw ⊢
    have : w - v = (w - p₀) + ε₀ • B := by rw [hp₀]; ring
    rw [this]
    calc ‖w - p₀ + ε₀ • B‖ ≤ ‖w - p₀‖ + ‖ε₀ • B‖ := norm_add_le _ _
      _ < r / 4 + r / 4 := by rw [hnp]; linarith [min_le_left (r / 4) (ε₀ * |cross A B| / ‖A‖)]
      _ < r := by linarith
  have hβpos : ∀ w ∈ ball p₀ r', 0 < fβ v A B w := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have e : w = v + (0 : ℝ) • A + ε₀ • B + (w - p₀) := by rw [hp₀]; simp
    rw [e, fβ_add hD]
    have h1 := abs_fβ_le (v := 0) (A := A) (B := B) (w - p₀)
    simp only [fβ, sub_zero] at h1
    have h2 : ‖A‖ * ‖w - p₀‖ / |cross A B| < ε₀ := by
      rw [div_lt_iff₀ hDa]
      calc ‖A‖ * ‖w - p₀‖ < ‖A‖ * (ε₀ * |cross A B| / ‖A‖) :=
            mul_lt_mul_of_pos_left (lt_of_lt_of_le hw (min_le_right _ _)) hA
        _ = ε₀ * |cross A B| := by field_simp
    linarith [neg_abs_le (cross A (w - p₀) / cross A B)]
  have hline : ∀ w ∈ ball p₀ r', w ∈ C ↔ (starRingEnd ℂ B * (w - p₀)).im = 0 := by
    intro w hw
    rw [← cross_eq_im, h.2 w (hball w hw)]
    have hb := hβpos w hw
    have : cross B (w - p₀) = - (cross A B * fα v A B w) := by
      rw [fα, hp₀, show w - (v + ε₀ • B) = (w - v) - ε₀ • B by ring, cross_sub_right,
        cross_smul_right, cross_self, cross_anti]
      field_simp
      ring
    rw [this, neg_eq_zero, mul_eq_zero, or_iff_right hD]
    constructor
    · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
      · exact absurd h1 hb.ne'
      · exact h1
    · intro h1; exact Or.inr ⟨h1, hb.le⟩
  -- two points on either side of the line
  set δ₀ := r' / (2 * ‖B‖) with hδ₀
  have hδ₀p : 0 < δ₀ := by positivity
  set a := p₀ + δ₀ • (I * B)
  set b := p₀ - δ₀ • (I * B)
  have hnδ : ‖δ₀ • (I * B)‖ = r' / 2 := by
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Real.norm_eq_abs, abs_of_pos hδ₀p, hδ₀]
    field_simp
  have ha : a ∈ ball p₀ r' := by
    rw [mem_ball, dist_eq_norm, show a - p₀ = δ₀ • (I * B) by simp [a], hnδ]; linarith
  have hb : b ∈ ball p₀ r' := by
    rw [mem_ball, dist_eq_norm, show b - p₀ = -(δ₀ • (I * B)) by simp [b], norm_neg, hnδ]
    linarith
  have ha' : 0 < (starRingEnd ℂ B * (a - p₀)).im := by
    rw [← cross_eq_im, show a - p₀ = δ₀ • (I * B) by simp [a], cross_smul_right,
      cross_I_mul_self]
    have : 0 < ‖B‖ ^ 2 := by positivity
    positivity
  have hb' : (starRingEnd ℂ B * (b - p₀)).im < 0 := by
    rw [← cross_eq_im, show b - p₀ = -(δ₀ • (I * B)) by simp [b], cross_neg_right,
      cross_smul_right, cross_I_mul_self]
    have : 0 < ‖B‖ ^ 2 := by positivity
    have : 0 < δ₀ * ‖B‖ ^ 2 := by positivity
    linarith
  have hsep := hC.mem_filledHull_iff_notMem_filledHull_of_locally_eq_line hline ha hb ha' hb'
  -- the `A`-coordinates of `a` and `b`
  have hαa : fα v A B a = -(δ₀ * ‖B‖ ^ 2 / cross A B) := by
    have e : a = v + (0 : ℝ) • A + ε₀ • B + δ₀ • (I * B) := by simp [a, hp₀]
    rw [e, fα_add hD, cross_smul_left, cross_I_mul_self_left]; ring
  have hαb : fα v A B b = δ₀ * ‖B‖ ^ 2 / cross A B := by
    have e : b = v + (0 : ℝ) • A + ε₀ • B + -(δ₀ • (I * B)) := by
      simp [b, hp₀, sub_eq_add_neg]
    rw [e, fα_add hD, cross_neg_left, cross_smul_left, cross_I_mul_self_left]; ring
  have hq : 0 < δ₀ * ‖B‖ ^ 2 := by positivity
  have hQp := isPreconnected_Qp (v := v) (A := A) (B := B) (r := r)
  rcases lt_or_gt_of_ne hD with hneg | hpos
  · -- `D < 0`: `a ∈ Q⁺`, `b ∈ Q⁻`
    have haQ : a ∈ Qp v A B r := ⟨⟨hball a ha, by
      rw [mem_ofPred_eq, hαa, neg_pos]; exact div_neg_of_pos_of_neg hq hneg⟩, hβpos a ha⟩
    have hbQ : b ∈ Qm v A B r := Or.inl ⟨hball b hb, by
      rw [mem_ofPred_eq, hαb]; exact div_neg_of_pos_of_neg hq hneg⟩
    rw [mem_filledHull_iff_of_isPreconnected hQp (disjoint_Qp h) hz haQ, hsep,
      Qm_iff h hD hbQ]
  · -- `D > 0`: `b ∈ Q⁺`, `a ∈ Q⁻`
    have hbQ : b ∈ Qp v A B r := ⟨⟨hball b hb, by
      rw [mem_ofPred_eq, hαb]; positivity⟩, hβpos b hb⟩
    have haQ : a ∈ Qm v A B r := Or.inl ⟨hball a ha, by
      rw [mem_ofPred_eq, hαa, neg_lt_zero]; positivity⟩
    rw [mem_filledHull_iff_of_isPreconnected hQp (disjoint_Qp h) hz hbQ, ← Qm_iff h hD haQ]
    tauto

/-- **The two germs at a corner agree**: the germs of the rays from `v` opposite to `A` and to
`B` both lie in `Q⁻`; such a germ lies inside the curve iff `Q⁻` does. -/
theorem germ_iff (h : CornerBall C v A B r) (hD : cross A B ≠ 0) {W : ℂ} (hW : W = A ∨ W = B) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), v + t • (-W) ∈ filledHull C \ C) ↔ zm v A B r ∈ filledHull C := by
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
  constructor
  · intro hev
    obtain ⟨t, ht1, ht2⟩ := (hev.and (Ioo_mem_nhdsGT hTp)).exists
    exact (Qm_iff h hD (hmem t ht2)).mp ht1.1
  · intro hz
    filter_upwards [Ioo_mem_nhdsGT hTp] with t ht
    exact ⟨(Qm_iff h hD (hmem t ht)).mpr hz,
      Set.disjoint_left.mp (disjoint_Qm h) (hmem t ht)⟩

/-- The point just to the left of the outgoing ray (direction `B`) near `v`. -/
theorem left_out (h : CornerBall C v A B r) (hD : cross A B ≠ 0) (hC : IsJordanCurve C)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (h1 : δ * (‖A‖ * ‖B‖ + 1) ≤ ε * |cross A B|)
    (h2 : (ε + δ) * (‖A‖ + ‖B‖) < r) :
    v + ε • B + δ • (I * B) ∉ C ∧
      (v + ε • B + δ • (I * B) ∈ filledHull C ↔
        (zm v A B r ∈ filledHull C ↔ 0 < cross A B)) := by
  set z := v + ε • B + δ • (I * B)
  have hz : z = v + (0 : ℝ) • A + ε • B + δ • (I * B) := by simp [z]
  have hball : z ∈ ball v r := by
    rw [mem_ball, dist_eq_norm, show z - v = ε • B + δ • (I * B) by simp only [z]; abel]
    calc ‖ε • B + δ • (I * B)‖ ≤ ‖ε • B‖ + ‖δ • (I * B)‖ := norm_add_le _ _
      _ = ε * ‖B‖ + δ * ‖B‖ := by
          rw [norm_smul, norm_smul, norm_mul, Complex.norm_I, one_mul, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos hε, abs_of_pos hδ]
      _ ≤ (ε + δ) * (‖A‖ + ‖B‖) := by nlinarith [norm_nonneg A, norm_nonneg B]
      _ < r := h2
  have hα : fα v A B z = -(δ * ‖B‖ ^ 2 / cross A B) := by
    rw [hz, fα_add hD, cross_smul_left, cross_I_mul_self_left]; ring
  have hβ : fβ v A B z = ε + δ * cross A (I * B) / cross A B := by
    rw [hz, fβ_add hD, cross_smul_right]
  have hq : 0 < δ * ‖B‖ ^ 2 := by
    have := norm_pos_iff.mpr (ne_zero_right_of_cross_ne_zero hD); positivity
  rcases lt_or_gt_of_ne hD with hneg | hpos
  · have hDa : |cross A B| = -cross A B := abs_of_neg hneg
    have hzQ : z ∈ Qp v A B r := by
      refine ⟨⟨hball, ?_⟩, ?_⟩
      · rw [mem_ofPred_eq, hα, neg_pos]; exact div_neg_of_pos_of_neg hq hneg
      · rw [mem_ofPred_eq, hβ]
        have hb := abs_cross_I_mul_le A B
        have : |δ * cross A (I * B) / cross A B| < ε := by
          rw [abs_div, abs_mul, abs_of_pos hδ, div_lt_iff₀ (abs_pos.mpr hD)]
          nlinarith [abs_nonneg (cross A (I * B))]
        linarith [neg_abs_le (δ * cross A (I * B) / cross A B)]
    refine ⟨Set.disjoint_left.mp (disjoint_Qp h) hzQ, ?_⟩
    rw [Qp_iff h hD hC hzQ]
    simp only [not_lt.mpr hneg.le, iff_false]
  · have hzQ : z ∈ Qm v A B r := Or.inl ⟨hball, by
      rw [mem_ofPred_eq, hα, neg_lt_zero]; positivity⟩
    refine ⟨Set.disjoint_left.mp (disjoint_Qm h) hzQ, ?_⟩
    rw [Qm_iff h hD hzQ]
    simp only [hpos, iff_true]

/-- The point just to the left of the incoming edge (which arrives along `-A`) near `v`. -/
theorem left_in (h : CornerBall C v A B r) (hD : cross A B ≠ 0) (hC : IsJordanCurve C)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (h1 : δ * (‖A‖ * ‖B‖ + 1) ≤ ε * |cross A B|)
    (h2 : (ε + δ) * (‖A‖ + ‖B‖) < r) :
    v + ε • A - δ • (I * A) ∉ C ∧
      (v + ε • A - δ • (I * A) ∈ filledHull C ↔
        (zm v A B r ∈ filledHull C ↔ 0 < cross A B)) := by
  set z := v + ε • A - δ • (I * A)
  have hz : z = v + ε • A + (0 : ℝ) • B + -(δ • (I * A)) := by simp [z, sub_eq_add_neg]
  have hball : z ∈ ball v r := by
    rw [mem_ball, dist_eq_norm, show z - v = ε • A + -(δ • (I * A)) by simp only [z]; abel]
    calc ‖ε • A + -(δ • (I * A))‖ ≤ ‖ε • A‖ + ‖-(δ • (I * A))‖ := norm_add_le _ _
      _ = ε * ‖A‖ + δ * ‖A‖ := by
          rw [norm_neg, norm_smul, norm_smul, norm_mul, Complex.norm_I, one_mul,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε, abs_of_pos hδ]
      _ ≤ (ε + δ) * (‖A‖ + ‖B‖) := by nlinarith [norm_nonneg A, norm_nonneg B]
      _ < r := h2
  have hβ : fβ v A B z = -(δ * ‖A‖ ^ 2 / cross A B) := by
    rw [hz, fβ_add hD, cross_neg_right, cross_smul_right, cross_I_mul_self]; ring
  have hα : fα v A B z = ε - δ * cross (I * A) B / cross A B := by
    rw [hz, fα_add hD, cross_neg_left, cross_smul_left]; ring
  have hq : 0 < δ * ‖A‖ ^ 2 := by
    have := norm_pos_iff.mpr (ne_zero_left_of_cross_ne_zero hD); positivity
  rcases lt_or_gt_of_ne hD with hneg | hpos
  · have hzQ : z ∈ Qp v A B r := by
      refine ⟨⟨hball, ?_⟩, ?_⟩
      · rw [mem_ofPred_eq, hα]
        have hb := abs_cross_I_mul_le' A B
        have : |δ * cross (I * A) B / cross A B| < ε := by
          rw [abs_div, abs_mul, abs_of_pos hδ, div_lt_iff₀ (abs_pos.mpr hD)]
          nlinarith [abs_nonneg (cross (I * A) B)]
        linarith [le_abs_self (δ * cross (I * A) B / cross A B)]
      · rw [mem_ofPred_eq, hβ, neg_pos]; exact div_neg_of_pos_of_neg hq hneg
    refine ⟨Set.disjoint_left.mp (disjoint_Qp h) hzQ, ?_⟩
    rw [Qp_iff h hD hC hzQ]
    simp only [not_lt.mpr hneg.le, iff_false]
  · have hzQ : z ∈ Qm v A B r := Or.inr ⟨hball, by
      rw [mem_ofPred_eq, hβ, neg_lt_zero]; positivity⟩
    refine ⟨Set.disjoint_left.mp (disjoint_Qm h) hzQ, ?_⟩
    rw [Qm_iff h hD hzQ]
    simp only [hpos, iff_true]

end CornerBall

end K12.Planar

end

end
