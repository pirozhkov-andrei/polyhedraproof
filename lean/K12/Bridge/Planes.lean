module

public import K12.Bridge.InducedMap
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
/-!
# Covectors of the supporting planes, and independence at a corner

* Every affine plane of `ℝ³` is `plane q` for a covector `q` with `normal q ≠ 0`
  (`exists_covec_of_plane`); `SurfaceN.cov` picks one for each face.
* Points lying in two distinct planes are collinear (`collinear_of_subset_two_planes`).
* **(R1) independence** (paper: lem:bridge, converse part; the argument of the docstring of
  `K12/Steps/Bridge.lean`): at a corner of three faces the normals are independent. Otherwise a
  vanishing combination of the three covectors puts both sides of `f` at the corner on one line
  (the intersection of two of the planes), against the minimality of the vertex list.
-/

@[expose] public section

noncomputable section

namespace K12

open Polygon Set Matrix Module

/-! ### Covectors of planes -/

theorem Covec.eval_eq (q : Covec) (x : Pt) :
    q.eval x = q 0 * WithLp.ofLp x 0 + q 1 * WithLp.ofLp x 1 + q 2 * WithLp.ofLp x 2 + q 3 := by
  simp [Covec.eval, normal, dotProduct, Fin.sum_univ_three]

/-- A covector with a non-zero normal does not vanish identically. -/
theorem Covec.exists_eval_ne {q : Covec} (h : normal q ≠ 0) : ∃ x, q.eval x ≠ 0 := by
  by_contra! hall
  apply h
  have h1 := hall (WithLp.toLp 2 (normal q))
  have h0 := hall 0
  simp only [Covec.eval] at h1 h0
  rw [WithLp.ofLp_zero, dotProduct_zero, zero_add] at h0
  rw [h0, add_zero] at h1
  exact dotProduct_self_eq_zero.mp h1

/-- **Every affine plane of `ℝ³` is the zero set of a covector with non-zero normal.** -/
theorem exists_covec_of_plane (H : AffineSubspace ℝ Pt) (hH : finrank ℝ H.direction = 2) :
    ∃ q : Covec, plane q = H ∧ normal q ≠ 0 := by
  obtain ⟨p0, hp0⟩ : (H : Set Pt).Nonempty := by
    rw [AffineSubspace.nonempty_iff_ne_bot]
    rintro rfl
    rw [AffineSubspace.direction_bot, finrank_bot] at hH
    omega
  set D := H.direction
  have hc : finrank ℝ Dᗮ = 1 := by
    have := Submodule.finrank_add_finrank_orthogonal D
    rw [finrank_euclideanSpace_fin, hH] at this
    omega
  obtain ⟨N, hN, hN0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := Dᗮ) (by
    intro h
    rw [h, finrank_bot] at hc
    omega)
  have hspan : (ℝ ∙ N) = Dᗮ :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hN)
      (by rw [finrank_span_singleton hN0, hc])
  have hD : D = (ℝ ∙ N)ᗮ := by rw [hspan, Submodule.orthogonal_orthogonal]
  refine ⟨![WithLp.ofLp N 0, WithLp.ofLp N 1, WithLp.ofLp N 2, -inner ℝ N p0], ?_, ?_⟩
  · ext x
    rw [mem_plane, ← AffineSubspace.vsub_right_mem_direction_iff_mem hp0, ← SetLike.mem_coe]
    change _ ↔ x -ᵥ p0 ∈ (D : Set Pt)
    rw [hD, SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub,
      inner_sub_right, Covec.eval_eq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    constructor <;> intro h <;> linarith
  · intro h
    apply hN0
    ext i
    have := congrFun h i
    fin_cases i <;> simpa [normal] using this

/-! ### Two distinct planes meet in a line -/

/-- Points lying in two distinct planes of `ℝ³` are collinear. -/
theorem collinear_of_subset_two_planes {H H' : AffineSubspace ℝ Pt}
    (h2 : finrank ℝ H.direction = 2) (h2' : finrank ℝ H'.direction = 2) (hne : H ≠ H')
    {s : Set Pt} (hs : s ⊆ H) (hs' : s ⊆ H') : Collinear ℝ s := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact collinear_empty ℝ Pt
  have hpH := hs hp
  have hpH' := hs' hp
  have hdir : H.direction ≠ H'.direction := fun e =>
    hne (AffineSubspace.ext_of_direction_eq e ⟨p, hpH, hpH'⟩)
  have hlt : H.direction < H.direction ⊔ H'.direction := by
    refine lt_of_le_of_ne le_sup_left fun e => hdir ?_
    have hle : H'.direction ≤ H.direction := e ▸ le_sup_right
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [h2, h2'])).symm
  have hsup := Submodule.finrank_lt_finrank_of_lt hlt
  have hsup3 : finrank ℝ ↥(H.direction ⊔ H'.direction) ≤ 3 := by
    have := Submodule.finrank_le (H.direction ⊔ H'.direction)
    rwa [finrank_euclideanSpace_fin] at this
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq H.direction H'.direction
  have hinf : finrank ℝ ↥(H.direction ⊓ H'.direction) ≤ 1 := by omega
  rw [collinear_iff_finrank_le_one]
  refine le_trans (Submodule.finrank_mono ?_) hinf
  rw [← AffineSubspace.direction_inf_of_mem hpH hpH', AffineSubspace.direction]
  exact vectorSpan_mono ℝ (Set.subset_inter hs hs')

/-- If the normal parts of `α qi + β qj + γ qk` vanish, the combination of the affine forms is
constant. -/
theorem eval_comb_eq {qi qj qk : Covec} {α β γ : ℝ}
    (h0 : α * qi 0 + β * qj 0 + γ * qk 0 = 0) (h1 : α * qi 1 + β * qj 1 + γ * qk 1 = 0)
    (h2 : α * qi 2 + β * qj 2 + γ * qk 2 = 0) (x y : Pt) :
    α * qi.eval x + β * qj.eval x + γ * qk.eval x =
      α * qi.eval y + β * qj.eval y + γ * qk.eval y := by
  simp only [Covec.eval_eq]
  linear_combination (WithLp.ofLp x 0 - WithLp.ofLp y 0) * h0 +
    (WithLp.ofLp x 1 - WithLp.ofLp y 1) * h1 + (WithLp.ofLp x 2 - WithLp.ofLp y 2) * h2

namespace SurfaceN

variable {n : ℕ} (S : SurfaceN n)

/-- The supporting covector of face `f`: `plane (S.cov f) = S.plane f`, with non-zero normal. -/
def cov (f : Fin n) : Covec := (exists_covec_of_plane (S.plane f) (S.plane_finrank f)).choose

theorem plane_cov (f : Fin n) : K12.plane (S.cov f) = S.plane f :=
  (exists_covec_of_plane (S.plane f) (S.plane_finrank f)).choose_spec.1

theorem normal_cov_ne (f : Fin n) : normal (S.cov f) ≠ 0 :=
  (exists_covec_of_plane (S.plane f) (S.plane_finrank f)).choose_spec.2

theorem eval_cov_of_mem_plane {f : Fin n} {x : Pt} (hx : x ∈ S.plane f) :
    (S.cov f).eval x = 0 := by
  rw [← S.plane_cov f] at hx
  exact hx

theorem eval_cov_of_mem_face {f : Fin n} {x : Pt} (hx : x ∈ S.face f) : (S.cov f).eval x = 0 :=
  S.eval_cov_of_mem_plane (S.face_subset_plane f hx)

variable {S}

/-- Independence at a corner, with the side `E(i,k)` following `E(i,j)`. -/
theorem normalDet_ne_zero_of_next {i j k : Fin n} (hji : j ≠ i) (hki : k ≠ i)
    {a b : Fin (S.nv i)} (ha : S.IsSide i j a) (hb : S.IsSide i k b)
    (hab : b = finRotate _ a) : normalDet S.cov i j k ≠ 0 := by
  intro hdet
  have hA := apply_mem_edgeSet_self ℝ (S.poly i) a
  have hB1 : S.poly i b ∈ (S.poly i).edgeSet ℝ a := by
    rw [hab]; exact apply_finRotate_mem_edgeSet ℝ _ a
  have hB2 := apply_mem_edgeSet_self ℝ (S.poly i) b
  have hC := apply_finRotate_mem_edgeSet ℝ (S.poly i) b
  obtain ⟨Ai, Aj⟩ := ha.mem.mp hA
  obtain ⟨Bi, Bj⟩ := ha.mem.mp hB1
  have Bk := (hb.mem.mp hB2).2
  obtain ⟨Ci, Ck⟩ := hb.mem.mp hC
  have hmin := S.minimal i b
  have hprev : prevIdx b = a := by simp only [prevIdx, hab, Equiv.symm_apply_apply]
  rw [hprev] at hmin
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hl : ∀ l : Fin 3, v 0 * S.cov i l.castSucc + v 1 * S.cov j l.castSucc +
      v 2 * S.cov k l.castSucc = 0 := by
    intro l
    have := congrFun hv l
    fin_cases l <;>
      simpa [vecMul, dotProduct, Fin.sum_univ_three, normalMatrix, normal] using this
  have key : ∀ x, v 0 * (S.cov i).eval x + v 1 * (S.cov j).eval x +
      v 2 * (S.cov k).eval x = 0 := by
    intro x
    rw [eval_comb_eq (hl 0) (hl 1) (hl 2) x (S.poly i b), S.eval_cov_of_mem_face Bi,
      S.eval_cov_of_mem_face Bj, S.eval_cov_of_mem_face Bk]
    ring
  by_cases hγ : v 2 = 0
  · have key' : ∀ x, v 0 * (S.cov i).eval x + v 1 * (S.cov j).eval x = 0 := by
      intro x
      have := key x
      rw [hγ, zero_mul, add_zero] at this
      exact this
    by_cases hα : v 0 = 0
    · have hβ : v 1 ≠ 0 := by
        intro hβ
        apply hv0
        ext l
        fin_cases l <;> simp [hα, hβ, hγ]
      obtain ⟨x, hx⟩ := Covec.exists_eval_ne (S.normal_cov_ne j)
      have := key' x
      rw [hα, zero_mul, zero_add] at this
      exact hx ((mul_eq_zero.mp this).resolve_left hβ)
    by_cases hβ : v 1 = 0
    · obtain ⟨x, hx⟩ := Covec.exists_eval_ne (S.normal_cov_ne i)
      have := key' x
      rw [hβ, zero_mul, add_zero] at this
      exact hx ((mul_eq_zero.mp this).resolve_left hα)
    apply S.plane_ne i j (Ne.symm hji)
    rw [← S.plane_cov i, ← S.plane_cov j]
    ext x
    simp only [K12.mem_plane]
    have := key' x
    constructor <;> intro h
    · rw [h, mul_zero, zero_add] at this
      exact (mul_eq_zero.mp this).resolve_left hβ
    · rw [h, mul_zero, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_left hα
  · have Ak : S.poly i a ∈ S.plane k := by
      rw [← S.plane_cov k, K12.mem_plane]
      have := key (S.poly i a)
      rw [S.eval_cov_of_mem_face Ai, S.eval_cov_of_mem_face Aj] at this
      simpa [hγ] using this
    apply hmin
    apply collinear_of_subset_two_planes (S.plane_finrank i) (S.plane_finrank k)
      (S.plane_ne i k (Ne.symm hki))
    · simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨S.face_subset_plane i Ai, S.face_subset_plane i Bi, S.face_subset_plane i Ci⟩
    · simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Ak, S.face_subset_plane k Bk, S.face_subset_plane k Ck⟩

/-- **(R1), independence** (paper: lem:bridge, converse part): at a common point of three
distinct faces the three normals are linearly independent. -/
theorem normalDet_ne_zero_of_corner {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {x : Pt} (xi : x ∈ S.face i) (xj : x ∈ S.face j) (xk : x ∈ S.face k) :
    normalDet S.cov i j k ≠ 0 := by
  obtain ⟨a, ha⟩ := S.exists_isSide hij
  obtain ⟨b, hb⟩ := S.exists_isSide hik
  rcases (S.corner_iff hij.symm hik.symm hjk ha hb).mp ⟨x, xi, xj, xk⟩ with h | h
  · exact normalDet_ne_zero_of_next hij.symm hik.symm ha hb h
  · have := normalDet_ne_zero_of_next hik.symm hij.symm hb ha h
    rw [normalDet_swap23] at this
    exact neg_ne_zero.mp this

end SurfaceN

end K12

end

end
