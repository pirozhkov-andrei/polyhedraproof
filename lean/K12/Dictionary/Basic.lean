module

public import K12.Defs.Space

/-!
# Helpers for the sign dictionary

Sign bits of products, vector identities in `ℝ³` and facts about points on the line
`L_{ij} = h_i ∩ h_j`, used by `K12/Steps/Dictionary.lean` (paper: Section 5).
-/

@[expose] public section

noncomputable section

namespace K12

open Matrix

/-! ### Sign bits -/

theorem negBit_neg {r : ℝ} (h : r ≠ 0) : negBit (-r) = !negBit r := by
  rcases lt_or_gt_of_ne h with h | h
  · simp [negBit, h, h.le]
  · simp [negBit, h, not_lt.mpr h.le]

/-- The sign bit of a product of non-zero reals is the sum of the sign bits. -/
theorem negBit_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    negBit (x * y) = (negBit x ^^ negBit y) := by
  rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy
  · simp [negBit, hx, hy, (mul_pos_of_neg_of_neg hx hy).le, not_lt.mpr]
  · simp [negBit, hx, mul_neg_of_neg_of_pos hx hy, not_lt.mpr hy.le]
  · simp [negBit, hy, mul_neg_of_pos_of_neg hx hy, not_lt.mpr hx.le]
  · simp [negBit, not_lt.mpr (mul_pos hx hy).le, not_lt.mpr hx.le, not_lt.mpr hy.le]

/-- Multiplying by a positive real does not change the sign bit. -/
theorem negBit_of_pos_mul {k x y : ℝ} (hk : 0 < k) (h : k * x = y) : negBit x = negBit y := by
  subst h
  unfold negBit
  exact decide_eq_decide.mpr
    ⟨fun h => mul_neg_of_pos_of_neg hk h, fun h => neg_of_mul_neg_right h hk.le⟩

theorem negBit_of_pos {r : ℝ} (h : 0 < r) : negBit r = false := by
  simp [negBit, not_lt.mpr h.le]

theorem decide_pos_eq {r : ℝ} (h : r ≠ 0) : decide (0 < r) = !negBit r := by
  rcases lt_or_gt_of_ne h with h | h
  · simp [negBit, h, not_lt.mpr h.le]
  · simp [negBit, h, not_lt.mpr h.le]

/-! ### Vector identities in `ℝ³` -/

/-- If `v ⟂ a` and `v ⟂ b`, then `v` is parallel to `d = a × b`: `(d·d) v = (v·d) d`. -/
theorem smul_eq_of_perp {a b v : Fin 3 → ℝ} (ha : a ⬝ᵥ v = 0) (hb : b ⬝ᵥ v = 0) :
    ((a ⨯₃ b) ⬝ᵥ (a ⨯₃ b)) • v = (v ⬝ᵥ (a ⨯₃ b)) • (a ⨯₃ b) := by
  have h1 : v ⨯₃ (a ⨯₃ b) = 0 := by
    rw [cross_cross_eq_smul_sub_smul', dotProduct_comm v b, hb, ha]
    simp
  have h2 := cross_cross_eq_smul_sub_smul' (a ⨯₃ b) v (a ⨯₃ b)
  rw [h1, map_zero] at h2
  exact (sub_eq_zero.mp h2.symm)

theorem dotProduct_self_pos {d : Fin 3 → ℝ} (h : d ≠ 0) : 0 < d ⬝ᵥ d := by
  have h0 : 0 ≤ d ⬝ᵥ d := Finset.sum_nonneg fun i _ => mul_self_nonneg (d i)
  rcases h0.lt_or_eq with h' | h'
  · exact h'
  · exact absurd (dotProduct_self_eq_zero.mp h'.symm) h

theorem smul_cross_smul (c e : ℝ) (u v : Fin 3 → ℝ) :
    (c • u) ⨯₃ (e • v) = (c * e) • (u ⨯₃ v) := by
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]

/-- `((A × B) × (A × C)) · A = det(A,B,C) ‖A‖²` (paper: proof of lem:turn). -/
theorem cross_cross_dot (A B C : Fin 3 → ℝ) :
    ((A ⨯₃ B) ⨯₃ (A ⨯₃ C)) ⬝ᵥ A = (A ⬝ᵥ B ⨯₃ C) * (A ⬝ᵥ A) := by
  simp only [cross_apply, dotProduct, Fin.sum_univ_three]
  simp
  ring

/-! ### The normals and the line `L_{ij}` -/

/-- `n_k · d_{ij} = det(n_i, n_j, n_k)`. -/
theorem normal_dot_lineDir {n : ℕ} (q : Fin n → Covec) (i j k : Fin n) :
    normal (q k) ⬝ᵥ lineDir q i j = normalDet q i j k := by
  simp only [lineDir, normalDet, normalMatrix, Matrix.det_fin_three, cross_apply, dotProduct,
    Fin.sum_univ_three]
  simp
  ring

/-- `n_f · (n_a × n_b) = det(n_f, n_a, n_b)`. -/
theorem normal_dot_cross {n : ℕ} (q : Fin n → Covec) (f a b : Fin n) :
    normal (q f) ⬝ᵥ (normal (q a) ⨯₃ normal (q b)) = normalDet q f a b :=
  triple_product_eq_det _ _ _

theorem lineDir_ne_zero {n : ℕ} {q : Fin n → Covec} {i j k : Fin n} (h : normalDet q i j k ≠ 0) :
    lineDir q i j ≠ 0 := by
  intro h0
  apply h
  rw [← normal_dot_lineDir, h0, dotProduct_zero]

theorem normal_ne_zero_of_normalDet {n : ℕ} {q : Fin n → Covec} {i j k : Fin n}
    (h : normalDet q i j k ≠ 0) : normal (q i) ≠ 0 := by
  intro h0
  apply h
  simp [normalDet, normalMatrix, h0, Matrix.det_fin_three]

/-- `n_u · P = -d_u` for a point `P` of the plane of `q u`. -/
theorem normal_dot_of_mem_plane {q : Covec} {x : Pt} (h : x ∈ plane q) :
    normal q ⬝ᵥ WithLp.ofLp x = - q 3 := by
  simp only [mem_plane, Covec.eval] at h
  linarith

/-- The difference of two points of `L_{ij}` is orthogonal to `n_i` and `n_j`, hence parallel
to `d_{ij}`. -/
theorem line_sub_smul {n : ℕ} {q : Fin n → Covec} {i j k l : Fin n}
    (hk : normalDet q i j k ≠ 0) (hl : normalDet q i j l ≠ 0) :
    (lineDir q i j ⬝ᵥ lineDir q i j) • WithLp.ofLp (vertexPt q i j l - vertexPt q i j k) =
      (WithLp.ofLp (vertexPt q i j l - vertexPt q i j k) ⬝ᵥ lineDir q i j) • lineDir q i j := by
  obtain ⟨hki, hkj, -⟩ := vertexPt_mem_plane hk
  obtain ⟨hli, hlj, -⟩ := vertexPt_mem_plane hl
  apply smul_eq_of_perp
  · rw [WithLp.ofLp_sub, dotProduct_sub, normal_dot_of_mem_plane hli,
      normal_dot_of_mem_plane hki, sub_self]
  · rw [WithLp.ofLp_sub, dotProduct_sub, normal_dot_of_mem_plane hlj,
      normal_dot_of_mem_plane hkj, sub_self]

/-- The key identity behind thm:order: with `s = (P_{ijl} - P_{ijk}) · d_{ij}`,
`‖d_{ij}‖² h_l(P_{ijk}) = -s D_{ijl}`. -/
theorem line_eval_identity {n : ℕ} {q : Fin n → Covec} {i j k l : Fin n}
    (hk : normalDet q i j k ≠ 0) (hl : normalDet q i j l ≠ 0) :
    (lineDir q i j ⬝ᵥ lineDir q i j) * (q l).eval (vertexPt q i j k) =
      -((WithLp.ofLp (vertexPt q i j l - vertexPt q i j k) ⬝ᵥ lineDir q i j) *
        normalDet q i j l) := by
  have h := congrArg (normal (q l) ⬝ᵥ ·) (line_sub_smul hk hl)
  simp only [dotProduct_smul, smul_eq_mul, normal_dot_lineDir] at h
  obtain ⟨-, -, hll⟩ := vertexPt_mem_plane hl
  rw [WithLp.ofLp_sub, dotProduct_sub, normal_dot_of_mem_plane hll] at h
  rw [WithLp.ofLp_sub, Covec.eval]
  linear_combination -h

/-! ### Three non-zero reals summing to zero (paper: Section 6.1) -/

/-- Three non-zero reals summing to zero do not all have the same sign bit. -/
theorem not_negBit_all_eq {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : x + y + z = 0) : ¬ (negBit x = negBit y ∧ negBit y = negBit z) := by
  rintro ⟨hxy, hyz⟩
  unfold negBit at hxy hyz
  by_cases hx' : x < 0
  · have hy' : y < 0 := by simpa [hx'] using hxy.symm
    have hz' : z < 0 := by simpa [hy'] using hyz.symm
    linarith
  · have hy' : ¬ y < 0 := by simpa [hx'] using hxy.symm
    have hz' : ¬ z < 0 := by simpa [hy'] using hyz.symm
    have := lt_of_le_of_ne (not_lt.mp hx') (Ne.symm hx)
    have := lt_of_le_of_ne (not_lt.mp hy') (Ne.symm hy)
    have := lt_of_le_of_ne (not_lt.mp hz') (Ne.symm hz)
    linarith

/-! ### Inversion parity of a 4-tuple -/

/-- The parity of the number of inversions of `(a,b,c,d)`, i.e. the parity of the permutation
sorting the tuple when its entries are distinct. -/
def inv4 {α : Type*} [LinearOrder α] (a b c d : α) : Bool :=
  decide (b < a) ^^ decide (c < a) ^^ decide (d < a) ^^ decide (c < b) ^^ decide (d < b) ^^
    decide (d < c)

theorem decide_lt_flip {α : Type*} [LinearOrder α] {a b : α} (h : a ≠ b) :
    decide (a < b) = !decide (b < a) := by
  rcases lt_or_gt_of_ne h with h | h
  · simp [h, h.asymm]
  · simp [h, h.asymm]

theorem inv4_lt {α : Type*} [LinearOrder α] {a b c d : α} (hab : a < b) (hbc : b < c)
    (hcd : c < d) : inv4 a b c d = false := by
  simp [inv4, hab.asymm, (hab.trans hbc).asymm, (hab.trans (hbc.trans hcd)).asymm, hbc.asymm,
    (hbc.trans hcd).asymm, hcd.asymm]

theorem inv4_swap12 {α : Type*} [LinearOrder α] {a b : α} (c d : α) (h : a ≠ b) :
    inv4 b a c d = !inv4 a b c d := by
  simp only [inv4, decide_lt_flip h]
  cases decide (b < a) <;> cases decide (c < a) <;> cases decide (d < a) <;>
    cases decide (c < b) <;> cases decide (d < b) <;> cases decide (d < c) <;> rfl

theorem inv4_swap23 {α : Type*} [LinearOrder α] (a : α) {b c : α} (d : α) (h : b ≠ c) :
    inv4 a c b d = !inv4 a b c d := by
  simp only [inv4, decide_lt_flip h]
  cases decide (b < a) <;> cases decide (c < a) <;> cases decide (d < a) <;>
    cases decide (c < b) <;> cases decide (d < b) <;> cases decide (d < c) <;> rfl

theorem inv4_swap34 {α : Type*} [LinearOrder α] (a b : α) {c d : α} (h : c ≠ d) :
    inv4 a b d c = !inv4 a b c d := by
  simp only [inv4, decide_lt_flip h]
  cases decide (b < a) <;> cases decide (c < a) <;> cases decide (d < a) <;>
    cases decide (c < b) <;> cases decide (d < b) <;> cases decide (d < c) <;> rfl

/-! ### Boolean facts behind lem:cutorder -/

/-- The three sign bits of (GP) are all shifted by the same bit under a reorientation. -/
theorem gp_bool_reorient : ∀ ab cd ac bd ad bc ta tb tc td : Bool,
    (¬ (((ab ^^ ta ^^ tb) ^^ (cd ^^ tc ^^ td)) = !((ac ^^ ta ^^ tc) ^^ (bd ^^ tb ^^ td)) ∧
        (!((ac ^^ ta ^^ tc) ^^ (bd ^^ tb ^^ td))) = ((ad ^^ ta ^^ td) ^^ (bc ^^ tb ^^ tc)))) ↔
      ¬ ((ab ^^ cd) = !(ac ^^ bd) ∧ (!(ac ^^ bd)) = (ad ^^ bc)) := by
  decide

/-- A tournament on four elements without directed `3`-cycles satisfies (GP). The six bits are
those of the pairs in tuple order; `¬(xy = yz ∧ xz ≠ xy)` says the triple is not a cycle. -/
theorem gp_bool_of_acyclic : ∀ ab ac ad bc bd cd : Bool,
    ¬ (ab = bc ∧ ac ≠ ab) → ¬ (ab = bd ∧ ad ≠ ab) → ¬ (ac = cd ∧ ad ≠ ac) →
      ¬ (bc = cd ∧ bd ≠ bc) →
      ¬ ((ab ^^ cd) = !(ac ^^ bd) ∧ (!(ac ^^ bd)) = (ad ^^ bc)) := by
  decide

/-- (GP) at `(r,x,y,z)` forces transitivity of the cut order at `r`. -/
theorem gp_bool_trans : ∀ rx ry rz xy yz xz : Bool,
    ¬ ((rx ^^ yz) = !(ry ^^ xz) ∧ (!(ry ^^ xz)) = (rz ^^ xy)) →
      (xy ^^ rx ^^ ry) = true → (yz ^^ ry ^^ rz) = true → (xz ^^ rx ^^ rz) = true := by
  decide

end K12

end

end
