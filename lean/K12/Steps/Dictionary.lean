module

public import K12.Defs.Space
public import K12.Dictionary.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Data.Fintype.Basic

/-!
# The sign dictionary (paper: Section 5 `sec:dictionary`, Section 6 `sec:chirotope`)

Helpers are in `K12/Dictionary/Basic.lean`. Everything here is algebra about covectors;
no topology.

Notation. For faces `q : Fin n → Covec`, the bracket bits are taken on the extended family
`ext q` (label `0` = plane at infinity, label `i.succ` = face `i`), for *ordered* 4-tuples of
labels: `X q a b c d = [ [a,b,c,d] < 0 ]`, which changes by the parity of a permutation of the
tuple (paper: `X_{σ(S)} = X_S ⊕ par(σ)`). So the paper's `X_{0ijk}` is `X q 0 i.succ j.succ k.succ`.
-/

@[expose] public section

noncomputable section

namespace K12

open Matrix

variable {n : ℕ}

/-- The bit `X` of an ordered 4-tuple of labels `0..n` (paper: Section 5). -/
def X (q : Fin n → Covec) (a b c d : Fin (n + 1)) : Bool := negBit (bracket4 (ext q) a b c d)

/-- `Ord(i,j;k,l)`: the point `P_{ijk}` precedes `P_{ijl}` on `L_{ij}` oriented by
`d_{ij} = n_i × n_j` (paper: before thm:order). Both points lie on `L_{ij}`, so this is the sign
of the coordinate `t` in `P_{ijl} - P_{ijk} = t d_{ij}`. -/
def Ord (q : Fin n → Covec) (i j k l : Fin n) : Prop :=
  0 < WithLp.ofLp (vertexPt q i j l - vertexPt q i j k) ⬝ᵥ lineDir q i j

/-- `Ord` as a bit. -/
def ordBit (q : Fin n → Covec) (i j k l : Fin n) : Bool :=
  @decide (Ord q i j k l) (Classical.propDecidable _)

/-- `w(f;a,b) = ((v - P_{fax}) × (P_{fby} - v)) · n_f` with `v = P_{fab}` (paper: before
lem:turn; there `x`, `y` are the far ends of `E(f,a)` and `E(f,b)`, but the identity of lem:turn
holds for any labels `x, y ∉ {f,a,b}`). -/
def turnW (q : Fin n → Covec) (f a b x y : Fin n) : ℝ :=
  (WithLp.ofLp (vertexPt q f a b - vertexPt q f a x) ⨯₃
      WithLp.ofLp (vertexPt q f b y - vertexPt q f a b)) ⬝ᵥ normal (q f)

/-! ### lem:cofactor -/

/-- lem:cofactor, first identity: `[0,i,j,k] = -det(n_i,n_j,n_k)` (expansion along the row `q0`).
Unconditional. -/
theorem bracket4_zero_succ (q : Fin n → Covec) (i j k : Fin n) :
    bracket4 (ext q) 0 i.succ j.succ k.succ = - normalDet q i j k := by
  simp [bracket4, normalDet, normalMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ, q0,
    normal, Fin.succAbove]
  ring

/-- lem:cofactor, second identity: `[i,j,k,l] = det(n_i,n_j,n_k) · h_l(P_{ijk})` when
`n_i, n_j, n_k` are independent (proof: substitute `d_u = -n_u · P_{ijk}`, `u = i,j,k`). -/
theorem bracket4_succ_eq (q : Fin n → Covec) (i j k l : Fin n) (h : normalDet q i j k ≠ 0) :
    bracket4 (ext q) i.succ j.succ k.succ l.succ =
      normalDet q i j k * (q l).eval (vertexPt q i j k) := by
  obtain ⟨hi, hj, hk⟩ := vertexPt_mem_plane h
  set P := WithLp.ofLp (vertexPt q i j k) with hP
  simp only [mem_plane, Covec.eval, ← hP] at hi hj hk ⊢
  simp only [normal, dotProduct, Fin.sum_univ_three] at hi hj hk ⊢
  simp at hi hj hk
  simp [bracket4, normalDet, normalMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    normal, Fin.succAbove]
  have ei : q i 3 = -(q i 0 * P 0 + q i 1 * P 1 + q i 2 * P 2) := by linarith
  have ej : q j 3 = -(q j 0 * P 0 + q j 1 * P 1 + q j 2 * P 2) := by linarith
  have ek : q k 3 = -(q k 0 * P 0 + q k 1 * P 1 + q k 2 * P 2) := by linarith
  rw [ei, ej, ek]
  ring

/-- Under (G) every bracket of four distinct labels is non-zero (ordered tuples).
-/
theorem GeneralPosition.bracket4_ne_zero {q : Fin n → Covec} (hG : GeneralPosition q)
    {a b c d : Fin (n + 1)} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : bracket4 (ext q) a b c d ≠ 0 := by
  set v : Fin 4 → Fin (n + 1) := ![a, b, c, d] with hv
  have hinj : Function.Injective v := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [v, eq_comm]
  set S := Finset.univ.image v with hS_def
  have hS : S.card = 4 := by rw [Finset.card_image_of_injective _ hinj]; simp
  have h := hG S hS
  simp only [bracketSet, hS, ↓reduceDIte] at h
  have hmem : ∀ r, ∃ i, v i = S.orderEmbOfFin hS r := fun r => by
    have hr : S.orderEmbOfFin hS r ∈ Finset.univ.image v := S.orderEmbOfFin_mem hS r
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hr
    exact ⟨i, hi⟩
  choose τ hτ using hmem
  have hτi : Function.Injective τ := fun x y hxy =>
    (S.orderEmbOfFin hS).injective (by rw [← hτ, ← hτ, hxy])
  set σ := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτi)
  have hrows : (![ext q a, ext q b, ext q c, ext q d] : Fin 4 → Covec) = ext q ∘ v := by
    funext r; fin_cases r <;> rfl
  have hM : (Matrix.of fun r => ext q (S.orderEmbOfFin hS r)) =
      (Matrix.of ![ext q a, ext q b, ext q c, ext q d]).submatrix σ id := by
    ext r s
    simp [σ, hrows, ← hτ r]
  rw [hM, Matrix.det_permute] at h
  intro h0
  apply h
  rw [bracket4] at h0
  rw [h0, mul_zero]

/-- Under (G) three distinct faces have independent normals (paper: lem:cofactor and (G)). -/
theorem GeneralPosition.normalDet_ne_zero {q : Fin n → Covec} (hG : GeneralPosition q)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : normalDet q i j k ≠ 0 := by
  have h := hG.bracket4_ne_zero (a := 0) (b := i.succ) (c := j.succ) (d := k.succ)
    (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm (Fin.succ_ne_zero k).symm
    (by simpa using hij) (by simpa using hik) (by simpa using hjk)
  rw [bracket4_zero_succ] at h
  exact neg_ne_zero.mp h

theorem GeneralPosition.bracket4_succ_ne_zero {q : Fin n → Covec} (hG : GeneralPosition q)
    {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hkl : k ≠ l) : bracket4 (ext q) i.succ j.succ k.succ l.succ ≠ 0 :=
  hG.bracket4_ne_zero (by simpa using hij) (by simpa using hik) (by simpa using hil)
    (by simpa using hjk) (by simpa using hjl) (by simpa using hkl)

/-- Under (G), `P_{ijk} ≠ P_{ijl}` in the strong sense that the coordinate
`s = (P_{ijl} - P_{ijk}) · d_{ij}` is non-zero. -/
theorem GeneralPosition.ordCoord_ne_zero {q : Fin n → Covec} (hG : GeneralPosition q)
    {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hkl : k ≠ l) :
    WithLp.ofLp (vertexPt q i j l - vertexPt q i j k) ⬝ᵥ lineDir q i j ≠ 0 := by
  have hk := hG.normalDet_ne_zero hij hik hjk
  have hl := hG.normalDet_ne_zero hij hil hjl
  have hB := hG.bracket4_succ_ne_zero hij hik hil hjk hjl hkl
  rw [bracket4_succ_eq q i j k l hk] at hB
  have hc := right_ne_zero_of_mul hB
  have hd := dotProduct_self_pos (lineDir_ne_zero hk)
  have hkey := line_eval_identity hk hl
  intro h0
  rw [h0, zero_mul, neg_zero] at hkey
  exact hc ((mul_eq_zero.mp hkey).resolve_left hd.ne')

theorem ordBit_eq_true {q : Fin n → Covec} {i j k l : Fin n} :
    ordBit q i j k l = true ↔ Ord q i j k l := by
  simp [ordBit]

/-- Under (G), `Ord(i,j;k,l)` is the complement of the sign bit of
`s = (P_{ijl} - P_{ijk}) · d_{ij}`. -/
theorem GeneralPosition.ordBit_eq {q : Fin n → Covec} (hG : GeneralPosition q)
    {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hkl : k ≠ l) :
    ordBit q i j k l =
      !negBit (WithLp.ofLp (vertexPt q i j l - vertexPt q i j k) ⬝ᵥ lineDir q i j) := by
  rw [← decide_pos_eq (hG.ordCoord_ne_zero hij hik hil hjk hjl hkl)]
  rw [Bool.eq_iff_iff, ordBit_eq_true, decide_eq_true_iff]
  rfl

/-! ### Symmetries and transitivity of `Ord` -/

/-- Exchanging `k, l` reverses `Ord` (under (G) the two points are distinct). -/
theorem GeneralPosition.ordBit_swap34 {q : Fin n → Covec} (hG : GeneralPosition q)
    {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hkl : k ≠ l) : ordBit q i j l k = !ordBit q i j k l := by
  rw [hG.ordBit_eq hij hil hik hjl hjk (Ne.symm hkl), hG.ordBit_eq hij hik hil hjk hjl hkl,
    ← neg_sub, WithLp.ofLp_neg, neg_dotProduct,
    negBit_neg (hG.ordCoord_ne_zero hij hik hil hjk hjl hkl)]

theorem lineDir_swap (q : Fin n → Covec) (i j : Fin n) : lineDir q j i = - lineDir q i j :=
  (cross_anticomm _ _).symm

/-- Exchanging `i, j` reverses the orientation `d_{ij}` of `L_{ij}`, hence `Ord`. -/
theorem GeneralPosition.ordBit_swap12 {q : Fin n → Covec} (hG : GeneralPosition q)
    {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hkl : k ≠ l) : ordBit q j i k l = !ordBit q i j k l := by
  rw [hG.ordBit_eq (Ne.symm hij) hjk hjl hik hil hkl, hG.ordBit_eq hij hik hil hjk hjl hkl,
    vertexPt_swap12 q i j l, vertexPt_swap12 q i j k, lineDir_swap, dotProduct_neg,
    negBit_neg (hG.ordCoord_ne_zero hij hik hil hjk hjl hkl)]

/-- `Ord` is transitive along `L_{ij}` (unconditional: the coordinates add). -/
theorem Ord.trans {q : Fin n → Covec} {i j k l u : Fin n} (h₁ : Ord q i j k l)
    (h₂ : Ord q i j l u) : Ord q i j k u := by
  unfold Ord at *
  have : WithLp.ofLp (vertexPt q i j u - vertexPt q i j k) =
      WithLp.ofLp (vertexPt q i j u - vertexPt q i j l) +
        WithLp.ofLp (vertexPt q i j l - vertexPt q i j k) := by
    simp only [WithLp.ofLp_sub]; abel
  rw [this, add_dotProduct]
  exact add_pos h₂ h₁

/-! ### thm:order, lem:onb, lem:turn -/

/-- **thm:order** (order bits): `Ord(i,j;k,l) = X_{0ijk} ⊕ X_{0ijl} ⊕ X_{ijkl}` for distinct
`i,j,k,l`, under (G). -/
theorem ord_iff_xor {q : Fin n → Covec} (hG : GeneralPosition q) {i j k l : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    Ord q i j k l ↔
      (X q 0 i.succ j.succ k.succ ^^ X q 0 i.succ j.succ l.succ ^^
        X q i.succ j.succ k.succ l.succ) = true := by
  have hk := hG.normalDet_ne_zero hij hik hjk
  have hl := hG.normalDet_ne_zero hij hil hjl
  have hB := hG.bracket4_succ_ne_zero hij hik hil hjk hjl hkl
  rw [bracket4_succ_eq q i j k l hk] at hB
  have hc := right_ne_zero_of_mul hB
  have hs := hG.ordCoord_ne_zero hij hik hil hjk hjl hkl
  have hd := dotProduct_self_pos (lineDir_ne_zero hk)
  have hneg := negBit_of_pos_mul hd (line_eval_identity hk hl)
  rw [negBit_neg (mul_ne_zero hs hl), negBit_mul hs hl] at hneg
  rw [← ordBit_eq_true, hG.ordBit_eq hij hik hil hjk hjl hkl]
  simp only [X, bracket4_zero_succ, bracket4_succ_eq q i j k l hk, negBit_neg hk, negBit_neg hl,
    negBit_mul hk hc, hneg]
  cases negBit (WithLp.ofLp (vertexPt q i j l - vertexPt q i j k) ⬝ᵥ lineDir q i j) <;>
    cases negBit (normalDet q i j k) <;> cases negBit (normalDet q i j l) <;> decide

/-- **lem:onb**: with `{z₀, z₁}` the ends of an edge on `L_{ij}` and `u` another label,
`OnB(i,j;u) = Ord(i,j;z₀,u) ⊕ Ord(i,j;z₁,u)` is `1` iff `P_{iju}` lies in the relative
interior of the segment `[P_{ijz₀}, P_{ijz₁}]`, under (G). -/
theorem onB_iff {q : Fin n → Covec} (hG : GeneralPosition q) {i j z₀ z₁ u : Fin n}
    (hij : i ≠ j) (hz₀ : z₀ ≠ i ∧ z₀ ≠ j) (hz₁ : z₁ ≠ i ∧ z₁ ≠ j) (hu : u ≠ i ∧ u ≠ j)
    (_hz : z₀ ≠ z₁) (hu₀ : u ≠ z₀) (hu₁ : u ≠ z₁) :
    (ordBit q i j z₀ u ^^ ordBit q i j z₁ u) = true ↔
      vertexPt q i j u ∈ openSegment ℝ (vertexPt q i j z₀) (vertexPt q i j z₁) := by
  -- `z₀ ≠ z₁` is not needed: for `z₀ = z₁` both sides are false.
  obtain ⟨hz₀i, hz₀j⟩ := hz₀
  obtain ⟨hz₁i, hz₁j⟩ := hz₁
  obtain ⟨hui, huj⟩ := hu
  have hD₀ := hG.normalDet_ne_zero hij (Ne.symm hz₀i) (Ne.symm hz₀j)
  have hD₁ := hG.normalDet_ne_zero hij (Ne.symm hz₁i) (Ne.symm hz₁j)
  have hDu := hG.normalDet_ne_zero hij (Ne.symm hui) (Ne.symm huj)
  have ho₀ := hG.ordBit_eq hij (Ne.symm hz₀i) (Ne.symm hui) (Ne.symm hz₀j) (Ne.symm huj)
    (Ne.symm hu₀)
  have ho₁ := hG.ordBit_eq hij (Ne.symm hz₁i) (Ne.symm hui) (Ne.symm hz₁j) (Ne.symm huj)
    (Ne.symm hu₁)
  have hs₀ := hG.ordCoord_ne_zero hij (Ne.symm hz₀i) (Ne.symm hui) (Ne.symm hz₀j) (Ne.symm huj)
    (Ne.symm hu₀)
  have hs₁ := hG.ordCoord_ne_zero hij (Ne.symm hz₁i) (Ne.symm hui) (Ne.symm hz₁j) (Ne.symm huj)
    (Ne.symm hu₁)
  have e₀ := line_sub_smul hD₀ hDu
  have e₁ := line_sub_smul hD₁ hDu
  have hα := dotProduct_self_pos (lineDir_ne_zero hDu)
  rw [ho₀, ho₁]
  simp only [WithLp.ofLp_sub] at e₀ e₁ hs₀ hs₁ ⊢
  set U := WithLp.ofLp (vertexPt q i j u)
  set A := WithLp.ofLp (vertexPt q i j z₀)
  set B := WithLp.ofLp (vertexPt q i j z₁)
  set d := lineDir q i j
  set α := d ⬝ᵥ d
  set s₀ := (U - A) ⬝ᵥ d
  set s₁ := (U - B) ⬝ᵥ d
  constructor
  · intro h
    have hsign : (s₀ < 0 ∧ 0 < s₁) ∨ (0 < s₀ ∧ s₁ < 0) := by
      rcases lt_or_gt_of_ne hs₀ with h₀ | h₀ <;> rcases lt_or_gt_of_ne hs₁ with h₁ | h₁
      · simp [negBit, h₀, h₁] at h
      · exact Or.inl ⟨h₀, h₁⟩
      · exact Or.inr ⟨h₀, h₁⟩
      · simp [negBit, not_lt.mpr h₀.le, not_lt.mpr h₁.le] at h
    have hden : s₁ - s₀ ≠ 0 := by
      intro h0; rcases hsign with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> linarith
    obtain ⟨a, ha⟩ : ∃ a, a * (s₁ - s₀) = s₁ := ⟨s₁ / (s₁ - s₀), div_mul_cancel₀ _ hden⟩
    obtain ⟨b, hb⟩ : ∃ b, b * (s₁ - s₀) = -s₀ := ⟨-s₀ / (s₁ - s₀), div_mul_cancel₀ _ hden⟩
    refine ⟨a, b, ?_, ?_, ?_, ?_⟩
    · rcases hsign with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> nlinarith
    · rcases hsign with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> nlinarith
    · apply mul_right_cancel₀ hden
      linear_combination ha + hb
    · apply WithLp.ofLp_injective 2
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul]
      funext r
      have e₀r := congrFun e₀ r
      have e₁r := congrFun e₁ r
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul] at e₀r e₁r ⊢
      apply mul_left_cancel₀ (mul_ne_zero hα.ne' hden)
      linear_combination (α * A r) * ha + (α * B r) * hb + (-s₁) * e₀r + s₀ * e₁r
  · rintro ⟨a, b, ha, hb, hab, hzu⟩
    have hU : U = a • A + b • B := by
      simp only [U, A, B, ← hzu, WithLp.ofLp_add, WithLp.ofLp_smul]
    set t := (B - A) ⬝ᵥ d
    have hst₀ : b * t = s₀ := by
      simp only [s₀, t, hU, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul]
      linear_combination -(A ⬝ᵥ d) * hab
    have hst₁ : a * -t = s₁ := by
      simp only [s₁, t, hU, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul]
      linear_combination -(B ⬝ᵥ d) * hab
    have ht : t ≠ 0 := by rintro h0; rw [h0, mul_zero] at hst₀; exact hs₀ hst₀.symm
    rw [← negBit_of_pos_mul hb hst₀, ← negBit_of_pos_mul ha hst₁, negBit_neg ht]
    cases negBit t <;> rfl

/-- **lem:turn** (turn bits): `[w(f;a,b) < 0] = 1 ⊕ Ord(f,a;x,b) ⊕ Ord(f,b;a,y) ⊕ X_{0fab}`,
under (G), for distinct `f,a,b` and `x, y ∉ {f,a,b}`. -/
theorem turn_negBit {q : Fin n → Covec} (hG : GeneralPosition q) {f a b x y : Fin n}
    (hfa : f ≠ a) (hfb : f ≠ b) (hab : a ≠ b) (hx : x ≠ f ∧ x ≠ a ∧ x ≠ b)
    (hy : y ≠ f ∧ y ≠ a ∧ y ≠ b) :
    negBit (turnW q f a b x y) =
      (true ^^ ordBit q f a x b ^^ ordBit q f b a y ^^ X q 0 f.succ a.succ b.succ) := by
  obtain ⟨hxf, hxa, hxb⟩ := hx
  obtain ⟨hyf, hya, hyb⟩ := hy
  have hD := hG.normalDet_ne_zero hfa hfb hab
  have hDx := hG.normalDet_ne_zero hfa (Ne.symm hxf) (Ne.symm hxa)
  have hDba := hG.normalDet_ne_zero hfb hfa (Ne.symm hab)
  have hDy := hG.normalDet_ne_zero hfb (Ne.symm hyf) (Ne.symm hyb)
  have ho₁ := hG.ordBit_eq hfa (Ne.symm hxf) hfb (Ne.symm hxa) hab hxb
  have hs := hG.ordCoord_ne_zero hfa (Ne.symm hxf) hfb (Ne.symm hxa) hab hxb
  have ho₂ := hG.ordBit_eq hfb hfa (Ne.symm hyf) (Ne.symm hab) (Ne.symm hyb) (Ne.symm hya)
  have ht := hG.ordCoord_ne_zero hfb hfa (Ne.symm hyf) (Ne.symm hab) (Ne.symm hyb) (Ne.symm hya)
  have e₁ := line_sub_smul hDx hD
  have e₂ := line_sub_smul hDba hDy
  rw [vertexPt_swap23 q f a b] at ho₂ ht e₂
  have hα₁ := dotProduct_self_pos (lineDir_ne_zero hD)
  have hα₂ := dotProduct_self_pos (lineDir_ne_zero hDy)
  have hN := dotProduct_self_pos (normal_ne_zero_of_normalDet hD)
  set s := WithLp.ofLp (vertexPt q f a b - vertexPt q f a x) ⬝ᵥ lineDir q f a
  set t := WithLp.ofLp (vertexPt q f b y - vertexPt q f a b) ⬝ᵥ lineDir q f b
  have hw : (lineDir q f a ⬝ᵥ lineDir q f a * (lineDir q f b ⬝ᵥ lineDir q f b)) *
      turnW q f a b x y = s * t * normalDet q f a b * (normal (q f) ⬝ᵥ normal (q f)) := by
    unfold turnW
    rw [← smul_eq_mul, ← smul_dotProduct, ← smul_cross_smul, e₁, e₂, smul_cross_smul,
      smul_dotProduct, smul_eq_mul, lineDir, lineDir, cross_cross_dot, normal_dot_cross]
    ring
  rw [negBit_of_pos_mul (mul_pos hα₁ hα₂) hw, negBit_mul (mul_ne_zero (mul_ne_zero hs ht) hD)
    hN.ne', negBit_of_pos hN, negBit_mul (mul_ne_zero hs ht) hD, negBit_mul hs ht, ho₁, ho₂, X,
    bracket4_zero_succ, negBit_neg hD]
  cases negBit s <;> cases negBit t <;> cases negBit (normalDet q f a b) <;> rfl

/-! ### Three-term Grassmann–Plücker relation and the cut order (sec:chirotope) -/

/-- The three-term Grassmann–Plücker relation for the contraction at `{i,j}`:
`[ijab][ijcd] - [ijac][ijbd] + [ijad][ijbc] = 0` (paper: Section 6.1). Unconditional
(a polynomial identity). -/
theorem plucker_three_term {m : ℕ} (Q : Fin m → Covec) (i j a b c d : Fin m) :
    bracket4 Q i j a b * bracket4 Q i j c d - bracket4 Q i j a c * bracket4 Q i j b d +
      bracket4 Q i j a d * bracket4 Q i j b c = 0 := by
  simp [bracket4, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- Exchanging the last two labels changes the sign of the bracket. -/
theorem bracket4_swap34 {m : ℕ} (Q : Fin m → Covec) (a b c d : Fin m) :
    bracket4 Q a b d c = - bracket4 Q a b c d := by
  simp [bracket4, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- Exchanging the first two labels changes the sign of the bracket. -/
theorem bracket4_swap12 {m : ℕ} (Q : Fin m → Covec) (a b c d : Fin m) :
    bracket4 Q b a c d = - bracket4 Q a b c d := by
  simp [bracket4, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- Exchanging the middle two labels changes the sign of the bracket. -/
theorem bracket4_swap23 {m : ℕ} (Q : Fin m → Covec) (a b c d : Fin m) :
    bracket4 Q a c b d = - bracket4 Q a b c d := by
  simp [bracket4, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-! ### Ordered tuples versus sorted 4-subsets -/

/-- For an increasing tuple the bracket of the tuple is the bracket of the set. -/
theorem bracketSet_of_lt {m : ℕ} (Q : Fin m → Covec) {a b c d : Fin m} (hab : a < b)
    (hbc : b < c) (hcd : c < d) : bracketSet Q {a, b, c, d} = bracket4 Q a b c d := by
  have hS : ({a, b, c, d} : Finset (Fin m)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcd.ne]
    · simp [hbc.ne, (hbc.trans hcd).ne]
    · simp [hab.ne, (hab.trans hbc).ne, (hab.trans (hbc.trans hcd)).ne]
  have hmono : StrictMono (![a, b, c, d] : Fin 4 → Fin m) := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    fin_cases i <;> simpa
  have hmem : ∀ r, (![a, b, c, d] : Fin 4 → Fin m) r ∈ ({a, b, c, d} : Finset (Fin m)) := by
    intro r; fin_cases r <;> simp
  have hf := Finset.orderEmbOfFin_unique hS hmem hmono
  simp only [bracketSet, hS, ↓reduceDIte, bracket4, ← hf]
  congr 1
  ext r s
  fin_cases r <;> rfl

/-- The statement of `bracket4_eq_inv4` for one tuple. -/
private def BrSign {m : ℕ} (Q : Fin m → Covec) (a b c d : Fin m) : Prop :=
  bracket4 Q a b c d = (if inv4 a b c d then -1 else 1) * bracketSet Q {a, b, c, d}

private theorem brSign_of_lt {m : ℕ} (Q : Fin m → Covec) {a b c d : Fin m} (hab : a < b)
    (hbc : b < c) (hcd : c < d) : BrSign Q a b c d := by
  rw [BrSign, inv4_lt hab hbc hcd, bracketSet_of_lt Q hab hbc hcd]
  simp

private theorem brSign_swap12 {m : ℕ} {Q : Fin m → Covec} {a b c d : Fin m} (h : a ≠ b)
    (hs : BrSign Q b a c d) : BrSign Q a b c d := by
  rw [BrSign, bracket4_swap12, inv4_swap12 c d h, Finset.insert_comm] at hs
  rw [BrSign, ← neg_neg (bracket4 Q a b c d), hs]
  cases inv4 a b c d <;> simp

private theorem brSign_swap23 {m : ℕ} {Q : Fin m → Covec} {a b c d : Fin m} (h : b ≠ c)
    (hs : BrSign Q a c b d) : BrSign Q a b c d := by
  rw [BrSign, bracket4_swap23, inv4_swap23 a d h, Finset.insert_comm c b] at hs
  rw [BrSign, ← neg_neg (bracket4 Q a b c d), hs]
  cases inv4 a b c d <;> simp

private theorem brSign_swap34 {m : ℕ} {Q : Fin m → Covec} {a b c d : Fin m} (h : c ≠ d)
    (hs : BrSign Q a b d c) : BrSign Q a b c d := by
  rw [BrSign, bracket4_swap34, inv4_swap34 a b h, Finset.pair_comm d c] at hs
  rw [BrSign, ← neg_neg (bracket4 Q a b c d), hs]
  cases inv4 a b c d <;> simp

/-- Insertion of `d` into a sorted triple. -/
private theorem brSign_step3 {m : ℕ} (Q : Fin m → Covec) {a b c d : Fin m} (hab : a < b)
    (hbc : b < c) (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d) : BrSign Q a b c d := by
  rcases lt_or_gt_of_ne hcd with hcd' | hdc
  · exact brSign_of_lt Q hab hbc hcd'
  rcases lt_or_gt_of_ne hbd with hbd' | hdb
  · exact brSign_swap34 hcd (brSign_of_lt Q hab hbd' hdc)
  rcases lt_or_gt_of_ne had with had' | hda
  · exact brSign_swap34 hcd (brSign_swap23 hbd (brSign_of_lt Q had' hdb hbc))
  · exact brSign_swap34 hcd (brSign_swap23 hbd (brSign_swap12 had (brSign_of_lt Q hda hab hbc)))

/-- Insertion of `c` into a sorted pair. -/
private theorem brSign_step2 {m : ℕ} (Q : Fin m → Covec) {a b c d : Fin m} (hab : a < b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : BrSign Q a b c d := by
  rcases lt_or_gt_of_ne hbc with hbc' | hcb
  · exact brSign_step3 Q hab hbc' had hbd hcd
  rcases lt_or_gt_of_ne hac with hac' | hca
  · exact brSign_swap23 hbc (brSign_step3 Q hac' hcb had hcd hbd)
  · exact brSign_swap23 hbc (brSign_swap12 hac (brSign_step3 Q hca hab hcd had hbd))

/-- The bracket of an ordered tuple of distinct labels is the bracket of the sorted set times
the sign of the sorting permutation, computed as the inversion parity `inv4`. -/
theorem bracket4_eq_inv4 {m : ℕ} (Q : Fin m → Covec) {a b c d : Fin m} (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    bracket4 Q a b c d = (if inv4 a b c d then -1 else 1) * bracketSet Q {a, b, c, d} := by
  rcases lt_or_gt_of_ne hab with hab' | hba
  · exact brSign_step2 Q hab' hac had hbc hbd hcd
  · exact brSign_swap12 hab (brSign_step2 Q hba hbc hbd hac had hcd)

theorem card_four {m : ℕ} {a b c d : Fin m} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : ({a, b, c, d} : Finset (Fin m)).card = 4 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcd]
  · simp [hbc, hbd]
  · simp [hab, hac, had]

/-- **Bits of ordered tuples via sorted sets** (paper: Section 3.2): under (G), for distinct labels,
`X q a b c d` is the bit of the sorted 4-subset `{a,b,c,d}` plus the inversion parity of the tuple.
This is the shape of `Spec.X` (sorted bit ⊕ inversion parity) used by the encoder side. -/
theorem GeneralPosition.X_eq_inv4 {q : Fin n → Covec} (hG : GeneralPosition q)
    {a b c d : Fin (n + 1)} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) :
    X q a b c d = (negBit (bracketSet (ext q) {a, b, c, d}) ^^ inv4 a b c d) := by
  have hS := hG _ (card_four hab hac had hbc hbd hcd)
  rw [X, bracket4_eq_inv4 _ hab hac had hbc hbd hcd]
  cases inv4 a b c d
  · simp
  · simp only [↓reduceIte, neg_one_mul, negBit_neg hS, Bool.xor_true]

section CutOrder

variable {α : Type*} [DecidableEq α]

/-- **(GP)** for a sign tournament `χ` (bits: `χ x y = 1` iff the bracket is negative) on the
ordered 4-tuple `(a,b,c,d)`: the sign bits of `[ab][cd]`, `-[ac][bd]`, `[ad][bc]` are not all
equal (paper: Section 6.1). -/
def GPAt (χ : α → α → Bool) (a b c d : α) : Prop :=
  ¬ ((χ a b ^^ χ c d) = (!(χ a c ^^ χ b d)) ∧ (!(χ a c ^^ χ b d)) = (χ a d ^^ χ b c))

/-- `χ` is a tournament on `X`: `χ y x = ¬ χ x y` for distinct `x, y ∈ X`. -/
def IsTournamentOn (χ : α → α → Bool) (X : Finset α) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → χ y x = !χ x y

/-- `χ` satisfies (GP) on every 4-subset of `X` (all orderings). -/
def SatisfiesGP (χ : α → α → Bool) (X : Finset α) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → GPAt χ a b c d

/-- The cut order of `χ` at `r`: `d(x,y) = χ(x,y) ⊕ χ(r,x) ⊕ χ(r,y)` (paper: lem:cutorder). -/
def cutOrder (χ : α → α → Bool) (r x y : α) : Bool := χ x y ^^ χ r x ^^ χ r y

/-- `d` (with `d x y = 1` meaning `x < y`) is a strict total order on `Y` (on distinct
elements: total, asymmetric, transitive). -/
def IsStrictTotalOrderOn (d : α → α → Bool) (Y : Finset α) : Prop :=
  (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → (d x y = true ∨ d y x = true)) ∧
  (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ¬ (d x y = true ∧ d y x = true)) ∧
  (∀ x ∈ Y, ∀ y ∈ Y, ∀ z ∈ Y, x ≠ y → y ≠ z → x ≠ z →
    d x y = true → d y z = true → d x z = true)

omit [DecidableEq α] in
/-- (GP) is invariant under reorientation `χ'(u,v) = χ(u,v) ⊕ t_u ⊕ t_v` (paper: proof of
lem:cutorder). -/
theorem gpAt_reorient (χ : α → α → Bool) (t : α → Bool) (a b c d : α) :
    GPAt (fun u v => χ u v ^^ t u ^^ t v) a b c d ↔ GPAt χ a b c d :=
  gp_bool_reorient (χ a b) (χ c d) (χ a c) (χ b d) (χ a d) (χ b c) (t a) (t b) (t c) (t d)

/-- **lem:cutorder**: a tournament `χ` on `X` with `|X| ≥ 4` satisfies (GP) on every 4-subset iff
its cut order at any `r ∈ X` is a strict total order on `X \ {r}`. Only `→` is used by the
reduction. -/
theorem satisfiesGP_iff_cutOrder {χ : α → α → Bool} {X : Finset α} (hχ : IsTournamentOn χ X)
    (_hX : 4 ≤ X.card) {r : α} (hr : r ∈ X) :
    SatisfiesGP χ X ↔ IsStrictTotalOrderOn (cutOrder χ r) (X.erase r) := by
  -- `|X| ≥ 4` is not needed: for `|X| < 4` both sides hold (paper: the lemma assumes it).
  constructor
  · intro hGP
    have hanti : ∀ x ∈ X.erase r, ∀ y ∈ X.erase r, x ≠ y →
        cutOrder χ r y x = !cutOrder χ r x y := by
      intro x hx y hy hxy
      rw [cutOrder, cutOrder, hχ x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy]
      cases χ x y <;> cases χ r x <;> cases χ r y <;> rfl
    refine ⟨fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_,
      fun x hx y hy z hz hxy hyz hxz h1 h2 => ?_⟩
    · rw [hanti x hx y hy hxy]; cases cutOrder χ r x y <;> simp
    · rw [hanti x hx y hy hxy]; cases cutOrder χ r x y <;> simp
    · obtain ⟨hxr, hxX⟩ := Finset.mem_erase.mp hx
      obtain ⟨hyr, hyX⟩ := Finset.mem_erase.mp hy
      obtain ⟨hzr, hzX⟩ := Finset.mem_erase.mp hz
      exact gp_bool_trans _ _ _ _ _ _
        (hGP r hr x hxX y hyX z hzX (Ne.symm hxr) (Ne.symm hyr) (Ne.symm hzr) hxy hxz hyz) h1 h2
  · rintro ⟨htot, hasym, htrans⟩
    -- reorient every `x ≠ r` so that `r` precedes everything (paper: proof of lem:cutorder)
    let t : α → Bool := fun u => if u = r then false else !χ r u
    let χ' : α → α → Bool := fun u v => χ u v ^^ t u ^^ t v
    have hr1 : ∀ x, x ≠ r → χ' r x = true := by
      intro x hxr; simp [χ', t, hxr]
    have hr2 : ∀ x ∈ X, x ≠ r → χ' x r = false := by
      intro x hx hxr; simp [χ', t, hxr, hχ r hr x hx (Ne.symm hxr)]
    have hr3 : ∀ x y, x ≠ r → y ≠ r → χ' x y = cutOrder χ r x y := by
      intro x y hxr hyr
      simp only [χ', t, cutOrder, hxr, hyr, ↓reduceIte]
      cases χ x y <;> cases χ r x <;> cases χ r y <;> rfl
    have hacyc : ∀ u ∈ X, ∀ v ∈ X, ∀ w ∈ X, u ≠ v → v ≠ w → u ≠ w →
        ¬ (χ' u v = χ' v w ∧ χ' u w ≠ χ' u v) := by
      intro u hu v hv w hw huv hvw huw
      by_cases hur : u = r
      · subst hur; rw [hr1 v (Ne.symm huv), hr1 w (Ne.symm huw)]; simp
      by_cases hvr : v = r
      · subst hvr; rw [hr2 u hu hur, hr1 w (Ne.symm hvw)]; simp
      by_cases hwr : w = r
      · subst hwr; rw [hr2 u hu hur, hr2 v hv hvr]; simp
      rw [hr3 u v hur hvr, hr3 v w hvr hwr, hr3 u w hur hwr]
      have hu' : u ∈ X.erase r := Finset.mem_erase.mpr ⟨hur, hu⟩
      have hv' : v ∈ X.erase r := Finset.mem_erase.mpr ⟨hvr, hv⟩
      have hw' : w ∈ X.erase r := Finset.mem_erase.mpr ⟨hwr, hw⟩
      rintro ⟨h1, h2⟩
      cases h : cutOrder χ r u v
      · rw [h] at h1 h2
        have hvu := (htot u hu' v hv' huv).resolve_left (by simp [h])
        have hwv := (htot v hv' w hw' hvw).resolve_left (by simp [← h1])
        have hwu := htrans w hw' v hv' u hu' (Ne.symm hvw) (Ne.symm huv) (Ne.symm huw) hwv hvu
        exact hasym u hu' w hw' huw ⟨by simpa using h2, hwu⟩
      · rw [h] at h1 h2
        exact h2 (htrans u hu' v hv' w hw' huv hvw huw h h1.symm)
    intro a ha b hb c hc d hd hab hac had hbc hbd hcd
    rw [← gpAt_reorient χ t]
    exact gp_bool_of_acyclic _ _ _ _ _ _ (hacyc a ha b hb c hc hab hbc hac)
      (hacyc a ha b hb d hd hab hbd had) (hacyc a ha c hc d hd hac hcd had)
      (hacyc b hb c hc d hd hbc hcd hbd)

end CutOrder

/-- Geometric meaning of the contraction at `{0,b}` (paper: Section 6, layer A):
`X_{0bxy} = [det(n_b,n_x,n_y) > 0]`, i.e. the bit records the orientation of the normals of
`x, y` seen from `n_b`. Unconditional. Only for documentation: the reduction obtains layer A from
`contraction_satisfiesGP` and `satisfiesGP_iff_cutOrder`, not from this lemma. -/
theorem X_zero_succ (q : Fin n → Covec) (b x y : Fin n) :
    X q 0 b.succ x.succ y.succ = decide (0 < normalDet q b x y) := by
  simp only [X, bracket4_zero_succ, negBit, Left.neg_neg_iff]

/-- The contraction `χ_{ij}(x,y) = X_{ijxy}` of a family of covectors all of whose brackets of
distinct labels are non-zero is a tournament satisfying (GP) on the other labels (paper: proof of
thm:chirotope, necessary direction: Plücker relation + three non-zero reals summing to zero).
-/
theorem contraction_satisfiesGP {m : ℕ} {Q : Fin m → Covec}
    (hQ : ∀ a b c d : Fin m, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      bracket4 Q a b c d ≠ 0)
    {i j : Fin m} (hij : i ≠ j) :
    IsTournamentOn (fun x y => negBit (bracket4 Q i j x y)) ((Finset.univ.erase i).erase j) ∧
      SatisfiesGP (fun x y => negBit (bracket4 Q i j x y)) ((Finset.univ.erase i).erase j) := by
  have hmem : ∀ x ∈ (Finset.univ.erase i).erase j, i ≠ x ∧ j ≠ x := by
    intro x hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
    exact ⟨Ne.symm hx.2, Ne.symm hx.1⟩
  have hne : ∀ x ∈ (Finset.univ.erase i).erase j, ∀ y ∈ (Finset.univ.erase i).erase j, x ≠ y →
      bracket4 Q i j x y ≠ 0 := fun x hx y hy hxy =>
    hQ i j x y hij (hmem x hx).1 (hmem y hy).1 (hmem x hx).2 (hmem y hy).2 hxy
  constructor
  · intro x hx y hy hxy
    show negBit (bracket4 Q i j y x) = !negBit (bracket4 Q i j x y)
    rw [bracket4_swap34, negBit_neg (hne x hx y hy hxy)]
  · intro a ha b hb c hc d hd hab hac had hbc hbd hcd
    have h1 := hne a ha b hb hab
    have h2 := hne c hc d hd hcd
    have h3 := hne a ha c hc hac
    have h4 := hne b hb d hd hbd
    have h5 := hne a ha d hd had
    have h6 := hne b hb c hc hbc
    simp only [GPAt]
    rw [← negBit_mul h1 h2, ← negBit_mul h3 h4, ← negBit_neg (mul_ne_zero h3 h4),
      ← negBit_mul h5 h6]
    refine not_negBit_all_eq (mul_ne_zero h1 h2) (neg_ne_zero.mpr (mul_ne_zero h3 h4))
      (mul_ne_zero h5 h6) ?_
    have := plucker_three_term Q i j a b c d
    linarith

end K12

end

end
