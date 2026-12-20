module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
/-!
# Ambient space, covectors, planes and brackets

Transcription of the notation of `paper/faces12-en.tex`, Section 3.2 (before def:realization)
and hyp:G.

* Points of space are `Pt := EuclideanSpace ℝ (Fin 3)`.
* A plane is written as its covector `q = (a,b,c,d) : Covec := Fin 4 → ℝ`,
  `h = {x | q · (x,1) = 0}`, with normal `n(q) = (a,b,c)`.
* The plane at infinity is `q0 = (0,0,0,1)`.
* For a family `Q : Fin m → Covec` and four labels, the bracket is the `4×4` determinant with
  the covectors as rows (`bracket4`, ordered tuple); for a 4-subset `S` the rows are taken in
  increasing order of the labels (`bracketSet`).
* `ext q : Fin (n+1) → Covec` adjoins `q0` as label `0` to the faces `q : Fin n → Covec`;
  face `i : Fin n` has label `i.succ` (so for `n = 12` the paper's face `i+1` is `q i`).

Vertices `P_{ijk}` are defined by Cramer's rule (`vertexPt`); `vertexPt_mem_plane` and
`eq_vertexPt_of_mem_plane` show that, when the three normals are independent, `vertexPt q i j k`
is the unique common point of the three planes.
-/

@[expose] public section

noncomputable section

namespace K12

open Matrix

/-- Points of `ℝ³`. -/
abbrev Pt := EuclideanSpace ℝ (Fin 3)

/-- Covectors `q = (a,b,c,d)` of affine planes `a x + b y + c z + d = 0`. -/
abbrev Covec := Fin 4 → ℝ

/-- The normal `n(q) = (a,b,c)` of a covector `q = (a,b,c,d)` (paper: Section 3.2). -/
def normal (q : Covec) : Fin 3 → ℝ := ![q 0, q 1, q 2]

/-- The affine form `h_q(x) = q · (x,1) = n(q) · x + d` (paper: Section 3.2, Section 5). -/
noncomputable def Covec.eval (q : Covec) (x : Pt) : ℝ := normal q ⬝ᵥ WithLp.ofLp x + q 3

theorem Covec.eval_smul_vsub_vadd (q : Covec) (c : ℝ) (x y z : Pt) :
    q.eval (c • (x -ᵥ y) +ᵥ z) = c * (q.eval x - q.eval y) + q.eval z := by
  simp only [Covec.eval, vsub_eq_sub, vadd_eq_add, WithLp.ofLp_add, WithLp.ofLp_smul,
    WithLp.ofLp_sub, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
  ring

/-- The plane `{x | q · (x,1) = 0}` of a covector (paper: Section 3.2). It is a genuine plane
when `normal q ≠ 0`; for `normal q = 0` it is empty or all of space. -/
noncomputable def plane (q : Covec) : AffineSubspace ℝ Pt where
  carrier := {x | q.eval x = 0}
  smul_vsub_vadd_mem' c x y z hx hy hz := by
    simp only [Set.mem_ofPred_eq] at hx hy hz ⊢
    rw [Covec.eval_smul_vsub_vadd, hx, hy, hz]; ring

@[simp] theorem mem_plane {q : Covec} {x : Pt} : x ∈ plane q ↔ q.eval x = 0 := Iff.rfl

/-- The covector of the plane at infinity, `q0 = (0,0,0,1)` (paper: Section 3.2). -/
def q0 : Covec := ![0, 0, 0, 1]

/-- The extended family `(q0, q_1, …, q_n)`: label `0` is the plane at infinity and label
`i.succ` is the face `i` (paper: Section 3.2, "adjoin the plane at infinity"). -/
def ext {n : ℕ} (q : Fin n → Covec) : Fin (n + 1) → Covec := Fin.cons q0 q

@[simp] theorem ext_zero {n : ℕ} (q : Fin n → Covec) : ext q 0 = q0 := rfl
@[simp] theorem ext_succ {n : ℕ} (q : Fin n → Covec) (i : Fin n) : ext q i.succ = q i := rfl

/-- The bracket of an ordered 4-tuple of labels: the determinant with rows `Q a, Q b, Q c, Q d`
(paper: Section 3.2; for an ordered tuple the bracket changes sign with the parity of the
permutation). -/
noncomputable def bracket4 {m : ℕ} (Q : Fin m → Covec) (a b c d : Fin m) : ℝ :=
  (Matrix.of ![Q a, Q b, Q c, Q d]).det

/-- The bracket `[S]` of a 4-subset `S`: the determinant with rows `Q s`, `s ∈ S`, in increasing
order of the labels (paper: Section 3.2). Defined as `0` when `S` is not a 4-subset. -/
noncomputable def bracketSet {m : ℕ} (Q : Fin m → Covec) (S : Finset (Fin m)) : ℝ :=
  if h : S.card = 4 then (Matrix.of fun r => Q (S.orderEmbOfFin h r)).det else 0

/-- The negativity bit of a real number: `X_S = [ [S] < 0 ]` (paper: Section 5). -/
noncomputable def negBit (r : ℝ) : Bool := decide (r < 0)

/-- **Hypothesis (G)** (paper: hyp:G): every bracket of the `n+1` covectors `q0, q_1, …, q_n`
is non-zero. -/
def GeneralPosition {n : ℕ} (q : Fin n → Covec) : Prop :=
  ∀ S : Finset (Fin (n + 1)), S.card = 4 → bracketSet (ext q) S ≠ 0

/-- The `3×3` matrix whose rows are the normals of `q i, q j, q k`. -/
def normalMatrix {n : ℕ} (q : Fin n → Covec) (i j k : Fin n) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![normal (q i), normal (q j), normal (q k)]

/-- `det(n_i, n_j, n_k)` (paper: lem:cofactor, `D_{ijk}` in thm:order). -/
noncomputable def normalDet {n : ℕ} (q : Fin n → Covec) (i j k : Fin n) : ℝ :=
  (normalMatrix q i j k).det

/-- The vertex `P_{ijk} = h_i ∩ h_j ∩ h_k` by Cramer's rule: the solution `x` of
`n_u · x = -d_u` for `u = i, j, k` (paper: Section 3.2). Meaningful when the three normals are
independent (`vertexPt_mem_plane`, `eq_vertexPt_of_mem_plane`); otherwise it is `0`. -/
noncomputable def vertexPt {n : ℕ} (q : Fin n → Covec) (i j k : Fin n) : Pt :=
  WithLp.toLp 2 ((normalMatrix q i j k)⁻¹ *ᵥ ![-(q i 3), -(q j 3), -(q k 3)])

/-- The direction `d_{ij} = n_i × n_j` of the line `L_{ij}` (paper: Section 5.2). -/
def lineDir {n : ℕ} (q : Fin n → Covec) (i j : Fin n) : Fin 3 → ℝ :=
  normal (q i) ⨯₃ normal (q j)

/-! ### Basic facts about `vertexPt` (proved here; they pin down the meaning of the definition) -/

theorem normalMatrix_mulVec {n : ℕ} (q : Fin n → Covec) (i j k : Fin n) (x : Fin 3 → ℝ) :
    normalMatrix q i j k *ᵥ x = ![normal (q i) ⬝ᵥ x, normal (q j) ⬝ᵥ x, normal (q k) ⬝ᵥ x] := by
  ext r; fin_cases r <;> rfl

/-- When the three normals are independent, `P_{ijk}` lies on the three planes. -/
theorem vertexPt_mem_plane {n : ℕ} {q : Fin n → Covec} {i j k : Fin n}
    (h : normalDet q i j k ≠ 0) :
    vertexPt q i j k ∈ plane (q i) ∧ vertexPt q i j k ∈ plane (q j) ∧
      vertexPt q i j k ∈ plane (q k) := by
  have hu : IsUnit (normalMatrix q i j k).det := isUnit_iff_ne_zero.mpr h
  have key : normalMatrix q i j k *ᵥ WithLp.ofLp (vertexPt q i j k) =
      ![-(q i 3), -(q j 3), -(q k 3)] := by
    simp only [vertexPt, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  rw [normalMatrix_mulVec] at key
  have h0 := congrFun key 0
  have h1 := congrFun key 1
  have h2 := congrFun key 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mem_plane, Covec.eval] <;> linarith

/-- When the three normals are independent, `P_{ijk}` is the only common point of the planes. -/
theorem eq_vertexPt_of_mem_plane {n : ℕ} {q : Fin n → Covec} {i j k : Fin n}
    (h : normalDet q i j k ≠ 0) {x : Pt} (hi : x ∈ plane (q i)) (hj : x ∈ plane (q j))
    (hk : x ∈ plane (q k)) : x = vertexPt q i j k := by
  have hu : IsUnit (normalMatrix q i j k).det := isUnit_iff_ne_zero.mpr h
  simp only [mem_plane, Covec.eval] at hi hj hk
  have key : normalMatrix q i j k *ᵥ WithLp.ofLp x = ![-(q i 3), -(q j 3), -(q k 3)] := by
    rw [normalMatrix_mulVec]
    ext r; fin_cases r <;> simp <;> linarith
  apply_fun WithLp.ofLp using WithLp.ofLp_injective 2
  simp only [vertexPt, ← key, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]

theorem normalDet_swap12 {n : ℕ} (q : Fin n → Covec) (i j k : Fin n) :
    normalDet q j i k = - normalDet q i j k := by
  simp [normalDet, normalMatrix, Matrix.det_fin_three]
  ring

theorem normalDet_swap23 {n : ℕ} (q : Fin n → Covec) (i j k : Fin n) :
    normalDet q i k j = - normalDet q i j k := by
  simp [normalDet, normalMatrix, Matrix.det_fin_three]
  ring

theorem vertexPt_of_normalDet_eq_zero {n : ℕ} {q : Fin n → Covec} {i j k : Fin n}
    (h : normalDet q i j k = 0) : vertexPt q i j k = 0 := by
  have hu : ¬ IsUnit (normalMatrix q i j k).det := by
    rw [isUnit_iff_ne_zero, not_not]; exact h
  simp [vertexPt, Matrix.nonsing_inv_apply_not_isUnit _ hu]

/-- `P_{ijk}` does not depend on the order of `i, j` (it is `h_i ∩ h_j ∩ h_k`). -/
theorem vertexPt_swap12 {n : ℕ} (q : Fin n → Covec) (i j k : Fin n) :
    vertexPt q j i k = vertexPt q i j k := by
  by_cases h : normalDet q i j k = 0
  · rw [vertexPt_of_normalDet_eq_zero h, vertexPt_of_normalDet_eq_zero (by
      rw [normalDet_swap12, h, neg_zero])]
  · have h' : normalDet q j i k ≠ 0 := by rw [normalDet_swap12]; exact neg_ne_zero.mpr h
    obtain ⟨h1, h2, h3⟩ := vertexPt_mem_plane h'
    exact eq_vertexPt_of_mem_plane h h2 h1 h3

/-- `P_{ijk}` does not depend on the order of `j, k`. -/
theorem vertexPt_swap23 {n : ℕ} (q : Fin n → Covec) (i j k : Fin n) :
    vertexPt q i k j = vertexPt q i j k := by
  by_cases h : normalDet q i j k = 0
  · rw [vertexPt_of_normalDet_eq_zero h, vertexPt_of_normalDet_eq_zero (by
      rw [normalDet_swap23, h, neg_zero])]
  · have h' : normalDet q i k j ≠ 0 := by rw [normalDet_swap23]; exact neg_ne_zero.mpr h
    obtain ⟨h1, h2, h3⟩ := vertexPt_mem_plane h'
    exact eq_vertexPt_of_mem_plane h h1 h3 h2

end K12


end

end
