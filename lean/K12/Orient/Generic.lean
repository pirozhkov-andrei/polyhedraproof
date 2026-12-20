module

public import K12.Orient.Basic
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.CompleteMetrizable
/-!
# Orientability, Lemma 2: generic directions

(a) An open nonempty set of `ℝ³` has a point outside finitely many proper subspaces
(`exists_avoid`; the complement of a proper subspace is open and dense).
(b) Avoiding the spans `span{P - y, P' - y}` of the polygon edges `[P, P']` makes the line
`y + ℝ e` miss the skeleton (`lineGood_of_avoid`).
(c) Line-goodness is open in the base point (`LineGood.eventually`).
Plus elementary facts about the chamber of a generic direction (Lemma 2 of the outline in
`K12/Steps/Orientability.lean`).
-/

@[expose] public section

noncomputable section

namespace K12

open Filter Topology Matrix
open scoped Pointwise

namespace Orient

variable {n : ℕ} {T : NeighbourlyMap n} {q : Fin n → Covec}

/-! ### (a) Avoiding finitely many proper subspaces -/

theorem dense_compl_submodule {V : Submodule ℝ Pt} (hV : V ≠ ⊤) : Dense ((V : Set Pt)ᶜ) := by
  rw [← interior_eq_empty_iff_dense_compl]
  by_contra hne
  exact hV (Submodule.eq_top_of_nonempty_interior' V (Set.ne_empty_iff_nonempty.mp hne))

/-- **Lemma 2(a).** -/
theorem exists_avoid {U : Set Pt} (hU : IsOpen U) (hne : U.Nonempty)
    (S : Finset (Submodule ℝ Pt)) (hS : ∀ V ∈ S, V ≠ ⊤) : ∃ e ∈ U, ∀ V ∈ S, e ∉ V := by
  have hd : Dense (⋂ V ∈ (S : Set (Submodule ℝ Pt)), ((V : Set Pt)ᶜ)) :=
    dense_biInter_of_isOpen (fun V _ => (Submodule.isClosed_of_finiteDimensional V).isOpen_compl)
      S.countable_toSet (fun V hV => dense_compl_submodule (hS V hV))
  obtain ⟨e, he, heS⟩ := hd.inter_open_nonempty U hU hne
  refine ⟨e, he, fun V hV heV => ?_⟩
  have := Set.mem_iInter₂.mp heS V hV
  exact this heV

/-- A span of two vectors is a proper subspace of `ℝ³`. -/
theorem span_pair_ne_top (u v : Pt) : Submodule.span ℝ ({u, v} : Set Pt) ≠ ⊤ := by
  intro h
  have h1 := finrank_range_le_card (R := ℝ) ![u, v]
  have hr : Set.range ![u, v] = ({u, v} : Set Pt) := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
  rw [hr, Set.finrank, h, finrank_top, finrank_euclideanSpace_fin, Fintype.card_fin] at h1
  omega

theorem span_singleton_ne_top (u : Pt) : Submodule.span ℝ ({u} : Set Pt) ≠ ⊤ := by
  intro h
  apply span_pair_ne_top u u
  rw [Set.pair_eq_singleton]
  exact h

theorem mem_span_pair_of_eq {u v e : Pt} {a b s : ℝ} (hs : s ≠ 0) (h : s • e = a • u + b • v) :
    e ∈ Submodule.span ℝ ({u, v} : Set Pt) := by
  have he : e = s⁻¹ • (a • u + b • v) := by rw [← h, smul_smul, inv_mul_cancel₀ hs, one_smul]
  rw [he]
  refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
    (Submodule.smul_mem _ _ ?_))
  · exact Submodule.subset_span (by simp)
  · exact Submodule.subset_span (by simp)

/-- The kernel `{e | n · e = 0}` of a non-zero normal. -/
def kerN (N : Fin 3 → ℝ) : Submodule ℝ Pt where
  carrier := {e | N ⬝ᵥ WithLp.ofLp e = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, WithLp.ofLp_add, dotProduct_add] at ha hb ⊢; rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul] at hx ⊢
    rw [hx, mul_zero]

theorem mem_kerN {N : Fin 3 → ℝ} {e : Pt} : e ∈ kerN N ↔ N ⬝ᵥ WithLp.ofLp e = 0 := Iff.rfl

theorem kerN_ne_top {N : Fin 3 → ℝ} (hN : N ≠ 0) : kerN N ≠ ⊤ := by
  intro h
  have : WithLp.toLp 2 N ∈ kerN N := by rw [h]; trivial
  rw [mem_kerN] at this
  exact (Stable.dotProduct_self_pos hN).ne' this

/-! ### (b) Line-good directions -/

variable (T) (q) in
/-- The spans `span{P - y, P' - y}` of all polygon edges `[P, P']`. -/
def lineSubspaces (y : Pt) : Finset (Submodule ℝ Pt) :=
  Finset.univ.image fun gi : Fin n × Fin (n - 1) =>
    Submodule.span ℝ ({T.facePolygon q gi.1 gi.2 - y, T.facePolygon q gi.1 (nextIdx gi.2) - y} :
      Set Pt)

theorem lineSubspaces_ne_top (y : Pt) : ∀ V ∈ lineSubspaces T q y, V ≠ ⊤ := by
  intro V hV
  obtain ⟨gi, -, rfl⟩ := Finset.mem_image.mp hV
  exact span_pair_ne_top _ _

/-- **Lemma 2(b).** -/
theorem lineGood_of_avoid {y e : Pt} (hy : y ∉ skeleton T q)
    (he : ∀ V ∈ lineSubspaces T q y, e ∉ V) : LineGood T q y e := by
  intro s hs
  obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hs
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hg
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hs
    exact hy hs
  rw [Polygon.edgeSet, affineSegment_eq_segment] at hi
  obtain ⟨a, b, -, -, hab, heq⟩ := hi
  apply he _ (Finset.mem_image.mpr ⟨(g, i), Finset.mem_univ _, rfl⟩)
  refine mem_span_pair_of_eq (a := a) (b := b) hs0 ?_
  have hy' : y = (a + b) • y := by rw [hab, one_smul]
  have : s • e = a • T.facePolygon q g i + b • T.facePolygon q g (nextIdx i) - y := by
    simp only [nextIdx]; rw [heq]; abel
  rw [this, smul_sub, smul_sub]
  conv_lhs => rw [hy', add_smul]
  abel

/-- Line-good directions exist in every open nonempty set, also avoiding further proper
subspaces. -/
theorem exists_lineGood {y : Pt} (hy : y ∉ skeleton T q) {U : Set Pt} (hU : IsOpen U)
    (hne : U.Nonempty) (S : Finset (Submodule ℝ Pt)) (hS : ∀ V ∈ S, V ≠ ⊤) :
    ∃ e ∈ U, LineGood T q y e ∧ ∀ V ∈ S, e ∉ V := by
  classical
  obtain ⟨e, heU, he⟩ := exists_avoid hU hne (S ∪ lineSubspaces T q y) (by
    intro V hV
    rcases Finset.mem_union.mp hV with hV | hV
    · exact hS V hV
    · exact lineSubspaces_ne_top y V hV)
  exact ⟨e, heU, lineGood_of_avoid hy fun V hV => he V (Finset.mem_union_right _ hV),
    fun V hV => he V (Finset.mem_union_left _ hV)⟩

theorem LineGood.neg {y e : Pt} (he : LineGood T q y e) : LineGood T q y (-e) := by
  intro s hs
  apply he (-s)
  rwa [neg_smul, ← smul_neg]

theorem LineGood.notMem {y e : Pt} (he : LineGood T q y e) : y ∉ skeleton T q := by
  have := he 0
  rwa [zero_smul, add_zero] at this

/-- A point of the line is line-good with the same direction. -/
theorem LineGood.add_smul {y e : Pt} (he : LineGood T q y e) (t : ℝ) :
    LineGood T q (y + t • e) e := by
  intro s hs
  apply he (t + s)
  rwa [_root_.add_smul, ← add_assoc]

/-- **Lemma 2(c).** Line-goodness is open in the base point. -/
theorem LineGood.eventually {y e : Pt} (he : LineGood T q y e) :
    ∀ᶠ y' in 𝓝 y, LineGood T q y' e := by
  set B : Set Pt := skeleton T q + (Submodule.span ℝ ({e} : Set Pt) : Set Pt)
  have hB : IsClosed B :=
    (Submodule.isClosed_of_finiteDimensional _).add_left_of_isCompact skeleton_isCompact
  have hmem : ∀ y', LineGood T q y' e ↔ y' ∉ B := by
    intro y'
    constructor
    · rintro hg ⟨k, hk, v, hv, rfl⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
      apply hg (-a)
      rwa [neg_smul, add_neg_cancel_right]
    · intro hy' s hs
      apply hy'
      refine ⟨_, hs, (-s) • e, Submodule.smul_mem _ _ (Submodule.subset_span rfl), ?_⟩
      simp
  have hy : y ∉ B := (hmem y).mp he
  filter_upwards [hB.isOpen_compl.mem_nhds hy] with y' hy'
  exact (hmem y').mpr hy'

/-! ### The chamber -/

theorem chamber_isOpen (e₀ : Pt) : IsOpen (chamber q e₀) := by
  have : chamber q e₀ = ⋂ g, {e : Pt | 0 < (normal (q g) ⬝ᵥ WithLp.ofLp e) *
      (normal (q g) ⬝ᵥ WithLp.ofLp e₀)} := by
    ext e; simp [chamber]
  rw [this]
  refine isOpen_iInter_of_finite fun g => isOpen_lt continuous_const ?_
  simp only [dotProduct]
  fun_prop

theorem mem_chamber_self {e₀ : Pt} (he₀ : ∀ g, normal (q g) ⬝ᵥ WithLp.ofLp e₀ ≠ 0) :
    e₀ ∈ chamber q e₀ :=
  fun g => mul_self_pos.mpr (he₀ g)

theorem dot_ne_of_mem_chamber {e₀ e : Pt} (he : e ∈ chamber q e₀) (g : Fin n) :
    normal (q g) ⬝ᵥ WithLp.ofLp e ≠ 0 := by
  intro h0
  have := he g
  rw [h0, zero_mul] at this
  exact lt_irrefl _ this

theorem mul_pos_of_mem_chamber {e₀ e e' : Pt} (he : e ∈ chamber q e₀) (he' : e' ∈ chamber q e₀)
    (g : Fin n) :
    0 < (normal (q g) ⬝ᵥ WithLp.ofLp e) * (normal (q g) ⬝ᵥ WithLp.ofLp e') := by
  have h1 := he g
  have h2 := he' g
  set a := normal (q g) ⬝ᵥ WithLp.ofLp e
  set b := normal (q g) ⬝ᵥ WithLp.ofLp e'
  set c := normal (q g) ⬝ᵥ WithLp.ofLp e₀
  have hc : 0 < c * c := by
    rcases lt_trichotomy c 0 with h | h | h
    · nlinarith
    · rw [h, mul_zero] at h1; exact absurd h1 (lt_irrefl 0)
    · nlinarith
  have : 0 < (a * b) * (c * c) := by nlinarith
  exact pos_of_mul_pos_left this hc.le

theorem ne_zero_of_mem_chamber [NeZero n] {e₀ e : Pt} (he : e ∈ chamber q e₀) : e ≠ 0 := by
  rintro rfl
  exact dot_ne_of_mem_chamber he 0 (by simp)

end Orient

end K12

end

end
