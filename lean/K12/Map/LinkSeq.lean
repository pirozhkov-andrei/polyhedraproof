module

public import K12.Defs.Map
public import K12.Defs.Polygon
/-!
# The link traversal of a neighbourly map

General facts about `linkPerm`, `linkSeq` and `ends` of a `NeighbourlyMap` (no geometry):
`linkSeq f` is periodic with period `n - 1`, consecutive labels are distinct and form triples
with `f`, `Ends(f, a) = {σ a, σ⁻¹ a}`, and two labels forming a triple with `f` are consecutive
in the traversal (paper: lem:adjacency, combinatorial part).
-/

@[expose] public section

noncomputable section

namespace K12

open Set

namespace NeighbourlyMap

variable {n : ℕ} (T : NeighbourlyMap n)

/-! ### The link traversal -/

theorem setOf_ne_eq (f : Fin n) : ({x | x ≠ f} : Set (Fin n)) = ↑(Finset.univ.erase f) := by
  ext x; simp

theorem card_erase (f : Fin n) : (Finset.univ.erase f).card = n - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

theorem linkPerm_ne {f a : Fin n} (ha : a ≠ f) : T.linkPerm f a ≠ f :=
  (T.linkPerm_isCycleOn f).1.mapsTo ha

theorem linkPerm_self (f : Fin n) : T.linkPerm f f = f := by
  by_contra h
  obtain ⟨x, hx, hxy⟩ := (T.linkPerm_isCycleOn f).1.surjOn (show T.linkPerm f f ≠ f from h)
  exact hx ((T.linkPerm f).injective hxy)

theorem linkPerm_inv_ne {f a : Fin n} (ha : a ≠ f) : (T.linkPerm f)⁻¹ a ≠ f := by
  intro h
  apply ha
  rw [Equiv.Perm.inv_eq_iff_eq, linkPerm_self] at h
  exact h

theorem linkPerm_apply_apply_ne {f a : Fin n} (ha : a ≠ f) :
    T.linkPerm f (T.linkPerm f a) ≠ a :=
  apply_apply_ne_of_isCycleOn T.four_le (T.linkPerm_isCycleOn f) ha

theorem linkPerm_apply_ne {f a : Fin n} (ha : a ≠ f) : T.linkPerm f a ≠ a := by
  intro h
  apply T.linkPerm_apply_apply_ne ha
  rw [h, h]

theorem linkPerm_inv_ne_apply {f a : Fin n} (ha : a ≠ f) :
    (T.linkPerm f)⁻¹ a ≠ T.linkPerm f a := by
  intro h
  apply T.linkPerm_apply_apply_ne (T.linkPerm_inv_ne ha)
  rw [show T.linkPerm f ((T.linkPerm f)⁻¹ a) = a by simp]
  exact h.symm

theorem mem_triples_linkPerm {f a : Fin n} (ha : a ≠ f) : {f, a, T.linkPerm f a} ∈ T.triples :=
  (T.mem_triples_iff_linkPerm f a _ ha (T.linkPerm_ne ha)).mpr (Or.inl rfl)

theorem notMem_triples_of_card {t : Finset (Fin n)} (h : t.card ≤ 2) : t ∉ T.triples := by
  intro ht
  have := T.card_eq_three t ht
  omega

theorem coe_ends {f a : Fin n} (ha : a ≠ f) :
    (T.ends f a : Set (Fin n)) = {T.linkPerm f a, (T.linkPerm f)⁻¹ a} := by
  ext k
  simp only [ends, Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq,
    mem_insert_iff, mem_singleton_iff]
  by_cases hkf : k = f
  · subst hkf
    refine ⟨fun h => absurd h (T.notMem_triples_of_card ?_), fun h => ?_⟩
    · rw [show ({k, a, k} : Finset (Fin n)) = {k, a} by ext; simp; tauto]
      exact (Finset.card_le_two)
    · rcases h with h | h
      · exact absurd h.symm (T.linkPerm_ne ha)
      · exact absurd h.symm (T.linkPerm_inv_ne ha)
  · rw [T.mem_triples_iff_linkPerm f a k ha hkf, Equiv.Perm.eq_inv_iff_eq]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h

theorem linkSeq_ne (f : Fin n) (k : ℕ) : T.linkSeq f k ≠ f := by
  induction k with
  | zero => simpa [linkSeq] using T.linkStart_ne f
  | succ k ih =>
    simp only [linkSeq, pow_succ', Equiv.Perm.mul_apply] at ih ⊢
    exact T.linkPerm_ne ih

theorem linkSeq_succ (f : Fin n) (k : ℕ) :
    T.linkSeq f (k + 1) = T.linkPerm f (T.linkSeq f k) := by
  simp only [linkSeq, pow_succ', Equiv.Perm.mul_apply]

theorem linkSeq_add_period (f : Fin n) (k : ℕ) : T.linkSeq f (k + (n - 1)) = T.linkSeq f k := by
  have hc := T.linkPerm_isCycleOn f
  rw [setOf_ne_eq] at hc
  have hmem : T.linkSeq f k ∈ Finset.univ.erase f := by simpa using T.linkSeq_ne f k
  have := (hc.pow_apply_eq hmem (n := n - 1)).mpr (by rw [card_erase])
  simp only [linkSeq] at this ⊢
  rw [add_comm, pow_add, Equiv.Perm.mul_apply, this]

theorem linkSeq_mod (f : Fin n) (k : ℕ) : T.linkSeq f (k % (n - 1)) = T.linkSeq f k := by
  conv_rhs => rw [← Nat.mod_add_div k (n - 1)]
  induction k / (n - 1) with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ, ← add_assoc, linkSeq_add_period, ih]

theorem linkSeq_finRotate (f : Fin n) (j : Fin (n - 1)) :
    T.linkSeq f (finRotate (n - 1) j : ℕ) = T.linkPerm f (T.linkSeq f j) := by
  have : NeZero (n - 1) := ⟨by have := T.four_le; omega⟩
  rw [← linkSeq_succ, ← T.linkSeq_mod f ((j : ℕ) + 1), finRotate_apply, Fin.val_add]
  congr 1
  rw [Fin.val_one', Nat.add_mod_mod]

theorem linkSeq_prevIdx (f : Fin n) (j : Fin (n - 1)) :
    T.linkSeq f (prevIdx j : ℕ) = (T.linkPerm f)⁻¹ (T.linkSeq f j) := by
  rw [Equiv.Perm.eq_inv_iff_eq, ← linkSeq_finRotate, show finRotate (n - 1) (prevIdx j) = j from
    (finRotate (n - 1)).apply_symm_apply j]

theorem exists_linkSeq_eq {f a : Fin n} (ha : a ≠ f) : ∃ j : Fin (n - 1), T.linkSeq f j = a := by
  have hc := T.linkPerm_isCycleOn f
  rw [setOf_ne_eq] at hc
  obtain ⟨k, hk, hka⟩ := hc.exists_pow_eq (a := T.linkStart f) (b := a)
    (by simpa using T.linkStart_ne f) (by simpa using ha)
  rw [card_erase] at hk
  exact ⟨⟨k, hk⟩, hka⟩

theorem ne_of_mem_triples {f a b : Fin n} (h : {f, a, b} ∈ T.triples) : a ≠ f ∧ b ≠ f := by
  have h3 := T.card_eq_three _ h
  constructor
  · rintro rfl
    have : ({a, a, b} : Finset (Fin n)).card ≤ 2 := by
      rw [Finset.insert_eq_of_mem (by simp)]; exact Finset.card_le_two
    omega
  · rintro rfl
    have : ({b, a, b} : Finset (Fin n)).card ≤ 2 := by
      rw [show ({b, a, b} : Finset (Fin n)) = {b, a} by ext; simp; tauto]
      exact Finset.card_le_two
    omega

/-- Two labels forming a triple with `f` are consecutive in the link traversal of `f`
(paper: lem:adjacency). -/
theorem exists_linkSeq_of_mem_triples {f g h : Fin n} (hfgh : {f, g, h} ∈ T.triples) :
    ∃ m : Fin (n - 1),
      (g = T.linkSeq f ((m : ℕ) + 1) ∧ h = T.linkSeq f m) ∨
        (g = T.linkSeq f m ∧ h = T.linkSeq f ((m : ℕ) + 1)) := by
  obtain ⟨hg, hh⟩ := T.ne_of_mem_triples hfgh
  rcases (T.mem_triples_iff_linkPerm f g h hg hh).mp hfgh with hgh | hhg
  · obtain ⟨m, rfl⟩ := T.exists_linkSeq_eq hg
    exact ⟨m, Or.inr ⟨rfl, by rw [linkSeq_succ, hgh]⟩⟩
  · obtain ⟨m, rfl⟩ := T.exists_linkSeq_eq hh
    exact ⟨m, Or.inl ⟨by rw [linkSeq_succ, hhg], rfl⟩⟩

end NeighbourlyMap

end K12

end

end
