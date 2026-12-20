module

public import K12.Defs.Map
public import K12.Map.LinkSeq

/-!
# General lemmas on links and relabelling

Small facts about `NeighbourlyMap.linkPerm`, `linkSeq`, `ends` and `relabel`, kept in their own
file.
-/

@[expose] public section

noncomputable section

namespace K12

namespace NeighbourlyMap

variable {n : ℕ} (T : NeighbourlyMap n)

/-! ### The link traversal is periodic (the other link lemmas: `K12/Map/LinkSeq.lean`) -/

theorem linkPerm_pow_card (f : Fin n) : T.linkPerm f ^ (n - 1) = 1 := by
  have hσ := T.linkPerm_isCycleOn f
  rw [setOf_ne_eq_coe] at hσ
  ext x
  rw [Equiv.Perm.one_apply]
  by_cases hx : x = f
  · subst hx
    have : ∀ k : ℕ, (T.linkPerm x ^ k) x = x := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, T.linkPerm_self]
    rw [this]
  · rw [(hσ.pow_apply_eq (by simpa using hx)).mpr (by simp)]

/-! ### Relabelling and the link traversal -/

theorem mem_relabel_iff (π : Equiv.Perm (Fin n)) (a b c : Fin n) :
    {a, b, c} ∈ (T.relabel π).triples ↔ {π.symm a, π.symm b, π.symm c} ∈ T.triples := by
  rw [relabel_triples, mem_map_symm_iff]
  simp [Finset.map_insert, Finset.map_singleton]

/-- If two permutations agree off `f` and one of them maps the labels other than `f` to
themselves, their iterates agree at every label other than `f`. -/
theorem pow_apply_eq_of_eqOn {f : Fin n} {σ τ : Equiv.Perm (Fin n)}
    (hσ : ∀ x, x ≠ f → σ x ≠ f) (h : ∀ x, x ≠ f → τ x = σ x) {s : Fin n} (hs : s ≠ f) :
    ∀ m : ℕ, (τ ^ m) s = (σ ^ m) s ∧ (σ ^ m) s ≠ f := by
  intro m
  induction m with
  | zero => exact ⟨rfl, hs⟩
  | succ m ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih.1]
    exact ⟨h _ ih.2, hσ _ ih.2⟩


theorem relabel_ends (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    (T.relabel π).ends i j = (T.ends (π.symm i) (π.symm j)).map π.toEmbedding := by
  ext k
  simp only [ends, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
    T.mem_relabel_iff]

theorem relabel_relabel (π ρ : Equiv.Perm (Fin n)) :
    (T.relabel π).relabel ρ = T.relabel (ρ * π) := by
  apply NeighbourlyMap.ext'
  simp only [relabel_triples, Finset.image_image]
  congr 1
  funext s
  simp [Function.comp_def, Finset.map_map]
  rfl

theorem relabel_one : T.relabel 1 = T := by
  apply NeighbourlyMap.ext'
  simp only [relabel_triples]
  ext s
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨s', hs', rfl⟩
    convert hs'
    ext x; simp [Equiv.Perm.one_def]
  · intro hs
    exact ⟨s, hs, by ext x; simp [Equiv.Perm.one_def]⟩

end NeighbourlyMap

end K12

end

end
