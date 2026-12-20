module

public import K12.Bridge.PolygonFacts
public import K12.Defs.Realization
public import K12.Map.LinkSeq
/-!
# General facts on the link traversal of a neighbourly map

For any `T : NeighbourlyMap n`: `linkSeq` steps by `linkPerm`, avoids `f` and is injective on
`n - 1` consecutive steps; `Ends(f,x) = {σ_f x, σ_f⁻¹ x}` for `x ≠ f`.
`linkSeq_succ`, `linkSeq_ne`, `linkPerm_inv_ne`, `linkSeq_mod` and the period `n - 1`
(`linkSeq_add_period`) are in `K12.Map.LinkSeq`.
-/

@[expose] public section

noncomputable section

namespace K12

open Polygon Set

namespace NeighbourlyMap

variable {n : ℕ} (T : NeighbourlyMap n)

theorem linkPerm_pow_card_apply (f : Fin n) {x : Fin n} (hx : x ≠ f) :
    (T.linkPerm f ^ (n - 1)) x = x := by
  have hc := T.linkPerm_isCycleOn f
  rw [setOf_ne_eq_coe] at hc
  have := hc.pow_card_apply (a := x) (by simpa using hx)
  rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this

/-- `Ends(f,x)` is the pair of link neighbours of `x` (paper: def:map). -/
theorem ends_eq {f x : Fin n} (hx : x ≠ f) :
    T.ends f x = {T.linkPerm f x, (T.linkPerm f)⁻¹ x} := by
  have hσ := T.linkPerm_isCycleOn f
  have h1 : T.linkPerm f x ≠ f := hσ.1.mapsTo hx
  have h2 : (T.linkPerm f)⁻¹ x ≠ f := T.linkPerm_inv_ne hx
  have hfix : T.linkPerm f x ≠ x := fun e =>
    apply_apply_ne_of_isCycleOn T.four_le hσ hx (by rw [e, e])
  have notmem : ∀ a b c : Fin n, ¬ (a ≠ b ∧ a ≠ c ∧ b ≠ c) → {a, b, c} ∉ T.triples :=
    fun a b c h hm => h (Bridge.card_triple_eq_three.mp (T.card_eq_three _ hm))
  ext k
  simp only [ends, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases hkf : k = f
  · subst hkf
    simp only [notmem k x k (by tauto), false_iff, not_or]
    exact ⟨Ne.symm h1, Ne.symm h2⟩
  by_cases hkx : k = x
  · subst hkx
    simp only [notmem f k k (by tauto), false_iff, not_or]
    refine ⟨Ne.symm hfix, fun e => hfix ?_⟩
    conv_lhs => rw [e]
    simp
  rw [T.mem_triples_iff_linkPerm f x k hx hkf, eq_comm (a := k), Equiv.Perm.eq_inv_iff_eq]

/-- The traversal visits `n - 1` distinct labels in `n - 1` consecutive steps. -/
theorem linkSeq_add_injective (f : Fin n) (c : ℕ) :
    Function.Injective (fun m : Fin (n - 1) => T.linkSeq f (m + c)) := by
  intro a b h
  have hc := T.linkPerm_isCycleOn f
  rw [setOf_ne_eq_coe] at hc
  have h' := (hc.pow_apply_eq_pow_apply (a := T.linkStart f) (by simpa using T.linkStart_ne f)).mp h
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h'
  have h'' := Nat.ModEq.add_right_cancel' c h'
  unfold Nat.ModEq at h''
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h''
  exact Fin.ext h''

end NeighbourlyMap

end K12

end

end
