module

public import K12.Map.LinkSeq
/-!
# Orientability, Lemma 1: orientability from a two-colouring of the faces (pure combinatorics)

If there is `ε : Fin n → Bool` such that for all `f ≠ a` the "heads" of the edge `E(f,a)` agree,
`σ_f a = σ_a f`, exactly when `ε f ≠ ε a`, then the map is orientable: reverse the link traversal
of the faces with `ε f = true`; then `O a b c :⟺ a ≠ b ∧ σ'_a b = c` is an orientation
(Lemma 1 of the outline in `K12/Steps/Orientability.lean`).
-/

@[expose] public section

noncomputable section

namespace K12

namespace NeighbourlyMap

variable {n : ℕ} (T : NeighbourlyMap n)

/-- `Ends(f,a) = Ends(a,f)` read through the link permutations:
`{σ_f a, σ_f⁻¹ a} = {σ_a f, σ_a⁻¹ f}`. -/
theorem ends_iff_ends {f a : Fin n} (hfa : f ≠ a) (k : Fin n) :
    (k = T.linkPerm f a ∨ k = (T.linkPerm f)⁻¹ a) ↔
      (k = T.linkPerm a f ∨ k = (T.linkPerm a)⁻¹ f) := by
  have h1 := T.coe_ends (Ne.symm hfa)
  have h2 := T.coe_ends hfa
  have he : T.ends f a = T.ends a f := by
    unfold ends
    congr 1
    funext k
    rw [Finset.insert_comm]
  rw [he, h2] at h1
  have := Set.ext_iff.mp h1 k
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  exact this.symm

/-- The link permutation of `f`, reversed when `b = true`. -/
def linkPermB (b : Bool) (f : Fin n) : Equiv.Perm (Fin n) :=
  if b then (T.linkPerm f)⁻¹ else T.linkPerm f

theorem linkPermB_ne (b : Bool) {f a : Fin n} (ha : a ≠ f) : T.linkPermB b f a ≠ f := by
  unfold linkPermB
  cases b
  · exact T.linkPerm_ne ha
  · exact T.linkPerm_inv_ne ha

theorem linkPermB_apply_ne (b : Bool) {f a : Fin n} (ha : a ≠ f) : T.linkPermB b f a ≠ a := by
  unfold linkPermB
  cases b
  · exact T.linkPerm_apply_ne ha
  · simp only [ite_true]
    intro h
    apply T.linkPerm_apply_ne ha
    rw [Equiv.Perm.inv_eq_iff_eq] at h
    exact h.symm

theorem linkPermB_apply_apply_ne (b : Bool) {f a : Fin n} (ha : a ≠ f) :
    T.linkPermB b f (T.linkPermB b f a) ≠ a := by
  unfold linkPermB
  cases b
  · exact T.linkPerm_apply_apply_ne ha
  · simp only [ite_true]
    intro h
    apply T.linkPerm_apply_apply_ne ha
    conv_lhs => rw [← h]
    simp

/-- The link of `f` is the cycle graph of `linkPermB b f`. -/
theorem mem_triples_iff_linkPermB (b : Bool) (f a c : Fin n) (ha : a ≠ f) (hc : c ≠ f) :
    {f, a, c} ∈ T.triples ↔ T.linkPermB b f a = c ∨ T.linkPermB b f c = a := by
  rw [T.mem_triples_iff_linkPerm f a c ha hc]
  unfold linkPermB
  cases b
  · rfl
  · simp only [ite_true, Equiv.Perm.inv_eq_iff_eq]
    tauto

/-- The key claim of Lemma 1: after reversing the faces with `ε = true`, the heads of every edge
differ. -/
theorem linkPermB_ne_of_heads (ε : Fin n → Bool)
    (h : ∀ f a, f ≠ a → (T.linkPerm f a = T.linkPerm a f ↔ ε f ≠ ε a)) {f a : Fin n}
    (hfa : f ≠ a) : T.linkPermB (ε f) f a ≠ T.linkPermB (ε a) a f := by
  have hE := T.ends_iff_ends hfa
  have hf2 : (T.linkPerm f)⁻¹ a ≠ T.linkPerm f a := T.linkPerm_inv_ne_apply (Ne.symm hfa)
  have ha2 : (T.linkPerm a)⁻¹ f ≠ T.linkPerm a f := T.linkPerm_inv_ne_apply hfa
  have hh := h f a hfa
  unfold linkPermB
  cases hεf : ε f <;> cases hεa : ε a <;> simp only [hεf, hεa] at hh ⊢
  · -- both false
    simpa using hh
  · -- `ε f = false`, `ε a = true`: heads agree
    have e : T.linkPerm f a = T.linkPerm a f := hh.mpr (by decide)
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [e]
    exact ha2.symm
  · -- `ε f = true`, `ε a = false`: heads agree
    have e : T.linkPerm f a = T.linkPerm a f := hh.mpr (by decide)
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [← e]
    exact hf2
  · -- both true: heads differ
    have e : T.linkPerm f a ≠ T.linkPerm a f := fun e => (hh.mp e) rfl
    simp only [ite_true]
    -- `σ_a f ∈ {σ_f a, σ_f⁻¹ a}`, so `σ_a f = σ_f⁻¹ a`
    have h1 : T.linkPerm a f = (T.linkPerm f)⁻¹ a := by
      rcases (hE (T.linkPerm a f)).mpr (Or.inl rfl) with h1 | h1
      · exact absurd h1.symm e
      · exact h1
    rw [← h1]
    exact ha2.symm

/-- **Lemma 1**: a two-colouring `ε` of the faces such that the heads
of `E(f,a)` agree exactly when `ε f ≠ ε a` gives an orientation of the map. -/
theorem orientable_of_heads (ε : Fin n → Bool)
    (h : ∀ f a, f ≠ a → (T.linkPerm f a = T.linkPerm a f ↔ ε f ≠ ε a)) : T.Orientable := by
  classical
  set σ' : Fin n → Equiv.Perm (Fin n) := fun f => T.linkPermB (ε f) f with hσ'
  have hclaim : ∀ f a, f ≠ a → σ' f a ≠ σ' a f := fun f a hfa => T.linkPermB_ne_of_heads ε h hfa
  have hmem : ∀ a b, a ≠ b → {a, b, σ' a b} ∈ T.triples := fun a b hab =>
    (T.mem_triples_iff_linkPermB (ε a) a b _ (Ne.symm hab)
      (T.linkPermB_ne (ε a) (Ne.symm hab))).mpr (Or.inl rfl)
  refine ⟨fun a b c => a ≠ b ∧ σ' a b = c, ⟨?_, ?_, ?_, ?_⟩⟩
  · -- rotate
    rintro a b c ⟨hab, rfl⟩
    have hba : b ≠ a := Ne.symm hab
    have hc_b : σ' a b ≠ b := T.linkPermB_apply_ne (ε a) hba
    have hc_a : σ' a b ≠ a := T.linkPermB_ne (ε a) hba
    refine ⟨Ne.symm hc_b, ?_⟩
    have hm : {b, a, σ' a b} ∈ T.triples := by
      rw [Finset.insert_comm]; exact hmem a b hab
    rcases (T.mem_triples_iff_linkPermB (ε b) b a _ hab hc_b).mp hm with h1 | h1
    · exact absurd h1.symm (hclaim a b hab)
    · exact h1
  · -- mem
    rintro a b c ⟨hab, rfl⟩
    exact hmem a b hab
  · -- oriented
    intro t ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (T.card_eq_three t ht)
    rcases (T.mem_triples_iff_linkPermB (ε a) a b c (Ne.symm hab) (Ne.symm hac)).mp ht with
      h1 | h1
    · refine ⟨a, b, c, rfl, ⟨hab, h1⟩, ?_⟩
      rintro ⟨-, h2⟩
      apply T.linkPermB_apply_apply_ne (ε a) (Ne.symm hab)
      show σ' a (σ' a b) = b
      rw [h1, h2]
    · refine ⟨a, c, b, by rw [Finset.pair_comm b c], ⟨hac, h1⟩, ?_⟩
      rintro ⟨-, h2⟩
      apply T.linkPermB_apply_apply_ne (ε a) (Ne.symm hac)
      show σ' a (σ' a c) = c
      rw [h1, h2]
  · -- pair
    intro a b hab
    exact ⟨σ' a b, ⟨hab, rfl⟩, fun c hc => hc.2.symm⟩

end NeighbourlyMap

end K12

end

end
