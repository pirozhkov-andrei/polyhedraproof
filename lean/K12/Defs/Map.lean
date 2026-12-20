module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Filter.Basic
/-!
# Neighbourly maps (paper: def:map)

A neighbourly map on `n` faces is a set `T` of 3-element subsets ("vertices") of the labels
`Fin n` with

* (M1) every pair `{i,j}` lies in exactly two members of `T`;
* (M2) for every `f` the link `lk(f)` — the graph on the other labels with `a ∼ b` iff
  `{f,a,b} ∈ T` — is a single cycle of length `n-1`.

**Modelling choice for (M2).** We state (M2) as: there is a permutation `σ` of the labels that
is a single cycle on the set `{x | x ≠ f}` (`Equiv.Perm.IsCycleOn`: it permutes that set and any
two of its elements lie in one orbit) such that, for `a, b ≠ f`, `{f,a,b} ∈ T ↔ σ a = b ∨ σ b = a`.
That is, the link graph is the cycle graph of a cyclic permutation of the `n-1` other labels.
For `n - 1 ≥ 3` this is exactly "the link is a single cycle of length `n-1`" (a simple graph on
`n-1 ≥ 3` vertices is a Hamiltonian cycle with no further edges iff it is the cycle graph of such
a permutation); `n ≥ 4` is part of the definition. `σ` is only
asserted to exist; it is unique up to inversion.

**Link traversal.** `linkStart f` is the least label other than `f` and `linkPerm f` is the
(M2) permutation oriented so that the start goes to the smaller of its two neighbours: the
convention of release 1.0.0 (paper, Section 7.2: "each traversal starts at the smallest label in
the link and proceeds to the smaller of its two neighbours"). `linkPerm_unique` characterises it.

Labels are `Fin n` (the paper's `1..n`; for `n = 12`, our label `i` is the paper's face `i+1`).
-/

@[expose] public section

noncomputable section

namespace K12

open Finset

/-- A neighbourly map on `n` faces (paper: def:map, conditions (M1) and (M2)). -/
structure NeighbourlyMap (n : ℕ) where
  /-- A neighbourly map has at least four faces (paper: def:map, "on `n ≥ 4` faces"). -/
  four_le : 4 ≤ n
  /-- The vertices of the map: 3-element sets of face labels. -/
  triples : Finset (Finset (Fin n))
  card_eq_three : ∀ t ∈ triples, t.card = 3
  /-- (M1) every pair `{i,j}` lies in exactly two members of `T`. -/
  m1 : ∀ i j : Fin n, i ≠ j → (triples.filter (fun t => i ∈ t ∧ j ∈ t)).card = 2
  /-- (M2) the link of `f` is a single cycle through all `n-1` other labels: it is the cycle
  graph of a permutation that is one cycle on `{x | x ≠ f}`. -/
  m2 : ∀ f : Fin n, ∃ σ : Equiv.Perm (Fin n), σ.IsCycleOn {x | x ≠ f} ∧
    ∀ a b, a ≠ f → b ≠ f → ({f, a, b} ∈ triples ↔ σ a = b ∨ σ b = a)

namespace NeighbourlyMap

variable {n : ℕ} (T : NeighbourlyMap n)

/-- `Ends(i,j) = {k | {i,j,k} ∈ T}`; by (M1) it has two elements for `i ≠ j` (paper: def:map). -/
def ends (i j : Fin n) : Finset (Fin n) := univ.filter (fun k => {i, j, k} ∈ T.triples)

/-- The traversal of `lk(f)` starts at the least label other than `f` (release convention,
paper: Section 7.2 "each traversal starts at the smallest label in the link"). -/
def linkStart (T : NeighbourlyMap n) (f : Fin n) : Fin n :=
  if (f : ℕ) = 0 then ⟨1, by have := T.four_le; omega⟩ else ⟨0, by have := T.four_le; omega⟩

theorem linkStart_ne (f : Fin n) : T.linkStart f ≠ f := by
  unfold linkStart
  split_ifs with h <;> intro e <;> simp [Fin.ext_iff] at e <;> omega

/-- Some permutation witnessing (M2) for `f` (either of the two directions). -/
noncomputable def linkCycle (f : Fin n) : Equiv.Perm (Fin n) := Classical.choose (T.m2 f)

/-- The link successor `σ_f` of the release convention: the cyclic permutation of the labels
other than `f` whose cycle graph is `lk(f)`, oriented so that the start `linkStart f` goes to the
smaller of its two neighbours (paper: Section 7.2, "proceeds to the smaller of its two
neighbours"). `linkPerm_unique` characterises it. -/
noncomputable def linkPerm (f : Fin n) : Equiv.Perm (Fin n) :=
  if T.linkCycle f (T.linkStart f) < (T.linkCycle f)⁻¹ (T.linkStart f) then T.linkCycle f
  else (T.linkCycle f)⁻¹

/-! #### Two lemmas on cyclic permutations of the labels other than `f` -/

theorem setOf_ne_eq_coe (f : Fin n) :
    ({x | x ≠ f} : Set (Fin n)) = ↑(Finset.univ.erase f) := by
  ext x; simp

/-- A permutation that is one cycle on the `n - 1 ≥ 3` labels other than `f` has no 2-periodic
point there. -/
theorem apply_apply_ne_of_isCycleOn (hn : 4 ≤ n) {f : Fin n} {σ : Equiv.Perm (Fin n)}
    (hσ : σ.IsCycleOn {x | x ≠ f}) {x : Fin n} (hx : x ≠ f) : σ (σ x) ≠ x := by
  rw [setOf_ne_eq_coe] at hσ
  intro h
  have h2 : (σ ^ 2) x = x := by simpa [pow_two] using h
  rw [hσ.pow_apply_eq (by simpa using hx)] at h2
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  omega

/-- Two cyclic permutations of the labels other than `f` with the same cycle graph that agree at
one point agree on all labels other than `f`. -/
theorem eq_of_isCycleOn_of_adj (hn : 4 ≤ n) {f : Fin n} {σ τ : Equiv.Perm (Fin n)}
    (hσ : σ.IsCycleOn {x | x ≠ f}) (hτ : τ.IsCycleOn {x | x ≠ f})
    (hadj : ∀ a b, a ≠ f → b ≠ f → (σ a = b ∨ σ b = a ↔ τ a = b ∨ τ b = a))
    {s : Fin n} (hs : s ≠ f) (h0 : τ s = σ s) : ∀ x, x ≠ f → τ x = σ x := by
  have mem : ∀ {ρ : Equiv.Perm (Fin n)}, ρ.IsCycleOn {x | x ≠ f} → ∀ {x}, x ≠ f → ρ x ≠ f :=
    fun hρ x hx => hρ.1.mapsTo hx
  -- `τ x` is a neighbour of `x` in the cycle graph of `σ`
  have nb : ∀ x, x ≠ f → τ x = σ x ∨ σ (τ x) = x := fun x hx =>
    ((hadj x (τ x) hx (mem hτ hx)).mpr (Or.inl rfl)).elim (fun h => Or.inl h.symm) Or.inr
  have orb : ∀ k : ℕ, (σ ^ k) s ≠ f := by
    intro k
    induction k with
    | zero => simpa using hs
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact mem hσ ih
  have step : ∀ k : ℕ, τ ((σ ^ k) s) = σ ((σ ^ k) s) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      set y := (σ ^ k) s
      have hy : y ≠ f := orb k
      have hz : (σ ^ (k + 1)) s = σ y := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [hz]
      rcases nb (σ y) (mem hσ hy) with h | h
      · exact h
      · exfalso
        apply apply_apply_ne_of_isCycleOn hn hτ hy
        have h' : τ (σ y) = y := σ.injective (by rw [h])
        rw [ih, h']
  intro x hx
  rw [setOf_ne_eq_coe] at hσ
  obtain ⟨k, -, rfl⟩ := hσ.exists_pow_eq (by simpa using hs) (by simpa using hx)
  exact step k

theorem linkCycle_spec (f : Fin n) : (T.linkCycle f).IsCycleOn {x | x ≠ f} ∧
    ∀ a b, a ≠ f → b ≠ f → ({f, a, b} ∈ T.triples ↔ T.linkCycle f a = b ∨ T.linkCycle f b = a) :=
  Classical.choose_spec (T.m2 f)

theorem linkPerm_isCycleOn (f : Fin n) : (T.linkPerm f).IsCycleOn {x | x ≠ f} := by
  unfold linkPerm
  split_ifs
  · exact (T.linkCycle_spec f).1
  · exact Equiv.Perm.isCycleOn_inv.mpr (T.linkCycle_spec f).1

/-- (M2) for `linkPerm`: the link of `f` is the cycle graph of `linkPerm f`. -/
theorem mem_triples_iff_linkPerm (f a b : Fin n) (ha : a ≠ f) (hb : b ≠ f) :
    {f, a, b} ∈ T.triples ↔ T.linkPerm f a = b ∨ T.linkPerm f b = a := by
  rw [(T.linkCycle_spec f).2 a b ha hb]
  unfold linkPerm
  split_ifs
  · rfl
  · simp only [Equiv.Perm.inv_eq_iff_eq]; tauto

/-- The traversal goes from the start to the smaller of its two neighbours. -/
theorem linkPerm_start_lt (f : Fin n) :
    T.linkPerm f (T.linkStart f) < (T.linkPerm f)⁻¹ (T.linkStart f) := by
  have hs := T.linkStart_ne f
  set σ := T.linkCycle f
  set s := T.linkStart f
  have hne : σ s ≠ σ⁻¹ s := by
    intro h
    apply apply_apply_ne_of_isCycleOn T.four_le (T.linkCycle_spec f).1 hs
    rw [h]; exact σ.apply_symm_apply s
  unfold linkPerm
  split_ifs with h
  · exact h
  · simp only [inv_inv]
    exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)

/-- **Characterisation of the link traversal.** `linkPerm f` is the only permutation that is one
cycle on the labels other than `f`, has `lk(f)` as its cycle graph, and sends the start to the
smaller of its two neighbours (on the labels other than `f`). -/
theorem linkPerm_unique (f : Fin n) (τ : Equiv.Perm (Fin n)) (hτ : τ.IsCycleOn {x | x ≠ f})
    (hadj : ∀ a b, a ≠ f → b ≠ f → ({f, a, b} ∈ T.triples ↔ τ a = b ∨ τ b = a))
    (hlt : τ (T.linkStart f) < τ⁻¹ (T.linkStart f)) :
    ∀ x, x ≠ f → τ x = T.linkPerm f x := by
  have hn := T.four_le
  have hs := T.linkStart_ne f
  set σ := T.linkPerm f
  set s := T.linkStart f
  have hσ := T.linkPerm_isCycleOn f
  have hadj' : ∀ a b, a ≠ f → b ≠ f → (σ a = b ∨ σ b = a ↔ τ a = b ∨ τ b = a) :=
    fun a b ha hb => (T.mem_triples_iff_linkPerm f a b ha hb).symm.trans (hadj a b ha hb)
  have hσlt := T.linkPerm_start_lt f
  -- `τ s` is a neighbour of `s`: `σ s` or `σ⁻¹ s`
  have hmem : τ s ≠ f := hτ.1.mapsTo hs
  rcases (hadj' s (τ s) hs hmem).mpr (Or.inl rfl) with h | h
  · exact eq_of_isCycleOn_of_adj hn hσ hτ hadj' hs h.symm
  · -- then `τ = σ⁻¹` off `f`, contradicting the two inequalities
    exfalso
    have hinv : ∀ a b, a ≠ f → b ≠ f → (σ⁻¹ a = b ∨ σ⁻¹ b = a ↔ τ a = b ∨ τ b = a) := by
      intro a b ha hb
      rw [← hadj' a b ha hb]
      simp only [Equiv.Perm.inv_eq_iff_eq]; tauto
    have h1 : τ s = σ⁻¹ s := by rw [Equiv.Perm.eq_inv_iff_eq]; exact h
    have key := eq_of_isCycleOn_of_adj hn (Equiv.Perm.isCycleOn_inv.mpr hσ) hτ hinv hs h1
    have h2 : τ⁻¹ s = σ s := by
      rw [Equiv.Perm.inv_eq_iff_eq, key (σ s) (hσ.1.mapsTo hs)]
      exact (σ.symm_apply_apply s).symm
    rw [h1, h2] at hlt
    exact lt_asymm hlt hσlt

/-- The `m`-th label of the traversal of `lk(f)`: `u_m = σ_f^m (u_0)`. -/
noncomputable def linkSeq (f : Fin n) (m : ℕ) : Fin n := (T.linkPerm f ^ m) (T.linkStart f)

/-- An **orientation** of a map: a ternary relation `O a b c` ("`(a,b,c)` is an oriented
triple") closed under cyclic rotation, carried by the triples of `T`, giving every triple of `T`
exactly one of its two cyclic orders, such that every ordered pair `(a,b)` with `a ≠ b` occurs
(as a cyclically consecutive pair) in exactly one oriented triple. Since `O` is closed under
rotation, "`(a,b)` occurs in the oriented triple `(a,b,c)`" is `O a b c`
(paper: def:map, orientability). -/
structure IsOrientation (O : Fin n → Fin n → Fin n → Prop) : Prop where
  rotate : ∀ a b c, O a b c → O b c a
  mem : ∀ a b c, O a b c → {a, b, c} ∈ T.triples
  oriented : ∀ t ∈ T.triples, ∃ a b c, t = {a, b, c} ∧ O a b c ∧ ¬ O a c b
  pair : ∀ a b, a ≠ b → ∃! c, O a b c

/-- The map is **orientable** (paper: def:map): its triples can be cyclically oriented so that
every ordered pair `(a,b)`, `a ≠ b`, occurs in exactly one oriented triple. -/
def Orientable : Prop := ∃ O, T.IsOrientation O

/-! ### Relabelling and isomorphism -/

theorem mem_map_symm_iff (π : Equiv.Perm (Fin n)) (t : Finset (Fin n)) :
    t ∈ T.triples.image (Finset.map π.toEmbedding) ↔ t.map π.symm.toEmbedding ∈ T.triples := by
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
    simpa [Finset.map_map] using hs
  · intro h
    exact Finset.mem_image.mpr ⟨_, h, by simp [Finset.map_map]⟩

/-- The map with every label `x` renamed to `π x`. -/
def relabel (π : Equiv.Perm (Fin n)) : NeighbourlyMap n where
  four_le := T.four_le
  triples := T.triples.image (Finset.map π.toEmbedding)
  card_eq_three t ht := by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    simpa using T.card_eq_three s hs
  m1 i j hij := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ (Finset.map_injective _)]
    have := T.m1 (π.symm i) (π.symm j) (by simpa using hij)
    convert this using 3 with t
    simp [Finset.mem_map_equiv]
  m2 f := by
    obtain ⟨σ, hσ, hadj⟩ := T.m2 (π.symm f)
    refine ⟨π * σ * π⁻¹, ?_, ?_⟩
    · have h := hσ.conj (g := π)
      convert h using 1
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hy
        exact ⟨π.symm y, fun e => hy (π.symm.injective e), by simp⟩
      · rintro ⟨x, hx, rfl⟩ e
        exact hx (by rw [← e]; simp)
    · intro a b ha hb
      rw [mem_map_symm_iff]
      simp only [Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding]
      rw [hadj (π.symm a) (π.symm b) (by simpa using ha) (by simpa using hb)]
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, ← Equiv.eq_symm_apply]

@[simp] theorem relabel_triples (π : Equiv.Perm (Fin n)) :
    (T.relabel π).triples = T.triples.image (Finset.map π.toEmbedding) := rfl

/-- Two neighbourly maps are isomorphic when a relabelling takes one to the other. -/
def Iso (T T' : NeighbourlyMap n) : Prop := ∃ π : Equiv.Perm (Fin n), T.relabel π = T'

@[ext] theorem ext' {T T' : NeighbourlyMap n} (h : T.triples = T'.triples) : T = T' := by
  cases T; cases T'; cases h; rfl

end NeighbourlyMap

end K12

end

end
