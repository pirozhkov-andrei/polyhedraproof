module

public import K12.Defs.Polygon
/-!
# Elementary facts on simple polygons

Facts about a simple polygon `p : Polygon Pt k` (Tau Ceti `Polygon.IsSimple`) used by the bridge
from the surfaces of Theorem A to realizations (paper: lem:trivalent, lem:inducedmap,
lem:bridge):

* a side is a non-trivial segment, and a side contained in another side is that side;
* two distinct sides through a point are consecutive and meet at their common vertex;
* a point lies on at most two sides (paper: proof of lem:bridge, "a point of a simple polygon
  belongs to at most two of its edges");
* reindexing the vertex list along a rotation (or a rotation of the reversal) keeps a polygon
  simple and keeps its sides and boundary.
-/

@[expose] public section

noncomputable section

namespace K12.Bridge

open Polygon Set

variable {k : ℕ}

/-- The rotation adds one modulo `k`. -/
theorem val_finRotate (m : Fin k) : (finRotate k m : ℕ) = (m + 1) % k := by
  simpa using Fin.coe_finRotate_pow 1 m

/-- `i + 1 ≠ i` for `2 ≤ k`. -/
theorem finRotate_ne_self (hk : 2 ≤ k) (i : Fin k) : finRotate k i ≠ i := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [finRotate_apply, ne_eq, add_eq_left, Fin.ext_iff]
  simp

/-- `i + 2 ≠ i` for `3 ≤ k`. -/
theorem finRotate_finRotate_ne (hk : 3 ≤ k) (i : Fin k) : finRotate k (finRotate k i) ≠ i := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  rw [finRotate_apply, finRotate_apply, add_assoc, ne_eq, add_eq_left, Fin.ext_iff]
  simp [Fin.val_add, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)]

variable {p : Polygon Pt k}

theorem _root_.Polygon.IsSimple.three_le_of_fin (h : p.IsSimple ℝ) (i : Fin k) : 3 ≤ k :=
  haveI : NeZero k := ⟨i.pos.ne'⟩
  h.three_le

/-- A side of a simple polygon has two distinct points. -/
theorem _root_.Polygon.IsSimple.edgeSet_nontrivial (h : p.IsSimple ℝ) (i : Fin k) :
    (p.edgeSet ℝ i).Nontrivial :=
  ⟨p i, apply_mem_edgeSet_self ℝ p i, p (finRotate k i), apply_finRotate_mem_edgeSet ℝ p i,
    h.hasNondegenerateEdges i⟩

/-- A side of a simple polygon contained in another side is that side. -/
theorem _root_.Polygon.IsSimple.eq_of_edgeSet_subset (h : p.IsSimple ℝ) {i j : Fin k}
    (hij : p.edgeSet ℝ i ⊆ p.edgeSet ℝ j) : i = j := by
  by_contra hne
  have hs := h.subsingleton_edgeSet_inter hne
  rw [Set.inter_eq_left.mpr hij] at hs
  exact (h.edgeSet_nontrivial i).not_subsingleton hs

/-- Two sides with the same point set are the same side. -/
theorem _root_.Polygon.IsSimple.edgeSet_injective (h : p.IsSimple ℝ) :
    Function.Injective (p.edgeSet ℝ) :=
  fun _ _ e => h.eq_of_edgeSet_subset e.le

/-- Two distinct sides through a point are consecutive, and the point is their common vertex. -/
theorem _root_.Polygon.IsSimple.adj_of_mem (h : p.IsSimple ℝ) {i j : Fin k} (hij : i ≠ j)
    {x : Pt} (hi : x ∈ p.edgeSet ℝ i) (hj : x ∈ p.edgeSet ℝ j) :
    (j = finRotate k i ∧ x = p j) ∨ (i = finRotate k j ∧ x = p i) :=
  h.eq_vertex_of_mem_edgeSet hij hi hj

/-- If side `j` follows side `i` and both pass through `x`, then `x` is the vertex `p j`. -/
theorem _root_.Polygon.IsSimple.eq_vertex_of_next (h : p.IsSimple ℝ) {i j : Fin k}
    (hj : j = finRotate k i) {x : Pt} (hi : x ∈ p.edgeSet ℝ i) (hjx : x ∈ p.edgeSet ℝ j) :
    x = p j := by
  have h3 := h.three_le_of_fin i
  have hij : i ≠ j := fun e => finRotate_ne_self (by omega) i (by rw [← hj, e])
  rcases h.adj_of_mem hij hi hjx with ⟨-, hx⟩ | ⟨hi', -⟩
  · exact hx
  · exact absurd (by rw [hj] at hi'; exact hi'.symm) (finRotate_finRotate_ne h3 i)

/-- **A point of a simple polygon lies on at most two sides.** -/
theorem _root_.Polygon.IsSimple.not_mem_three_edgeSet (h : p.IsSimple ℝ) {i j l : Fin k}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) {x : Pt} (hi : x ∈ p.edgeSet ℝ i)
    (hj : x ∈ p.edgeSet ℝ j) (hl : x ∈ p.edgeSet ℝ l) : False := by
  have hnd := h.hasNondegenerateEdges
  rcases h.adj_of_mem hij hi hj with ⟨hji, hxj⟩ | ⟨hij', hxi⟩
  · rcases h.adj_of_mem hil hi hl with ⟨hli, -⟩ | ⟨-, hxi⟩
    · exact hjl (hji.trans hli.symm)
    · exact hnd i (by rw [← hji, ← hxi, ← hxj])
  · rcases h.adj_of_mem hjl hj hl with ⟨hlj, -⟩ | ⟨-, hxj⟩
    · exact hil (hij'.trans hlj.symm)
    · exact hnd j (by rw [← hij', ← hxi, ← hxj])

/-! ### Reindexing a polygon -/

section Reindex

variable {k' : ℕ} {p' : Polygon Pt k'} {e : Fin k' → Fin k}

/-- Reindexing along a rotation-compatible map: sides correspond. -/
theorem edgeSet_of_reindex (hrot : ∀ m, e (finRotate k' m) = finRotate k (e m))
    (hp : ∀ m, p' m = p (e m)) (m : Fin k') : p'.edgeSet ℝ m = p.edgeSet ℝ (e m) := by
  simp only [edgeSet, hp, hrot]

/-- Reindexing along an injective rotation-compatible map keeps a polygon simple. -/
theorem isSimple_of_reindex (he : Function.Injective e)
    (hrot : ∀ m, e (finRotate k' m) = finRotate k (e m)) (hp : ∀ m, p' m = p (e m))
    (h : p.IsSimple ℝ) : p'.IsSimple ℝ := by
  refine ⟨fun m => ?_, fun i j x hij hi hj => ?_⟩
  · rw [hp, hp, hrot]; exact h.hasNondegenerateEdges _
  · rw [edgeSet_of_reindex hrot hp] at hi hj
    rcases h.eq_vertex_of_mem_edgeSet (he.ne hij) hi hj with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact .inl ⟨he (by rw [hrot]; exact e1), by rw [hp]; exact e2⟩
    · exact .inr ⟨he (by rw [hrot]; exact e1), by rw [hp]; exact e2⟩

/-- Reindexing along a surjection keeps the boundary. -/
theorem boundary_of_reindex (he : Function.Surjective e)
    (hrot : ∀ m, e (finRotate k' m) = finRotate k (e m)) (hp : ∀ m, p' m = p (e m)) :
    p'.boundary ℝ = p.boundary ℝ := by
  simp only [boundary, edgeSet_of_reindex hrot hp]
  exact he.iUnion_comp (p.edgeSet ℝ)

/-- `-(i - 1) = -i + 1`, in rotation form. -/
theorem neg_finRotate_symm (i : Fin k) :
    -((finRotate k).symm i) = finRotate k (-i) := by
  have := i.neZero
  rw [finRotate_symm_apply, finRotate_apply, neg_sub, sub_eq_neg_add]

/-- Reindexing against the rotation: side `m` of `p'` is side `e m - 1` of `p`. -/
theorem edgeSet_of_reindex_rev (hrot : ∀ m, e (finRotate k' m) = (finRotate k).symm (e m))
    (hp : ∀ m, p' m = p (e m)) (m : Fin k') :
    p'.edgeSet ℝ m = p.edgeSet ℝ ((finRotate k).symm (e m)) := by
  simp only [edgeSet, hp, hrot, Equiv.apply_symm_apply]
  exact affineSegment_comm _ _ _

/-- Reindexing along an injective map reversing the rotation keeps a polygon simple. -/
theorem isSimple_of_reindex_rev (he : Function.Injective e)
    (hrot : ∀ m, e (finRotate k' m) = (finRotate k).symm (e m)) (hp : ∀ m, p' m = p (e m))
    (h : p.IsSimple ℝ) : p'.IsSimple ℝ := by
  refine isSimple_of_reindex (p := p.reverse) (e := fun m => -(e m))
    (fun a b hab => he (neg_injective hab)) (fun m => ?_) (fun m => ?_) h.reverse
  · rw [hrot, neg_finRotate_symm]
  · rw [reverse_apply, neg_neg, hp]

/-- Reindexing along a surjection reversing the rotation keeps the boundary. -/
theorem boundary_of_reindex_rev (he : Function.Surjective e)
    (hrot : ∀ m, e (finRotate k' m) = (finRotate k).symm (e m)) (hp : ∀ m, p' m = p (e m)) :
    p'.boundary ℝ = p.boundary ℝ := by
  simp only [boundary, edgeSet_of_reindex_rev hrot hp]
  exact ((finRotate k).symm.surjective.comp he).iUnion_comp (p.edgeSet ℝ)

end Reindex

end K12.Bridge

namespace K12.Bridge

/-! ### Two `Finset` helpers -/

theorem card_triple_eq_three {α : Type*} [DecidableEq α] {a b c : α} :
    ({a, b, c} : Finset α).card = 3 ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  constructor
  · intro h
    have key : ∀ x y : α, ({a, b, c} : Finset α) ⊆ {x, y} → False := fun x y hs => by
      have := (Finset.card_le_card hs).trans Finset.card_le_two
      omega
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · exact key a c (by intro z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    · exact key a b (by intro z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    · exact key a b (by intro z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  · rintro ⟨h1, h2, h3⟩
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]

/-- A 3-set containing two distinct elements `i, j` is `{i, j, k}`. -/
theorem exists_eq_triple {α : Type*} [DecidableEq α] {t : Finset α} (ht : t.card = 3) {i j : α}
    (hi : i ∈ t) (hj : j ∈ t) (hij : i ≠ j) : ∃ k, t = {i, j, k} := by
  have hj' : j ∈ t.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hc : ((t.erase i).erase j).card = 1 := by
    rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi, ht]
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc
  refine ⟨k, ?_⟩
  rw [← hk, Finset.insert_erase hj', Finset.insert_erase hi]

end K12.Bridge

end

end
