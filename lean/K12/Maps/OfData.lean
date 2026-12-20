import K12.Defs.Map
import K12.Encode.Link

/-!
# Neighbourly maps from the encoder's map data

The encoder stores a map on the faces `1..12` as a list of triples of natural numbers
(`K12.Encode.MapData`). `K12.mapOf` (in `K12/Interface.lean`) turns such a list into a
`NeighbourlyMap 12` by decoding every face `a` to the label `a - 1 : Fin 12`. This file proves,
for any decoding `e : ℕ → Fin 12` with `e a = a - 1` on the faces, that the resulting set of
triples satisfies the axioms of a neighbourly map (paper: def:map) as soon as the map data pass
the encoder's Boolean checks `wellFormedB` (every pair in exactly two vertices) and `linkOkB`
(the link cycles), and the list of vertices has no repetition. The checks themselves are run by
the kernel (`K12/Encode/{WellFormed,LinkMaps}.lean`).

* `OfData.tri`: the decoded vertex;
* `OfData.mem_toFinset_iff`: decoded membership in terms of the encoder's triples;
* `OfData.card_eq_three`, `OfData.m1`, `OfData.m2`: the axioms.
-/

namespace K12.OfData

open Encode Encode.MapData

/-! ### Cyclic pairs of a list and `List.formPerm` -/

section Cyclic

variable {α : Type*}

/-- The cyclically consecutive pairs of a list (`Layers.cyclicPairs` for any element type). -/
def cyc (l : List α) : List (α × α) := l.zip (l.tail ++ l.take 1)

theorem cyclicPairs_eq (c : List ℕ) : Layers.cyclicPairs c = cyc c := rfl

theorem getElem_tail_append_take (l : List α) (i : ℕ) (h : i < l.length) :
    (l.tail ++ l.take 1)[i]'(by cases l <;> simp_all) =
      l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
  rcases l with - | ⟨x, xs⟩
  · simp at h
  · simp only [List.length_cons] at h
    simp only [List.tail_cons, List.take_succ_cons, List.take_zero, List.getElem_append]
    split
    · rename_i hi
      simp only [List.length_cons, Nat.mod_eq_of_lt (show i + 1 < xs.length + 1 by omega),
        List.getElem_cons_succ]
    · rename_i hi
      have : i = xs.length := by omega
      subst this
      simp

theorem mem_cyclicPairs_iff (l : List α) (a b : α) :
    (a, b) ∈ cyc l ↔
      ∃ (i : ℕ) (h : i < l.length), l[i] = a ∧ l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))
        = b := by
  unfold cyc
  have hlen : (l.tail ++ l.take 1).length = l.length := by cases l <;> simp
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, he⟩
    simp only [List.length_zip, hlen, min_self] at hi
    rw [List.getElem_zip] at he
    simp only [Prod.mk.injEq] at he
    refine ⟨i, hi, he.1, ?_⟩
    rw [← getElem_tail_append_take l i hi]
    exact he.2
  · rintro ⟨i, hi, ha, hb⟩
    refine ⟨i, by simp [hlen, hi], ?_⟩
    rw [List.getElem_zip, getElem_tail_append_take l i hi, ha, hb]

theorem mem_of_mem_cyclicPairs {l : List α} {a b : α} (h : (a, b) ∈ cyc l) :
    a ∈ l ∧ b ∈ l := by
  obtain ⟨i, hi, rfl, rfl⟩ := (mem_cyclicPairs_iff l a b).mp h
  exact ⟨List.getElem_mem _, List.getElem_mem _⟩

variable [DecidableEq α]

/-- For a list without repetition, `(a, b)` is a cyclically consecutive pair iff `a` is in the list
and the cyclic permutation of the list sends `a` to `b`. -/
theorem mem_cyclicPairs_iff_formPerm {l : List α} (hl : l.Nodup) (a b : α) :
    (a, b) ∈ cyc l ↔ a ∈ l ∧ l.formPerm a = b := by
  rw [mem_cyclicPairs_iff]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩
    exact ⟨List.getElem_mem _, List.formPerm_apply_getElem l hl i hi⟩
  · rintro ⟨ha, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact ⟨i, hi, rfl, (List.formPerm_apply_getElem l hl i hi).symm⟩

omit [DecidableEq α] in
theorem cyclicPairs_map {β : Type*} (g : α → β) (l : List α) :
    cyc (l.map g) = (cyc l).map (Prod.map g g) := by
  unfold cyc
  rw [← List.map_tail, ← List.map_take, ← List.map_append, List.zip_map]

end Cyclic

/-! ### Decoding faces and vertices -/

/-- Facts of a vertex that passes `tripleOk 12`. -/
theorem tripleOk_iff (t : ℕ × ℕ × ℕ) :
    tripleOk 12 t = true ↔ 0 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 ≤ 12 := by
  simp only [tripleOk, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, and_assoc]


/-! ### Facts of the encoder's checks -/

theorem tripleOk_of_wellFormedB (m : MapData) (hn : m.n = 12) (hw : m.wellFormedB = true) :
    ∀ t ∈ m.triples, tripleOk 12 t = true := by
  simp only [wellFormedB, Bool.and_eq_true, List.all_eq_true] at hw
  intro t ht
  rw [← hn]; exact hw.1.2 t ht

theorem thirds_length (m : MapData) (hn : m.n = 12) (hw : m.wellFormedB = true) (i j : ℕ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ 12) (hj1 : 1 ≤ j) (hj2 : j ≤ 12) (hij : i ≠ j) :
    (m.thirds i j).length = 2 := by
  simp only [wellFormedB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Nat.ble_eq,
    Nat.beq_eq] at hw
  have hf : ∀ u, 1 ≤ u → u ≤ 12 → u ∈ m.faces := fun u h1 h2 => by
    simp only [faces, List.mem_range'_1]; omega
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact (hw.2 i (hf i hi1 hi2) j (hf j hj1 hj2)).resolve_left (by omega)
  · rw [thirds_comm]; exact (hw.2 j (hf j hj1 hj2) i (hf i hi1 hi2)).resolve_left (by omega)

variable (e : ℕ → Fin 12) (he : ∀ a, 1 ≤ a → a ≤ 12 → (e a : ℕ) + 1 = a)

/-- A vertex of the encoder decoded to a set of labels. -/
def tri (t : ℕ × ℕ × ℕ) : Finset (Fin 12) := {e t.1, e t.2.1, e t.2.2}

include he

theorem e_eq_iff {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 12) (x : Fin 12) :
    e a = x ↔ a = (x : ℕ) + 1 := by
  have := he a ha1 ha2
  constructor
  · rintro rfl; omega
  · intro h; apply Fin.ext; omega

theorem mem_tri {t : ℕ × ℕ × ℕ} (ht : tripleOk 12 t = true) (x : Fin 12) :
    x ∈ tri e t ↔ triHas t ((x : ℕ) + 1) = true := by
  rw [tripleOk_iff] at ht
  simp only [tri, Finset.mem_insert, Finset.mem_singleton, triHas, Bool.or_eq_true, beq_iff_eq]
  rw [eq_comm, e_eq_iff e he (by omega) (by omega), eq_comm (a := x),
    e_eq_iff e he (by omega) (by omega), eq_comm (a := x), e_eq_iff e he (by omega) (by omega)]
  omega

theorem tri_card {t : ℕ × ℕ × ℕ} (ht : tripleOk 12 t = true) : (tri e t).card = 3 := by
  rw [tripleOk_iff] at ht
  have h1 := he t.1 (by omega) (by omega)
  have h2 := he t.2.1 (by omega) (by omega)
  have h3 := he t.2.2 (by omega) (by omega)
  refine Finset.card_eq_three.mpr ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;>
    intro h <;> have := congrArg Fin.val h <;> omega

theorem tri_eq_iff {t : ℕ × ℕ × ℕ} (ht : tripleOk 12 t = true) (a b c : Fin 12) :
    tri e t = {a, b, c} ↔
      ({t.1, t.2.1, t.2.2} : Finset ℕ) = {(a : ℕ) + 1, (b : ℕ) + 1, (c : ℕ) + 1} := by
  have hv : Function.Injective (fun x : Fin 12 => (x : ℕ) + 1) := fun x y h =>
    Fin.ext (by simpa using h)
  have himg : (tri e t).image (fun x : Fin 12 => (x : ℕ) + 1) = {t.1, t.2.1, t.2.2} := by
    rw [tripleOk_iff] at ht
    simp only [tri, Finset.image_insert, Finset.image_singleton]
    rw [he _ (by omega) (by omega), he _ (by omega) (by omega), he _ (by omega) (by omega)]
  rw [← himg, ← (Finset.image_injective hv).eq_iff]
  simp [Finset.image_insert, Finset.image_singleton]

/-- Two increasing triples with the same set of entries are equal. -/
theorem tri_injOn {s t : ℕ × ℕ × ℕ} (hs : tripleOk 12 s = true) (ht : tripleOk 12 t = true)
    (h : tri e s = tri e t) : s = t := by
  have hs' := (tripleOk_iff s).mp hs
  have ht' := (tripleOk_iff t).mp ht
  have m1 : ∀ x : Fin 12, triHas s ((x : ℕ) + 1) = true ↔ triHas t ((x : ℕ) + 1) = true :=
    fun x => by rw [← mem_tri e he hs, ← mem_tri e he ht, h]
  have m2 : ∀ u, 1 ≤ u → u ≤ 12 → (triHas s u = true ↔ triHas t u = true) := fun u h1 h2 => by
    have := m1 ⟨u - 1, by omega⟩
    simpa [show u - 1 + 1 = u by omega] using this
  obtain ⟨s1, s2, s3⟩ := s
  obtain ⟨t1, t2, t3⟩ := t
  simp only [triHas, Bool.or_eq_true, beq_iff_eq] at m2 hs' ht'
  have a1 := (m2 s1 (by omega) (by omega)).mp (by simp)
  have a2 := (m2 s2 (by omega) (by omega)).mp (by simp)
  have a3 := (m2 s3 (by omega) (by omega)).mp (by simp)
  have b1 := (m2 t1 (by omega) (by omega)).mpr (by simp)
  have b2 := (m2 t2 (by omega) (by omega)).mpr (by simp)
  have b3 := (m2 t3 (by omega) (by omega)).mpr (by simp)
  simp only [Prod.mk.injEq]
  omega

/-- Membership of a 3-set of labels in the decoded list of vertices. -/
theorem mem_toFinset_iff (L : List (ℕ × ℕ × ℕ)) (hL : ∀ t ∈ L, tripleOk 12 t = true)
    (a b c : Fin 12) :
    {a, b, c} ∈ (L.map (tri e)).toFinset ↔
      ∃ t ∈ L, ({t.1, t.2.1, t.2.2} : Finset ℕ) = {(a : ℕ) + 1, (b : ℕ) + 1, (c : ℕ) + 1} := by
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨t, htL, h⟩
    exact ⟨t, htL, (tri_eq_iff e he (hL t htL) a b c).mp h⟩
  · rintro ⟨t, htL, h⟩
    exact ⟨t, htL, (tri_eq_iff e he (hL t htL) a b c).mpr h⟩

/-! ### The axioms -/

variable (m : MapData)

theorem card_eq_three (hn : m.n = 12) (hw : m.wellFormedB = true) :
    ∀ t ∈ (m.triples.map (tri e)).toFinset, t.card = 3 := by
  intro t ht
  simp only [List.mem_toFinset, List.mem_map] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  exact tri_card e he (tripleOk_of_wellFormedB m hn hw s hs)


/-- (M1) for the decoded map. -/
theorem m1 (hn : m.n = 12) (hw : m.wellFormedB = true) (hd : m.triples.Nodup) (i j : Fin 12)
    (hij : i ≠ j) :
    ((m.triples.map (tri e)).toFinset.filter (fun t => i ∈ t ∧ j ∈ t)).card = 2 := by
  have hok := tripleOk_of_wellFormedB m hn hw
  have hnd : (m.triples.map (tri e)).Nodup :=
    hd.map_on fun s hs t ht h => tri_injOn e he (hok s hs) (hok t ht) h
  have hfl : (m.triples.map (tri e)).toFinset.filter (fun t => i ∈ t ∧ j ∈ t) =
      ((m.triples.map (tri e)).filter (fun t => decide (i ∈ t ∧ j ∈ t))).toFinset := by
    ext t; simp
  rw [hfl, List.toFinset_card_of_nodup (hnd.filter _), List.filter_map, List.length_map]
  have hlen := thirds_length m hn hw ((i : ℕ) + 1) ((j : ℕ) + 1) (by omega) (by omega)
    (by omega) (by omega) (by intro h; exact hij (Fin.ext (by omega)))
  rw [← hlen]
  unfold thirds
  rw [List.length_filterMap_eq_countP, ← List.countP_eq_length_filter]
  apply List.countP_congr
  intro t ht
  rw [Function.comp_apply, decide_eq_true_iff, mem_tri e he (hok t ht),
    mem_tri e he (hok t ht)]
  constructor
  · intro h; simp [h.1, h.2]
  · intro h
    split at h
    · rename_i hc; simpa [Bool.and_eq_true] using hc
    · simp at h

/-- (M2) for the decoded map: the link of `f` is the cycle graph of the cyclic permutation of the
encoder's link cycle of face `f + 1`. -/
theorem m2 (hn : m.n = 12) (hw : m.wellFormedB = true) (hl : m.LinkOk) (f : Fin 12) :
    ∃ σ : Equiv.Perm (Fin 12), σ.IsCycleOn {x | x ≠ f} ∧
      ∀ a b, a ≠ f → b ≠ f →
        ({f, a, b} ∈ (m.triples.map (tri e)).toFinset ↔ σ a = b ∨ σ b = a) := by
  have hok := tripleOk_of_wellFormedB m hn hw
  have hF : m.IsFace ((f : ℕ) + 1) := by simp only [IsFace, hn]; omega
  set c := m.linkCycle ((f : ℕ) + 1) with hc
  have hcv : ∀ u ∈ c, 1 ≤ u ∧ u ≤ 12 := fun u hu => by
    have := ((hl.mem _ u hF).mp hu).1
    simp only [IsFace, hn] at this; exact this
  have hmemc : ∀ x : Fin 12, (x : ℕ) + 1 ∈ c ↔ x ≠ f := by
    intro x
    rw [hl.mem _ _ hF]
    simp only [IsFace, hn]
    constructor
    · rintro ⟨-, h⟩ rfl; exact h rfl
    · intro h; exact ⟨by omega, fun h' => h (Fin.ext (by omega))⟩
  set l := c.map e with hl'
  have hlnd : l.Nodup := (hl.nodup _ hF).map_on fun s hs t ht h => by
    have := (e_eq_iff e he (hcv s hs).1 (hcv s hs).2 (e t)).mp h
    rw [he t (hcv t ht).1 (hcv t ht).2] at this; exact this
  have hmeml : ∀ x : Fin 12, x ∈ l ↔ x ≠ f := by
    intro x
    rw [← hmemc, hl', List.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩; rwa [he u (hcv u hu).1 (hcv u hu).2]
    · intro h; exact ⟨_, h, (e_eq_iff e he (by omega) (by omega) x).mpr rfl⟩
  have hpair : ∀ a b : Fin 12, a ≠ f → (l.formPerm a = b ↔
      ((a : ℕ) + 1, (b : ℕ) + 1) ∈ cyc c) := by
    intro a b ha
    have key := mem_cyclicPairs_iff_formPerm hlnd a b
    rw [and_iff_right ((hmeml a).mpr ha)] at key
    rw [← key, hl', cyclicPairs_map, List.mem_map]
    constructor
    · rintro ⟨⟨p, r⟩, hpr, he'⟩
      simp only [Prod.map, Prod.mk.injEq] at he'
      obtain ⟨hp, hr⟩ := mem_of_mem_cyclicPairs hpr
      rw [e_eq_iff e he (hcv p hp).1 (hcv p hp).2] at he'
      rw [e_eq_iff e he (hcv r hr).1 (hcv r hr).2] at he'
      rw [← he'.1, ← he'.2]; exact hpr
    · intro h
      exact ⟨_, h, by simp [Prod.map, (e_eq_iff e he (by omega) (by omega) _).mpr rfl]⟩
  have hlen : 2 ≤ l.length := by
    rw [hl', List.length_map, hl.length _ hF, hn]; norm_num
  have hreal : ∀ a b : Fin 12, a ≠ f → b ≠ f → a ≠ b →
      ({f, a, b} ∈ (m.triples.map (tri e)).toFinset ↔
        m.isReal ((f : ℕ) + 1) ((a : ℕ) + 1) ((b : ℕ) + 1) = true) := by
    intro a b ha hb hab
    rw [isReal_iff]
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨t, ht, htr⟩
      refine ⟨t, ht, ?_, ?_, ?_⟩ <;> rw [← mem_tri e he (hok t ht), htr] <;> simp
    · rintro ⟨t, ht, h1, h2, h3⟩
      refine ⟨t, ht, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> rw [mem_tri e he (hok t ht)] <;> assumption
      · rw [tri_card e he (hok t ht), Finset.card_eq_three.mpr ⟨f, a, b, Ne.symm ha,
          Ne.symm hb, hab, rfl⟩]
  refine ⟨l.formPerm, ?_, ?_⟩
  · have : {x | x ≠ f} = {a | a ∈ l} := by ext x; simp [hmeml]
    rw [this]; exact hlnd.isCycleOn_formPerm
  intro a b ha hb
  by_cases hab : a = b
  · subst hab
    have hne := (List.formPerm_apply_mem_ne_self_iff l hlnd a ((hmeml a).mpr ha)).mpr hlen
    simp only [hne, or_self, iff_false]
    simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
    intro t ht htr
    have h3 := tri_card e he (hok t ht)
    rw [htr, Finset.insert_eq_of_mem (Finset.mem_singleton_self a)] at h3
    have := Finset.card_le_two (a := f) (b := a)
    omega
  rw [hpair a b ha, hpair b a hb, hreal a b ha hb hab]
  constructor
  · intro hr
    have hfa : m.IsFace ((a : ℕ) + 1) := by simp only [IsFace, hn]; omega
    have hfb : m.IsFace ((b : ℕ) + 1) := by simp only [IsFace, hn]; omega
    have hc := (hl.corner _ _ _ hF hfa hfb (fun h => hab (Fin.ext (by omega)))
      (fun h => ha (Fin.ext (by omega))) (fun h => hb (Fin.ext (by omega))) hr).1
    rw [cornerPair_eq, pairIn] at hc
    split at hc
    · exact Or.inl hc
    · exact Or.inr hc
  · rintro (h | h)
    · exact (hl.pair _ _ _ hF h).1
    · have := (hl.pair _ _ _ hF h).1
      rw [isReal_iff] at this ⊢
      obtain ⟨t, ht, h1, h2, h3⟩ := this
      exact ⟨t, ht, h1, h3, h2⟩

end K12.OfData

namespace K12

/-- The encoder's maps have twelve faces. -/
theorem maps59_n (k : Fin 59) : (Encode.maps59 k).n = 12 := by
  revert k; decide +kernel

/-- The encoder's maps pass the structural check `wellFormedB`. -/
theorem maps59_wellFormedB (k : Fin 59) : (Encode.maps59 k).wellFormedB = true := by
  have hw := List.all_eq_true.mp Encode.mapList_wellFormedB
  unfold Encode.maps59
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [Encode.mapList])]
  exact hw _ (List.getElem_mem _)

end K12
