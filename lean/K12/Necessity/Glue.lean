import K12.Necessity.LinkDir
import K12.Bridge.Adjacency
import K12.Encode.SpecInterface
import K12.Maps.OfData

/-!
# Glue between a neighbourly map and the encoder's map data

`Necessity.Glue T m` records how a `NeighbourlyMap 12` and the encoder's `MapData` describe the
same map, with label `a : Fin 12` the encoder's face `a + 1` (as `K12.mapOf` does): the hypotheses
are what the encoder's kernel checks and `mem_mapOf_triples` provide for the 59 maps.
From them:

* `Glue.isReal_iff`: real vertices are the triples of `T`;
* `Glue.endPair_eq`: `Ends(f,a)` of the encoder is `T.ends f a`, as an increasing pair;
* **the link convention** `Glue.linkSucc_eq`: the encoder's link successor of `a + 1` in the link
  of `f + 1` is `T.linkPerm f a + 1` (both traversals start at the least other label and go to the
  smaller neighbour; the encoder's direction is the kernel check `linkDirB`);
  `Glue.linkStart_eq`: the two traversals start at the same face.

The lemmas on cyclic pairs of lists and `List.formPerm` are those of `K12/Maps/OfData.lean`.
-/

namespace K12.Necessity

open Encode Encode.MapData

/-- The link between a neighbourly map `T` on the labels `Fin 12` and the encoder's map data `m`
on the faces `1..12` (label `a` is face `a + 1`). -/
structure Glue (T : NeighbourlyMap 12) (m : MapData) : Prop where
  n_eq : m.n = 12
  wf : m.WellFormed
  link : m.LinkOk
  dir : m.linkDirB = true
  ok : ∀ t ∈ m.triples, 0 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 ≤ 12
  triples : ∀ a b c : Fin 12, {a, b, c} ∈ T.triples ↔
    ∃ t ∈ m.triples, ({t.1, t.2.1, t.2.2} : Finset ℕ) = {a.val + 1, b.val + 1, c.val + 1}

/-- Decoding of a face `u ∈ 1..12` to its label `u - 1`. -/
def lab (u : ℕ) : Fin 12 := ⟨(u - 1) % 12, Nat.mod_lt _ (by norm_num)⟩

@[simp] theorem lab_succ (a : Fin 12) : lab ((a : ℕ) + 1) = a := by
  apply Fin.ext; simp [lab, Nat.mod_eq_of_lt a.isLt]

theorem lab_val {u : ℕ} (h1 : 1 ≤ u) (h2 : u ≤ 12) : (lab u : ℕ) + 1 = u := by
  simp only [lab]; rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem succ_inj {a b : Fin 12} : (a : ℕ) + 1 = (b : ℕ) + 1 ↔ a = b := by
  rw [Nat.add_right_cancel_iff, Fin.val_inj]

/-- Distinctness of labels transfers to faces. -/
theorem succ_ne {a b : Fin 12} (h : a ≠ b) : (a : ℕ) + 1 ≠ (b : ℕ) + 1 :=
  fun e => h (succ_inj.mp e)

theorem succ_lt_succ_iff {a b : Fin 12} : (a : ℕ) + 1 < (b : ℕ) + 1 ↔ a < b := by
  rw [Nat.add_lt_add_iff_right, Fin.val_fin_lt]

/-! Cyclic pairs of a list: `K12.OfData.cyc` and its lemmas (`K12/Maps/OfData.lean`). -/

open K12.OfData (cyc cyclicPairs_eq)

/-- A triple of a neighbourly map has three distinct labels. -/
theorem ne_of_mem_triples {T : NeighbourlyMap 12} {a b c : Fin 12} (h : {a, b, c} ∈ T.triples) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c :=
  Bridge.card_triple_eq_three.mp (T.card_eq_three _ h)

/-- A face of a vertex triple is one of its entries. -/
theorem mem_of_triHas {t : ℕ × ℕ × ℕ} {u : ℕ} (h : triHas t u = true) :
    u ∈ ({t.1, t.2.1, t.2.2} : Finset ℕ) := by
  simp only [triHas, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h
  · rw [← h]; exact Finset.mem_insert_self _ _
  · rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _))

theorem triHas_of_mem {t : ℕ × ℕ × ℕ} {u : ℕ} (h : u ∈ ({t.1, t.2.1, t.2.2} : Finset ℕ)) :
    triHas t u = true := by
  simp only [triHas, Bool.or_eq_true, beq_iff_eq]
  rcases Finset.mem_insert.mp h with h | h
  · exact Or.inl (Or.inl h.symm)
  rcases Finset.mem_insert.mp h with h | h
  · exact Or.inl (Or.inr h.symm)
  · exact Or.inr (Finset.mem_singleton.mp h).symm

namespace Glue

variable {T : NeighbourlyMap 12} {m : MapData} (hg : Glue T m)
include hg

theorem isFace (a : Fin 12) : m.IsFace ((a : ℕ) + 1) := by
  simp only [IsFace, hg.n_eq]; omega

theorem exists_of_isFace {u : ℕ} (hu : m.IsFace u) : ∃ a : Fin 12, (a : ℕ) + 1 = u := by
  simp only [IsFace, hg.n_eq] at hu
  exact ⟨lab u, lab_val hu.1 hu.2⟩

/-- Real vertices of the encoder are the triples of `T`. -/
theorem isReal_iff {a b c : Fin 12} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    m.isReal ((a : ℕ) + 1) ((b : ℕ) + 1) ((c : ℕ) + 1) = true ↔ {a, b, c} ∈ T.triples := by
  rw [hg.triples, MapData.isReal_iff]
  have h3 : ({(a : ℕ) + 1, (b : ℕ) + 1, (c : ℕ) + 1} : Finset ℕ).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, succ_ne hab, succ_ne hac, succ_ne hbc, rfl⟩
  constructor
  · rintro ⟨t, ht, h1, h2, h3'⟩
    refine ⟨t, ht, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact mem_of_triHas h1
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact mem_of_triHas h2
      rw [Finset.mem_singleton.mp hu]
      exact mem_of_triHas h3'
    · exact le_of_le_of_eq Finset.card_le_three h3.symm
  · rintro ⟨t, ht, he⟩
    have hm : ∀ u, u ∈ ({t.1, t.2.1, t.2.2} : Finset ℕ) → triHas t u = true := fun u hu =>
      triHas_of_mem hu
    rw [he] at hm
    exact ⟨t, ht, hm _ (Finset.mem_insert_self _ _),
      hm _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
      hm _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩

/-- `Ends(f,a)` of the encoder, as an increasing pair, is `T.ends f a`. -/
theorem endPair_eq {f a : Fin 12} (hfa : f ≠ a) :
    ∃ z₀ z₁ : Fin 12, m.endPair ((f : ℕ) + 1) ((a : ℕ) + 1) = ((z₀ : ℕ) + 1, (z₁ : ℕ) + 1) ∧
      z₀ < z₁ ∧ T.ends f a = {z₀, z₁} := by
  have ha : a ≠ f := Ne.symm hfa
  have hσ := T.linkPerm_isCycleOn f
  set u₁ := T.linkPerm f a
  set u₂ := (T.linkPerm f)⁻¹ a
  have hends := T.ends_eq ha
  have h1f : u₁ ≠ f := hσ.1.mapsTo ha
  have h2f : u₂ ≠ f := T.linkPerm_inv_ne ha
  have h12 : u₁ ≠ u₂ := by
    intro e
    apply NeighbourlyMap.apply_apply_ne_of_isCycleOn T.four_le hσ ha
    change T.linkPerm f u₁ = a
    rw [e]; simp [u₂]
  -- the two ends are real vertices with `f, a`
  have hmem : ∀ u ∈ T.ends f a, {f, a, u} ∈ T.triples := by
    intro u hu
    simpa [NeighbourlyMap.ends] using hu
  have hreal : ∀ u ∈ T.ends f a, (u : ℕ) + 1 = (m.endPair ((f : ℕ) + 1) ((a : ℕ) + 1)).1 ∨
      (u : ℕ) + 1 = (m.endPair ((f : ℕ) + 1) ((a : ℕ) + 1)).2 := by
    intro u hu
    obtain ⟨-, hfu, hau⟩ := ne_of_mem_triples (hmem u hu)
    exact (hg.wf.ends _ _ _ (hg.isFace f) (hg.isFace a) (hg.isFace u) (succ_ne hfa)
      (succ_ne (Ne.symm hfu)) (succ_ne (Ne.symm hau))).mp ((hg.isReal_iff hfa hfu hau).mpr
        (hmem u hu))
  have hu₁ : u₁ ∈ T.ends f a := by rw [hends]; exact Finset.mem_insert_self _ _
  have hu₂ : u₂ ∈ T.ends f a := by
    rw [hends]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  -- `endPair` is increasing
  have hle : (m.endPair ((f : ℕ) + 1) ((a : ℕ) + 1)).1 ≤
      (m.endPair ((f : ℕ) + 1) ((a : ℕ) + 1)).2 := by
    unfold MapData.endPair
    split <;> simp
  rcases lt_or_gt_of_ne h12 with hlt | hlt
  · refine ⟨u₁, u₂, ?_, hlt, by rw [hends]⟩
    have hv := succ_lt_succ_iff.mpr hlt
    rcases hreal u₁ hu₁ with e1 | e1 <;> rcases hreal u₂ hu₂ with e2 | e2 <;>
      (ext <;> simp only <;> omega)
  · refine ⟨u₂, u₁, ?_, hlt, by rw [hends, Finset.pair_comm]⟩
    have hv := succ_lt_succ_iff.mpr hlt
    rcases hreal u₁ hu₁ with e1 | e1 <;> rcases hreal u₂ hu₂ with e2 | e2 <;>
      (ext <;> simp only <;> omega)

/-! ### The link convention -/

/-- The smallest face other than `f + 1` is `T.linkStart f + 1`. -/
theorem cutPoint_eq (f : Fin 12) : m.cutPoint ((f : ℕ) + 1) = (T.linkStart f : ℕ) + 1 := by
  have hf : m.faces = List.range' 1 12 := by rw [MapData.faces, hg.n_eq]
  have hs : (T.linkStart f : ℕ) = if (f : ℕ) = 0 then 1 else 0 := by
    unfold NeighbourlyMap.linkStart; split <;> rfl
  unfold MapData.cutPoint
  rw [hf, hs]
  clear hs hg
  revert f
  decide

theorem linkStart_eq (f : Fin 12) : m.linkStart ((f : ℕ) + 1) = (T.linkStart f : ℕ) + 1 := by
  rw [Sound.linkStart_eq, hg.cutPoint_eq]

/-- The link list of `f + 1`, decoded to labels. -/
def decLink (m : MapData) (f : Fin 12) : List (Fin 12) := (m.linkCycle ((f : ℕ) + 1)).map lab

theorem link_faces {f : Fin 12} {u : ℕ} (hu : u ∈ m.linkCycle ((f : ℕ) + 1)) :
    1 ≤ u ∧ u ≤ 12 := by
  have := ((hg.link.mem _ u (hg.isFace f)).mp hu).1
  simpa only [IsFace, hg.n_eq] using this

theorem mem_link_iff (f x : Fin 12) : (x : ℕ) + 1 ∈ m.linkCycle ((f : ℕ) + 1) ↔ x ≠ f := by
  rw [hg.link.mem _ _ (hg.isFace f)]
  exact ⟨fun h e => h.2 (by rw [e]), fun h => ⟨hg.isFace x, succ_ne h⟩⟩

theorem decLink_nodup (f : Fin 12) : (decLink m f).Nodup :=
  (hg.link.nodup _ (hg.isFace f)).map_on fun s hs t ht h => by
    rw [← lab_val (hg.link_faces hs).1 (hg.link_faces hs).2,
      ← lab_val (hg.link_faces ht).1 (hg.link_faces ht).2, h]

theorem mem_decLink (f x : Fin 12) : x ∈ decLink m f ↔ x ≠ f := by
  rw [← hg.mem_link_iff, decLink, List.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩; rwa [lab_val (hg.link_faces hu).1 (hg.link_faces hu).2]
  · intro h; exact ⟨_, h, lab_succ x⟩

theorem decLink_length (f : Fin 12) : (decLink m f).length = 11 := by
  rw [decLink, List.length_map, hg.link.length _ (hg.isFace f), hg.n_eq]

/-- `(a, b)` is consecutive in the decoded link iff `(a+1, b+1)` is consecutive in the encoder's. -/
theorem mem_cyc_decLink (f a b : Fin 12) :
    (a, b) ∈ cyc (decLink m f) ↔ ((a : ℕ) + 1, (b : ℕ) + 1) ∈ cyc (m.linkCycle ((f : ℕ) + 1)) := by
  rw [decLink, OfData.cyclicPairs_map, List.mem_map]
  constructor
  · rintro ⟨⟨p, r⟩, hpr, he⟩
    simp only [Prod.map, Prod.mk.injEq] at he
    obtain ⟨hp, hr⟩ := OfData.mem_of_mem_cyclicPairs hpr
    rw [← he.1, ← he.2, lab_val (hg.link_faces hp).1 (hg.link_faces hp).2,
      lab_val (hg.link_faces hr).1 (hg.link_faces hr).2]
    exact hpr
  · intro h
    exact ⟨_, h, by simp [Prod.map]⟩

/-- The cyclic permutation of the decoded link of `f`. -/
def τ (m : MapData) (f : Fin 12) : Equiv.Perm (Fin 12) := (decLink m f).formPerm

theorem τ_isCycleOn (f : Fin 12) : (τ m f).IsCycleOn {x | x ≠ f} := by
  have : {x | x ≠ f} = {a | a ∈ decLink m f} := by ext x; simp [hg.mem_decLink]
  rw [this]; exact (hg.decLink_nodup f).isCycleOn_formPerm

theorem τ_apply_iff (f a b : Fin 12) (ha : a ≠ f) :
    τ m f a = b ↔ ((a : ℕ) + 1, (b : ℕ) + 1) ∈ cyc (m.linkCycle ((f : ℕ) + 1)) := by
  rw [← hg.mem_cyc_decLink, OfData.mem_cyclicPairs_iff_formPerm (hg.decLink_nodup f),
    and_iff_right ((hg.mem_decLink f a).mpr ha)]
  rfl

theorem τ_adj (f a b : Fin 12) (ha : a ≠ f) (hb : b ≠ f) :
    {f, a, b} ∈ T.triples ↔ τ m f a = b ∨ τ m f b = a := by
  by_cases hab : a = b
  · subst hab
    have hne := (List.formPerm_apply_mem_ne_self_iff _ (hg.decLink_nodup f) a
      ((hg.mem_decLink f a).mpr ha)).mpr (by rw [hg.decLink_length]; norm_num)
    simp only [τ, hne, or_self, iff_false]
    intro h
    exact (ne_of_mem_triples h).2.2 rfl
  rw [hg.τ_apply_iff f a b ha, hg.τ_apply_iff f b a hb, ← hg.isReal_iff (Ne.symm ha) (Ne.symm hb)
    hab]
  constructor
  · intro hr
    have hc := (hg.link.corner _ _ _ (hg.isFace f) (hg.isFace a) (hg.isFace b) (succ_ne hab)
      (succ_ne ha) (succ_ne hb) hr).1
    rw [cornerPair_eq, pairIn] at hc
    split at hc
    · exact Or.inl hc
    · exact Or.inr hc
  · rintro (h | h)
    · exact (hg.link.pair _ _ _ (hg.isFace f) h).1
    · have := (hg.link.pair _ _ _ (hg.isFace f) h).1
      rw [MapData.isReal_iff] at this ⊢
      obtain ⟨t, ht, h1, h2, h3⟩ := this
      exact ⟨t, ht, h1, h3, h2⟩

/-- The encoder traverses the link of `f + 1` from the start to the smaller neighbour. -/
theorem τ_start_lt (f : Fin 12) : τ m f (T.linkStart f) < (τ m f)⁻¹ (T.linkStart f) := by
  set l := decLink m f
  have hnd := hg.decLink_nodup f
  have hlen : l.length = 11 := hg.decLink_length f
  set c := m.linkCycle ((f : ℕ) + 1) with hc
  have hclen : c.length = 11 := by rw [hc, hg.link.length _ (hg.isFace f), hg.n_eq]
  have hl : ∀ i (h : i < 11), l[i]'(by omega) = lab (c[i]'(by omega)) := by
    intro i h; simp [l, decLink, c]
  -- the start
  have h0 : l[0]'(by omega) = T.linkStart f := by
    rw [hl 0 (by norm_num)]
    have hs : c.headD 0 = (T.linkStart f : ℕ) + 1 := by
      rw [← hg.linkStart_eq]; rfl
    have : c[0]'(by omega) = (T.linkStart f : ℕ) + 1 := by
      rw [← hs, List.headD_eq_head?_getD, List.head?_eq_getElem?,
        List.getElem?_eq_getElem (by omega)]
      rfl
    rw [this, lab_succ]
  have hτ1 : τ m f (T.linkStart f) = l[1]'(by omega) := by
    rw [← h0]; show l.formPerm _ = _
    simpa [hlen] using List.formPerm_apply_getElem l hnd 0 (by omega)
  have hτ10 : (τ m f)⁻¹ (T.linkStart f) = l[10]'(by omega) := by
    rw [Equiv.Perm.inv_eq_iff_eq, ← h0]
    show _ = l.formPerm _
    have := List.formPerm_apply_getElem l hnd 10 (by omega)
    simp only [hlen] at this
    exact this.symm
  rw [hτ1, hτ10, hl 1 (by norm_num), hl 10 (by norm_num)]
  -- the direction check
  have hd : c.getD 1 0 < c.getLastD 0 := by
    have := List.all_eq_true.mp hg.dir ((f : ℕ) + 1) ((Sound.mem_faces m).mpr (hg.isFace f))
    simpa [c] using this
  have e1 : c.getD 1 0 = c[1]'(by omega) := by simp [List.getD_eq_getElem?_getD, hclen]
  have e10 : c.getLastD 0 = c[10]'(by omega) := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
    simp [hclen]
  rw [e1, e10] at hd
  have m1 := hg.link_faces (f := f) (List.getElem_mem (show 1 < c.length by omega))
  have m10 := hg.link_faces (f := f) (List.getElem_mem (show 10 < c.length by omega))
  rw [Fin.lt_def]
  have := lab_val m1.1 m1.2
  have := lab_val m10.1 m10.2
  omega

/-- **The link convention**: on the labels other than `f`, the encoder's cyclic order of the link
of `f + 1` is `T.linkPerm f`. -/
theorem τ_eq_linkPerm (f x : Fin 12) (hx : x ≠ f) : τ m f x = T.linkPerm f x :=
  T.linkPerm_unique f (τ m f) (hg.τ_isCycleOn f) (hg.τ_adj f) (hg.τ_start_lt f) x hx

/-- The encoder's link successor of `a + 1` in the link of `f + 1` is `T.linkPerm f a + 1`. -/
theorem linkSucc_eq (f a : Fin 12) (ha : a ≠ f) :
    m.linkSucc ((f : ℕ) + 1) ((a : ℕ) + 1) = some ((T.linkPerm f a : ℕ) + 1) := by
  have h := (hg.τ_apply_iff f a (T.linkPerm f a) ha).mp (hg.τ_eq_linkPerm f a ha)
  rw [← cyclicPairs_eq] at h
  exact (hg.link.pair _ _ _ (hg.isFace f) h).2

end Glue

end K12.Necessity
