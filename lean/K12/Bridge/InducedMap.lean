module

public import K12.Bridge.Combinatorics
/-!
# The induced neighbourly map of a `SurfaceN` (paper: lem:inducedmap)

The vertices of `S.toMap hn` are the 3-sets of faces with a common point (`cornerTriples`). By
`SurfaceN.corner_iff` these are the triples `{f, a, b}` such that `E(f,a)` and `E(f,b)` are
consecutive sides of `f`; (M1) counts the two sides next to `E(i,j)` in the polygon of `i`, and
the link permutation of (M2) is `linkNext f`, the face owning the side after `E(f,a)`.
-/

@[expose] public section

noncomputable section

namespace K12

open Polygon Set

namespace SurfaceN

variable {n : ℕ} (S : SurfaceN n)

open scoped Classical in
/-- The 3-sets of faces with a common point (the vertices of the induced map). -/
def cornerTriples : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun t => t.card = 3 ∧ ∃ x, ∀ f ∈ t, x ∈ S.face f

theorem mem_cornerTriples {t : Finset (Fin n)} :
    t ∈ S.cornerTriples ↔ t.card = 3 ∧ ∃ x, ∀ f ∈ t, x ∈ S.face f := by
  simp [cornerTriples]

theorem triple_mem_cornerTriples {a b c : Fin n} :
    {a, b, c} ∈ S.cornerTriples ↔
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ x, x ∈ S.face a ∧ x ∈ S.face b ∧ x ∈ S.face c := by
  rw [mem_cornerTriples, Bridge.card_triple_eq_three]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, and_assoc]

/-! ### The link permutation -/

/-- `linkNext f a` is the face owning the side of `f` after `E(f,a)`; it fixes `f`. -/
def linkNext (f : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.Perm.ofSubtype (((S.sideEquiv f).trans (finRotate _)).trans (S.sideEquiv f).symm)

variable {S}

theorem linkNext_apply {f a : Fin n} (ha : a ≠ f) :
    S.linkNext f a = ((S.sideEquiv f).symm (finRotate _ (S.side f ⟨a, ha⟩)) : Fin n) := by
  exact Equiv.Perm.ofSubtype_apply_of_mem (p := fun g : Fin n => g ≠ f) _ ha

theorem linkNext_ne {f a : Fin n} (ha : a ≠ f) : S.linkNext f a ≠ f := by
  rw [linkNext_apply ha]
  exact ((S.sideEquiv f).symm _).prop

theorem side_symm_apply {f : Fin n} (x : Fin (S.nv f)) {h} :
    S.side f ⟨((S.sideEquiv f).symm x : Fin n), h⟩ = x := by
  rw [← sideEquiv_apply, Subtype.coe_eta, Equiv.apply_symm_apply]

theorem eq_symm_iff {f b : Fin n} (hb : b ≠ f) (x : Fin (S.nv f)) :
    ((S.sideEquiv f).symm x : Fin n) = b ↔ S.side f ⟨b, hb⟩ = x := by
  rw [← sideEquiv_apply, ← Equiv.eq_symm_apply, ← Subtype.coe_inj]
  exact eq_comm

theorem linkNext_eq_iff {f a b : Fin n} (ha : a ≠ f) (hb : b ≠ f) :
    S.linkNext f a = b ↔ S.side f ⟨b, hb⟩ = finRotate _ (S.side f ⟨a, ha⟩) := by
  rw [linkNext_apply ha, eq_symm_iff hb]

theorem side_linkNext {f a : Fin n} (ha : a ≠ f) :
    S.side f ⟨S.linkNext f a, linkNext_ne ha⟩ = finRotate _ (S.side f ⟨a, ha⟩) :=
  (linkNext_eq_iff ha (linkNext_ne ha)).mp rfl

theorem linkNext_pow_apply {f a : Fin n} (ha : a ≠ f) (k : ℕ) :
    (S.linkNext f ^ k) a =
      ((S.sideEquiv f).symm ((finRotate _ ^ k) (S.side f ⟨a, ha⟩)) : Fin n) := by
  induction k with
  | zero =>
    simp only [pow_zero, Equiv.Perm.one_apply]
    rw [eq_comm, eq_symm_iff ha]
  | succ k ih =>
    have hk : (S.linkNext f ^ k) a ≠ f := by rw [ih]; exact ((S.sideEquiv f).symm _).prop
    rw [pow_succ', Equiv.Perm.mul_apply, linkNext_apply hk, pow_succ', Equiv.Perm.mul_apply]
    congr 3
    simp only [ih, side_symm_apply]

variable (S)

theorem linkNext_isCycleOn (f : Fin n) : (S.linkNext f).IsCycleOn {x | x ≠ f} := by
  refine ⟨⟨fun a ha => linkNext_ne ha, (S.linkNext f).injective.injOn, fun b hb => ?_⟩,
    fun a ha b hb => ?_⟩
  · have hb : b ≠ f := hb
    refine ⟨((S.sideEquiv f).symm ((finRotate _).symm (S.side f ⟨b, hb⟩)) : Fin n),
      ((S.sideEquiv f).symm _).prop, ?_⟩
    rw [linkNext_apply ((S.sideEquiv f).symm _).prop, side_symm_apply, Equiv.apply_symm_apply,
      eq_symm_iff hb]
  · have ha : a ≠ f := ha
    have hb : b ≠ f := hb
    refine ⟨((S.side f ⟨b, hb⟩ - S.side f ⟨a, ha⟩ : Fin (S.nv f)) : ℕ), ?_⟩
    rw [zpow_natCast, linkNext_pow_apply ha, eq_symm_iff hb]
    have : NeZero (S.nv f) := ⟨(S.side f ⟨a, ha⟩).pos.ne'⟩
    apply Fin.ext
    rw [Fin.coe_finRotate_pow, ← Fin.val_add, add_sub_cancel]

variable {S}

/-! ### (M1) and (M2) -/

/-- (M2): the link of `f` is the cycle graph of `linkNext f`. -/
theorem triple_mem_iff_linkNext (hn : 4 ≤ n) {f a b : Fin n} (ha : a ≠ f) (hb : b ≠ f) :
    {f, a, b} ∈ S.cornerTriples ↔ S.linkNext f a = b ∨ S.linkNext f b = a := by
  rw [linkNext_eq_iff ha hb, linkNext_eq_iff hb ha]
  by_cases hab : a = b
  · subst hab
    have h2 : 2 ≤ S.nv f := by have := S.three_le_nv hn f; omega
    rw [triple_mem_cornerTriples]
    constructor
    · rintro ⟨-, -, h, -⟩
      exact absurd rfl h
    · rintro (h | h) <;> exact absurd h.symm (Bridge.finRotate_ne_self h2 _)
  · rw [triple_mem_cornerTriples,
      S.corner_iff ha hb hab (S.isSide_side f ⟨a, ha⟩) (S.isSide_side f ⟨b, hb⟩)]
    simp only [ne_eq, ha.symm, hb.symm, hab, not_false_eq_true, true_and]

/-- (M1): `{i, j}` lies in exactly two corner triples. -/
theorem card_filter_pair (hn : 4 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    (S.cornerTriples.filter (fun t => i ∈ t ∧ j ∈ t)).card = 2 := by
  have hji : j ≠ i := hij.symm
  have h3 := S.three_le_nv hn i
  set e := S.sideEquiv i
  set s := S.side i ⟨j, hji⟩
  set k1 : Fin n := ((e.symm (finRotate _ s) : {g // g ≠ i}) : Fin n) with hk1def
  set k2 : Fin n := ((e.symm ((finRotate _).symm s) : {g // g ≠ i}) : Fin n) with hk2def
  have hk1 : k1 ≠ i := (e.symm _).prop
  have hk2 : k2 ≠ i := (e.symm _).prop
  have hs1 : finRotate _ s ≠ s := Bridge.finRotate_ne_self (by omega) s
  have key : ∀ k, {i, j, k} ∈ S.cornerTriples ↔ k = k1 ∨ k = k2 := by
    intro k
    by_cases hki : k = i
    · subst hki
      constructor
      · intro h
        exact absurd rfl (S.triple_mem_cornerTriples.mp h).2.1
      · rintro (h | h)
        exacts [absurd h.symm hk1, absurd h.symm hk2]
    by_cases hkj : k = j
    · subst hkj
      constructor
      · intro h
        exact absurd rfl (S.triple_mem_cornerTriples.mp h).2.2.1
      · rintro (h | h) <;> exfalso
        · exact hs1 ((eq_symm_iff hji _).mp h.symm).symm
        · have h' : s = (finRotate _).symm s := (eq_symm_iff hji _).mp h.symm
          exact hs1 ((congrArg (finRotate _) h').trans (Equiv.apply_symm_apply _ _))
    rw [triple_mem_cornerTriples,
      S.corner_iff hji hki (Ne.symm hkj) (S.isSide_side i ⟨j, hji⟩) (S.isSide_side i ⟨k, hki⟩)]
    simp only [ne_eq, hij, Ne.symm hki, Ne.symm hkj, not_false_eq_true, true_and]
    have e1 : k = k1 ↔ S.side i ⟨k, hki⟩ = finRotate _ s := by
      rw [hk1def, eq_comm]
      exact eq_symm_iff hki _
    have e2 : k = k2 ↔ s = finRotate _ (S.side i ⟨k, hki⟩) := by
      rw [hk2def, eq_comm, eq_symm_iff hki, Equiv.eq_symm_apply, eq_comm]
    rw [e1, e2]
  have hfilter : S.cornerTriples.filter (fun t => i ∈ t ∧ j ∈ t) = {{i, j, k1}, {i, j, k2}} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨ht, hi, hj⟩
      obtain ⟨k, rfl⟩ := Bridge.exists_eq_triple ((S.mem_cornerTriples.mp ht).1) hi hj hij
      rcases (key k).mp ht with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    · rintro (rfl | rfl)
      · exact ⟨(key _).mpr (.inl rfl), by simp, by simp⟩
      · exact ⟨(key _).mpr (.inr rfl), by simp, by simp⟩
  rw [hfilter, Finset.card_pair]
  intro h
  have hmem : k1 ∈ ({i, j, k2} : Finset (Fin n)) := h ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h' | h' | h'
  · exact hk1 h'
  · exact hs1 ((eq_symm_iff hji _).mp h').symm
  · have h'' := e.symm.injective (Subtype.ext h')
    apply Bridge.finRotate_finRotate_ne h3 s
    rw [h'', Equiv.apply_symm_apply]

variable (S) in
/-- **The induced map** (paper: lem:inducedmap): the triples of faces with a common point form a
neighbourly map. -/
def toMap (hn : 4 ≤ n) : NeighbourlyMap n where
  four_le := hn
  triples := S.cornerTriples
  card_eq_three _ ht := (S.mem_cornerTriples.mp ht).1
  m1 _ _ hij := card_filter_pair hn hij
  m2 f := ⟨S.linkNext f, S.linkNext_isCycleOn f, fun _ _ ha hb => triple_mem_iff_linkNext hn ha hb⟩

@[simp] theorem toMap_triples (hn : 4 ≤ n) : (S.toMap hn).triples = S.cornerTriples := rfl

end SurfaceN

end K12

end

end
