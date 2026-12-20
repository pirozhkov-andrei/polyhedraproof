import K12.Cases.Bits
import K12.Cases.Oriented
import K12.Maps.OfData
import K12.Encode.WellFormed

/-!
# Soundness of the case-list checker (paper thm:59, "Recomputing the representatives")

`check_sound`: if the checker accepts a certificate from a table `t`, then every map `T` with a
minimal orientation `O` that agrees with `t` is a relabelling of one of the 59 maps. The
argument is the paper's: placing a triple of `O` keeps the agreement, the true third label of a
branching pair passes the validity test (an ordered pair is covered once; a link cycle shorter
than 11 contradicts lem:oriented), a pruned flag would have a smaller key than the standard flag
(contradicting minimality), and a complete table *is* the orientation, whose triples are those
of the map; the leaf witness then relabels them onto the release's map.
-/

namespace K12.Cases

open NeighbourlyMap Encode Encode.MapData

/-- Decoding of the encoder's faces (as `K12.encLabel`). -/
def dec (a : ℕ) : Fin 12 := Fin.ofNat 12 (a - 1)

theorem dec_spec (a : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ 12) : (dec a : ℕ) + 1 = a := by
  simp only [dec, Fin.val_ofNat]; omega

/-- The conclusion for a map: it is a relabelling of map `k` of the release. -/
def CaseGoal (T : NeighbourlyMap 12) : Prop :=
  ∃ (k : Fin 59) (π : Equiv.Perm (Fin 12)),
    (T.relabel π).triples = ((Encode.maps59 k).triples.map (OfData.tri dec)).toFinset

/-- Table `d` of `t` records facts of the relation `P`. -/
def TableAgrees (t d : ℕ) (P : Fin 12 → Fin 12 → Fin 12 → Prop) : Prop :=
  ∀ v x y : ℕ, (hv : v < 12) → (hx : x < 12) → get t (idx d v x) = y + 1 →
    ∃ hy : y < 12, P ⟨v, hv⟩ ⟨x, hx⟩ ⟨y, hy⟩

/-- The table agrees with the orientation `O`: successors in table `0`, predecessors (the
successors of the reversed orientation) in table `1`. -/
def Agrees (t : ℕ) (O : Fin 12 → Fin 12 → Fin 12 → Prop) : Prop :=
  TableAgrees t 0 O ∧ TableAgrees t 1 (orev O)

/-- What a table certifies: every map with a minimal orientation agreeing with it is one of the
59. -/
def SoundAt (t : ℕ) : Prop :=
  ∀ (T : NeighbourlyMap 12) (O : Fin 12 → Fin 12 → Fin 12 → Prop), T.IsOrientation O →
    Minimal T O → Agrees t O → CaseGoal T

/-! ### Placing triples -/

theorem get_cases (t i : ℕ) : get t i = 0 ∨ ∃ y, get t i = y + 1 := by
  rcases Nat.eq_zero_or_pos (get t i) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨get t i - 1, by omega⟩

theorem agrees_zero {O : Fin 12 → Fin 12 → Fin 12 → Prop} : Agrees 0 O :=
  ⟨fun v x y _ _ h => by rw [get_zero] at h; omega,
   fun v x y _ _ h => by rw [get_zero] at h; omega⟩

section Place

variable {T : NeighbourlyMap 12} {O : Fin 12 → Fin 12 → Fin 12 → Prop} (hO : T.IsOrientation O)
include hO

theorem place1_agrees {t : ℕ} (ht : Agrees t O) {v p q : Fin 12} (h : O v p q) :
    Agrees (place1 t v p q) O := by
  have hq : (q : ℕ) + 1 < 16 := by omega
  have hp : (p : ℕ) + 1 < 16 := by omega
  -- the old fields are free or already right
  have old0 : get t (idx 0 v p) = 0 ∨ get t (idx 0 v p) = q + 1 := by
    rcases get_cases t (idx 0 v p) with h0 | ⟨y, hy⟩
    · exact Or.inl h0
    · obtain ⟨hy', hO'⟩ := ht.1 v p y v.2 p.2 hy
      have := hO.uniq hO' h
      right; rw [hy]; simp [← this]
  have old1 : get t (idx 1 v q) = 0 ∨ get t (idx 1 v q) = p + 1 := by
    rcases get_cases t (idx 1 v q) with h0 | ⟨y, hy⟩
    · exact Or.inl h0
    · obtain ⟨hy', hO'⟩ := ht.2 v q y v.2 q.2 hy
      -- `O y q v` and `O p q v` (rotations): the pair `(q, v)`
      have h1 : O q v ⟨y, hy'⟩ := hO.rotate _ _ _ hO'
      have h2 : O q v p := hO.rotate _ _ _ (hO.rotate _ _ _ h)
      have := hO.uniq h1 h2
      right; rw [hy]; simp [← this]
  have hi : idx 1 v q ≠ idx 0 v p := by unfold idx; omega
  unfold place1
  constructor
  · intro v' x y hv hx hg
    have hne : idx 0 v' x ≠ idx 1 v q := by unfold idx; omega
    rw [get_put_ne _ _ _ _ hp hne] at hg
    by_cases he : idx 0 v' x = idx 0 v p
    · have hv' : v' = v := by unfold idx at he; omega
      have hx' : x = p := by unfold idx at he; omega
      subst hv' hx'
      rw [get_put_self _ _ _ hq old0] at hg
      have : y = q := by omega
      subst this
      exact ⟨q.2, h⟩
    · rw [get_put_ne _ _ _ _ hq he] at hg
      exact ht.1 v' x y hv hx hg
  · intro v' x y hv hx hg
    by_cases he : idx 1 v' x = idx 1 v q
    · have hv' : v' = v := by unfold idx at he; omega
      have hx' : x = q := by unfold idx at he; omega
      subst hv' hx'
      have old1' : get (put t (idx 0 v p) (q + 1)) (idx 1 v q) = 0 ∨
          get (put t (idx 0 v p) (q + 1)) (idx 1 v q) = p + 1 := by
        rwa [get_put_ne _ _ _ _ hq hi]
      rw [get_put_self _ _ _ hp old1'] at hg
      have : y = p := by omega
      subst this
      exact ⟨p.2, hO.rotate _ _ _ h⟩
    · rw [get_put_ne _ _ _ _ hp he] at hg
      have hne : idx 1 v' x ≠ idx 0 v p := by unfold idx; omega
      rw [get_put_ne _ _ _ _ hq hne] at hg
      exact ht.2 v' x y hv hx hg

theorem place_agrees {t : ℕ} (ht : Agrees t O) {a b c : Fin 12} (h : O a b c) :
    Agrees (place t a b c) O := by
  unfold place
  have h1 := hO.rotate _ _ _ h
  have h2 := hO.rotate _ _ _ h1
  exact place1_agrees hO (place1_agrees hO (place1_agrees hO ht h) h1) h2

theorem agrees_init (hF : Framed O) : Agrees init O := by
  have haux : ∀ k t, k ≤ 10 → Agrees t O → Agrees (initAux k t) O := by
    intro k
    induction k with
    | zero => intro t _ ht; exact ht
    | succ k ih =>
      intro t hk ht
      apply ih _ (by omega)
      have := hF k (by omega)
      have e : (k + 1) % 11 + 1 = k + 2 := by omega
      simp only [e] at this
      exact place_agrees hO ht (a := 0) (b := ⟨k + 1, by omega⟩) (c := ⟨k + 2, by omega⟩) this
  unfold init
  have := hF 10 (by omega)
  exact place_agrees hO (haux 10 0 le_rfl agrees_zero) (a := 0) (b := 11) (c := 1) this

/-! ### The validity test is sound -/

theorem reaches_sound {t : ℕ} (ht : TableAgrees t 0 O) (v : Fin 12) (p : ℕ) :
    ∀ (fuel x : ℕ) (hx : x < 12), (⟨x, hx⟩ : Fin 12) ≠ v → reaches t v p fuel x = true →
      ∃ j ≤ fuel, ((T.olink O v ^ j) ⟨x, hx⟩ : ℕ) = p := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hx _ h
    simp only [reaches, beq_iff_eq] at h
    exact ⟨0, le_rfl, by simpa using h⟩
  | succ fuel ih =>
    intro x hx hxv h
    simp only [reaches, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨hg, hr⟩
    · exact ⟨0, by omega, by simpa using h⟩
    · obtain ⟨y, hy⟩ : ∃ y, get t (idx 0 v x) = y + 1 := ⟨get t (idx 0 v x) - 1, by omega⟩
      rw [hy, Nat.add_sub_cancel] at hr
      obtain ⟨hy', hO'⟩ := ht v x y v.2 hx hy
      have hyv : (⟨y, hy'⟩ : Fin 12) ≠ v := ((hO.ne hO').2.2).symm
      obtain ⟨j, hj, hjp⟩ := ih y hy' hyv hr
      refine ⟨j + 1, by omega, ?_⟩
      rw [pow_succ, Equiv.Perm.mul_apply, (olink_spec hO hxv _).mp hO']
      exact hjp

theorem no_short_cycle {v b c : Fin 12} (hbc : O v b c) {j : ℕ} (hj : j ≤ 9)
    (h : (T.olink O v ^ j) c = b) : False := by
  have hb : b ≠ v := ((hO.ne hbc).1).symm
  have hσ := T.olink_isCycleOn O v
  rw [setOf_ne_eq_coe] at hσ
  have h1 : (T.olink O v ^ (j + 1)) b = b := by
    rw [pow_succ, Equiv.Perm.mul_apply, (olink_spec hO hb _).mp hbc, h]
  have := (hσ.pow_apply_eq (by simpa using hb)).mp h1
  simp at this
  have := Nat.le_of_dvd (by omega) this
  omega

theorem valid_true {t : ℕ} (ht : Agrees t O) {a b c : Fin 12} (h : O a b c) :
    valid t a b c = true := by
  have hd := hO.ne h
  have fok : ∀ {v p q : Fin 12}, O v p q → fieldOk t v p q = true := by
    intro v p q hvpq
    unfold fieldOk
    rcases get_cases t (idx 0 v p) with h0 | ⟨y, hy⟩
    · simp [h0]
    · obtain ⟨hy', hO'⟩ := ht.1 v p y v.2 p.2 hy
      have := hO.uniq hO' hvpq
      simp [hy, ← this]
  have rok : ∀ {v p q : Fin 12}, O v p q → reaches t v p 9 q = false := by
    intro v p q hvpq
    by_contra hr
    simp only [Bool.not_eq_false] at hr
    have hqv : q ≠ v := ((hO.ne hvpq).2.2).symm
    obtain ⟨j, hj, hjp⟩ := reaches_sound hO ht.1 v p 9 q q.2 hqv hr
    exact no_short_cycle hO hvpq hj (Fin.ext hjp)
  have h1 := hO.rotate _ _ _ h
  have h2 := hO.rotate _ _ _ h1
  unfold valid
  simp only [fok h, fok h1, fok h2, rok h, rok h1, rok h2, Bool.and_true, Bool.not_false,
    Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨fun e => hd.2.2 (Fin.ext e).symm, fun e => hd.2.1 (Fin.ext e).symm⟩

end Place

/-! ### Keys read from the table -/

section Keys

variable {T : NeighbourlyMap 12} {P : Fin 12 → Fin 12 → Fin 12 → Prop} (hP : T.IsOrientation P)
include hP

theorem pos_sound {t d : ℕ} (ht : TableAgrees t d P) (v : Fin 12) (w : ℕ) :
    ∀ (fuel x j : ℕ) (hx : x < 12), (⟨x, hx⟩ : Fin 12) ≠ v → pos t d v w fuel x j ≠ 0 →
      ∃ i < fuel, pos t d v w fuel x j = j + i ∧ ((T.olink P v ^ i) ⟨x, hx⟩ : ℕ) = w := by
  intro fuel
  induction fuel with
  | zero => intro x j hx _ h; simp [pos] at h
  | succ fuel ih =>
    intro x j hx hxv h
    unfold pos at h ⊢
    by_cases hxw : x = w
    · subst hxw; exact ⟨0, by omega, by simp, by simp⟩
    · simp only [beq_iff_eq, hxw, ↓reduceIte] at h ⊢
      unfold step at h ⊢
      rcases get_cases t (idx d v x) with h0 | ⟨y, hy⟩
      · simp [h0] at h
      · simp only [hy, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h ⊢
        obtain ⟨hy', hP'⟩ := ht v x y v.2 hx hy
        have hyv : (⟨y, hy'⟩ : Fin 12) ≠ v := ((hP.ne hP').2.2).symm
        obtain ⟨i, hi, he, hw⟩ := ih y (j + 1) hy' hyv h
        refine ⟨i + 1, by omega, by rw [he]; omega, ?_⟩
        rw [pow_succ, Equiv.Perm.mul_apply, (olink_spec hP hxv _).mp hP']
        exact hw

theorem keyAux_prefix {t d : ℕ} (ht : TableAgrees t d P) {v s : Fin 12} (hvs : s ≠ v) :
    ∀ (fuel : ℕ) (w : Fin 12), w ≠ s →
      keyAux t d v s fuel w <+: (List.range fuel).map fun k =>
        opos (T.olink P v) s ((T.olink P s ^ (k + 1)) w) + 1 := by
  intro fuel
  induction fuel with
  | zero => intro w _; simp [keyAux]
  | succ fuel ih =>
    intro w hws
    unfold keyAux
    unfold step
    rcases get_cases t (idx d s w) with h0 | ⟨y, hy⟩
    · simp [h0]
    · obtain ⟨hy', hP'⟩ := ht s w y s.2 w.2 hy
      have hτ : T.olink P s w = ⟨y, hy'⟩ := (olink_spec hP hws _).mp hP'
      have hys : (⟨y, hy'⟩ : Fin 12) ≠ s := ((hP.ne hP').2.2).symm
      simp only [hy, Nat.add_one_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      split
      · exact List.nil_prefix
      · rename_i hp
        obtain ⟨i, hi, he, hw⟩ := pos_sound hP ht v y 11 s 1 s.2 hvs hp
        have hσ := T.olink_isCycleOn P v
        rw [setOf_ne_eq_coe] at hσ
        have hcard : (Finset.univ.erase v).card = 11 := by simp
        have hop : opos (T.olink P v) s ⟨y, hy'⟩ = i :=
          opos_eq hσ (by simpa using hvs) (by omega) (Fin.ext hw)
        refine List.cons_prefix_cons.mpr ⟨?_, ?_⟩
        · rw [he, zero_add, pow_one, hτ, hop]; omega
        · have := ih ⟨y, hy'⟩ hys
          convert this using 2
          funext k
          simp only [Function.comp_apply]
          rw [pow_succ, Equiv.Perm.mul_apply, hτ]

theorem key_prefix {t d : ℕ} (ht : TableAgrees t d P) (ht' : TableAgrees t (1 - d) (orev P))
    {v s : Fin 12} (hvs : s ≠ v) : key t v s d <+: T.keyL P v s := by
  unfold key
  unfold step
  rcases get_cases t (idx (1 - d) v s) with h0 | ⟨u, hu⟩
  · simp [h0]
  · simp only [hu, Nat.add_one_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel]
    obtain ⟨hu', hP'⟩ := ht' v s u v.2 s.2 hu
    -- `orev P v s u = P u s v`, so `P v u s`: `u = σ_v⁻¹ s`
    have h1 : P v ⟨u, hu'⟩ s := hP.rotate _ _ _ (hP.rotate _ _ _ hP')
    have huv : (⟨u, hu'⟩ : Fin 12) ≠ v := (hP.ne h1).1.symm
    have hinv : (T.olink P v)⁻¹ s = ⟨u, hu'⟩ := by
      rw [Equiv.Perm.inv_eq_iff_eq]; exact ((olink_spec hP huv _).mp h1).symm
    have hus : (⟨u, hu'⟩ : Fin 12) ≠ s := (hP.ne h1).2.1
    unfold keyL
    rw [hinv]
    exact keyAux_prefix hP ht hvs 8 ⟨u, hu'⟩ hus

end Keys

theorem encB_lt (K : List ℕ) (h : ∀ x ∈ K, x < 16) : encB K < 16 ^ K.length := by
  induction K with
  | nil => simp [encB]
  | cons x xs ih =>
    simp only [encB, List.length_cons, pow_succ]
    have hx := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    nlinarith

theorem lexLt_sound : ∀ (l₁ l₂ K₁ K₂ : List ℕ), lexLt l₁ l₂ = true → l₁ <+: K₁ → l₂ <+: K₂ →
    K₁.length = K₂.length → (∀ x ∈ K₁, x < 16) → (∀ x ∈ K₂, x < 16) → encB K₁ < encB K₂
  | x :: xs, y :: ys, K₁, K₂, h, h₁, h₂, hl, hb₁, hb₂ => by
    obtain ⟨K₁', rfl⟩ : ∃ K₁', K₁ = x :: K₁' := by
      obtain ⟨r, hr⟩ := h₁; exact ⟨xs ++ r, by rw [← hr]; rfl⟩
    obtain ⟨K₂', rfl⟩ : ∃ K₂', K₂ = y :: K₂' := by
      obtain ⟨r, hr⟩ := h₂; exact ⟨ys ++ r, by rw [← hr]; rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [lexLt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
    have e₁ := encB_lt K₁' (fun z hz => hb₁ z (by simp [hz]))
    have e₂ := encB_lt K₂' (fun z hz => hb₂ z (by simp [hz]))
    simp only [encB]
    rcases h with h | ⟨rfl, h⟩
    · rw [← hl] at e₂ ⊢
      have : (x + 1) * 16 ^ K₁'.length ≤ y * 16 ^ K₁'.length := Nat.mul_le_mul_right _ h
      nlinarith
    · have := lexLt_sound xs ys K₁' K₂' h (List.cons_prefix_cons.mp h₁).2
        (List.cons_prefix_cons.mp h₂).2 hl (fun z hz => hb₁ z (by simp [hz]))
        (fun z hz => hb₂ z (by simp [hz]))
      rw [hl]; omega
  | [], _, _, _, h, _, _, _, _, _ => by simp [lexLt] at h
  | _ :: _, [], _, _, h, _, _, _, _, _ => by simp [lexLt] at h

theorem keyL_lt16 (T : NeighbourlyMap 12) (P : Fin 12 → Fin 12 → Fin 12 → Prop) {v s : Fin 12}
    (hvs : s ≠ v) : ∀ x ∈ T.keyL P v s, x < 16 := by
  intro x hx
  simp only [keyL, List.mem_map, List.mem_range] at hx
  obtain ⟨k, -, rfl⟩ := hx
  have := opos_lt (T := T) P hvs ((T.olink P s ^ (k + 1)) ((T.olink P v)⁻¹ s))
  omega

theorem prune_false {T : NeighbourlyMap 12} {O : Fin 12 → Fin 12 → Fin 12 → Prop}
    (hO : T.IsOrientation O) (hmin : Minimal T O) {t f : ℕ} (ht : Agrees t O)
    (h : pruneOk t f = true) : False := by
  unfold pruneOk at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hne, hv⟩, hlt⟩ := h
  set v : Fin 12 := ⟨f / 2 / 12, hv⟩
  set s : Fin 12 := ⟨f / 2 % 12, Nat.mod_lt _ (by omega)⟩
  have hvs : s ≠ v := fun e => hne (congrArg Fin.val e).symm
  have h01 : (1 : Fin 12) ≠ 0 := by decide
  have kstd := key_prefix hO ht.1 ht.2 (v := 0) (s := 1) h01
  have hlen : ∀ (P : Fin 12 → Fin 12 → Fin 12 → Prop) (v s : Fin 12),
      (T.keyL P v s).length = 8 := by intro P v s; simp [keyL]
  rcases Nat.mod_two_eq_zero_or_one f with he | he
  · -- backward direction: table 1 with the reversed orientation
    rw [he] at hlt
    have kf := key_prefix hO.orev ht.2 ht.1 hvs (d := 1)
    have := lexLt_sound _ _ _ _ hlt kf kstd (by rw [hlen, hlen]) (keyL_lt16 T _ hvs)
      (keyL_lt16 T _ h01)
    have := hmin _ hO.orev v s hvs
    omega
  · rw [he] at hlt
    have kf := key_prefix hO ht.1 ht.2 hvs (d := 0)
    have := lexLt_sound _ _ _ _ hlt kf kstd (by rw [hlen, hlen]) (keyL_lt16 T _ hvs)
      (keyL_lt16 T _ h01)
    have := hmin _ hO v s hvs
    omega

/-! ### Leaves -/

theorem permOk_spec {p pinv : List ℕ} (h : permOk p pinv = true) (i : ℕ) (hi : i < 12) :
    p.getD i 0 < 12 ∧ pinv.getD (p.getD i 0) 0 = i ∧ pinv.getD i 0 < 12 ∧
      p.getD (pinv.getD i 0) 0 = i := by
  unfold permOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h.2 i hi
  exact ⟨h1, h2, h3, h4⟩

/-- The relabelling given by a leaf's witness. -/
def permOf (p pinv : List ℕ) (h : permOk p pinv = true) : Equiv.Perm (Fin 12) where
  toFun i := ⟨p.getD i 0, (permOk_spec h i i.2).1⟩
  invFun i := ⟨pinv.getD i 0, (permOk_spec h i i.2).2.2.1⟩
  left_inv i := Fin.ext (permOk_spec h i i.2).2.1
  right_inv i := Fin.ext (permOk_spec h i i.2).2.2.2

theorem triples_eq {T : NeighbourlyMap 12} {O : Fin 12 → Fin 12 → Fin 12 → Prop}
    (hO : T.IsOrientation O) (s : Finset (Fin 12)) :
    s ∈ T.triples ↔ ∃ a b c, O a b c ∧ s = {a, b, c} := by
  constructor
  · intro hs
    obtain ⟨a, b, c, rfl, h, -⟩ := hO.oriented s hs
    exact ⟨a, b, c, h, rfl⟩
  · rintro ⟨a, b, c, h, rfl⟩
    exact hO.mem a b c h

theorem complete_spec {t : ℕ} (h : complete t = true) (a b : ℕ) (ha : a < 12) (hb : b < 12)
    (hab : a ≠ b) : get t (idx 0 a b) ≠ 0 := by
  have : ∀ k, completeAux t k = true → ∀ i < k, i / 12 ≠ i % 12 → get t i ≠ 0 := by
    intro k
    induction k with
    | zero => intro _ i hi; omega
    | succ k ih =>
      intro hk i hi hne
      simp only [completeAux, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
        ne_eq] at hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih hk.2 i hi hne
      · exact hk.1.resolve_left hne
  apply this 144 h
  · unfold idx; omega
  · unfold idx; omega

theorem leaf_sound {t k : ℕ} {p pinv : List ℕ} (h : leafOk t k p pinv = true) : SoundAt t := by
  intro T O hO _ ht
  unfold leafOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hk, hc⟩, hp⟩, hf⟩, hb⟩ := h
  set m := Encode.mapList.getD k default
  have hm : m = Encode.maps59 ⟨k, hk⟩ := rfl
  have hwf : ∀ tr ∈ m.triples, tripleOk 12 tr = true :=
    OfData.tripleOk_of_wellFormedB _ (by rw [hm]; exact K12.maps59_n ⟨k, hk⟩)
      (by rw [hm]; exact K12.maps59_wellFormedB ⟨k, hk⟩)
  set π := permOf p pinv hp
  have hπ : ∀ i : Fin 12, (π i : ℕ) = p.getD i 0 := fun _ => rfl
  have hπs : ∀ i : Fin 12, (π.symm i : ℕ) = pinv.getD i 0 := fun _ => rfl
  -- the table's successor entries are the orientation
  have hsucc : ∀ a b : Fin 12, a ≠ b → ∃ c, O a b c ∧ get t (idx 0 a b) = c + 1 := by
    intro a b hab
    have hne := complete_spec hc a b a.2 b.2 (fun e => hab (Fin.ext e))
    obtain ⟨y, hy⟩ : ∃ y, get t (idx 0 a b) = y + 1 := ⟨get t (idx 0 a b) - 1, by omega⟩
    obtain ⟨hy', hO'⟩ := ht.1 a b y a.2 b.2 hy
    exact ⟨⟨y, hy'⟩, hO', hy⟩
  refine ⟨⟨k, hk⟩, π, ?_⟩
  ext s
  rw [relabel_triples, Finset.mem_image, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨s', hs', rfl⟩
    obtain ⟨a, b, c, habc, rfl⟩ := (triples_eq hO s').mp hs'
    obtain ⟨d1, d2, d3⟩ := hO.ne habc
    obtain ⟨c', hc', hg⟩ := hsucc a b d1
    have := hO.uniq habc hc'
    subst this
    simp only [fwdOk, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at hf
    have hi := hf (idx 0 a b) (by unfold idx; omega)
    have e1 : idx 0 a b / 12 = a := by unfold idx; omega
    have e2 : idx 0 a b % 12 = b := by unfold idx; omega
    rw [e1, e2, hg, Nat.add_sub_cancel] at hi
    have hab : (a : ℕ) ≠ b := fun e => d1 (Fin.ext e)
    rcases hi with hi | hi
    · exact absurd hi hab
    rw [isReal_iff] at hi
    obtain ⟨tr, htr, h1, h2, h3⟩ := hi
    refine ⟨tr, hm ▸ htr, ?_⟩
    have hok := hwf tr htr
    have hcard := OfData.tri_card dec dec_spec hok
    have m1 : π a ∈ OfData.tri dec tr := (OfData.mem_tri dec dec_spec hok _).mpr (hπ a ▸ h1)
    have m2 : π b ∈ OfData.tri dec tr := (OfData.mem_tri dec dec_spec hok _).mpr (hπ b ▸ h2)
    have m3 : π c ∈ OfData.tri dec tr := (OfData.mem_tri dec dec_spec hok _).mpr (hπ c ▸ h3)
    have hsub : ({π a, π b, π c} : Finset (Fin 12)) ⊆ OfData.tri dec tr := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc3 : ({π a, π b, π c} : Finset (Fin 12)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (π.injective.ne d2)]
      simp [π.injective.ne d1, π.injective.ne d3]
    have := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [← this]
    simp [Finset.map_insert]
  · rintro ⟨tr, htr, rfl⟩
    have hok := hwf tr (hm ▸ htr)
    rw [OfData.tripleOk_iff] at hok
    simp only [bwdOk, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hb
    have hb' := hb tr (hm ▸ htr)
    set x : Fin 12 := π.symm (dec tr.1)
    set y : Fin 12 := π.symm (dec tr.2.1)
    set z : Fin 12 := π.symm (dec tr.2.2)
    have hd : ∀ a, 1 ≤ a → a ≤ 12 → ((dec a : Fin 12) : ℕ) = a - 1 := by
      intro a h1 h2; have := dec_spec a h1 h2; omega
    have ex : pinv.getD (tr.1 - 1) 0 = x := by
      rw [hπs, hd _ (by omega) (by omega)]
    have ey : pinv.getD (tr.2.1 - 1) 0 = y := by
      rw [hπs, hd _ (by omega) (by omega)]
    have ez : pinv.getD (tr.2.2 - 1) 0 = z := by
      rw [hπs, hd _ (by omega) (by omega)]
    rw [ex, ey, ez] at hb'
    have hs : ({x, y, z} : Finset (Fin 12)) ∈ T.triples := by
      rcases hb' with hb' | hb'
      · obtain ⟨_, hO'⟩ := ht.1 x y z x.2 y.2 hb'
        exact hO.mem _ _ _ hO'
      · obtain ⟨_, hO'⟩ := ht.1 x z y x.2 z.2 hb'
        have := hO.mem _ _ _ hO'
        convert this using 1
        ext w; simp; tauto
    refine ⟨_, hs, ?_⟩
    simp [Finset.map_insert, x, y, z, OfData.tri]

/-! ### The tree -/

theorem kidsLoop_sound {f : ℕ → Cert → Bool} (hf : ∀ t x, f t x = true → SoundAt t)
    {t a b : ℕ} : ∀ (k c : ℕ) (kids : List Cert), kidsLoop f t a b k c kids = true →
      ∀ c₀, c ≤ c₀ → c₀ < c + k → valid t a b c₀ = true → SoundAt (place t a b c₀) := by
  intro k
  induction k with
  | zero => intro c _ _ c₀ h1 h2; omega
  | succ k ih =>
    intro c kids h c₀ h1 h2 hv
    unfold kidsLoop at h
    by_cases he : c₀ = c
    · subst he
      simp only [hv, ↓reduceIte] at h
      match kids, h with
      | x :: xs, h =>
        simp only [Bool.and_eq_true] at h
        exact hf _ _ h.1
    · split at h
      · match kids, h with
        | x :: xs, h =>
          simp only [Bool.and_eq_true] at h
          exact ih (c + 1) xs h.2 c₀ (by omega) (by omega) hv
      · exact ih (c + 1) kids h c₀ (by omega) (by omega) hv

theorem branch_sound {f : ℕ → Cert → Bool} (hf : ∀ t x, f t x = true → SoundAt t) {t : ℕ}
    {kids : List Cert} (a b : Fin 12) (hab : a ≠ b)
    (hk : kidsLoop f t a b 12 0 kids = true) : SoundAt t := by
  intro T O hO hmin ht
  obtain ⟨c₀, hc₀⟩ := hO.exists_third hab
  exact kidsLoop_sound hf 12 0 kids hk c₀ (Nat.zero_le _) (by omega) (valid_true hO ht hc₀)
    T O hO hmin (place_agrees hO ht hc₀)

theorem check_sound {sh : ℕ → ℕ → Bool} (hsh : ∀ j t, sh j t = true → SoundAt t) :
    ∀ (fuel t : ℕ) (c : Cert), check sh fuel t c = true → SoundAt t := by
  intro fuel
  induction fuel with
  | zero => intro t c h; simp [check] at h
  | succ fuel ih =>
    intro t c h
    cases c with
    | B p kids =>
      simp only [check, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
      obtain ⟨⟨hne, hp⟩, hk⟩ := h
      have ha : p / 12 < 12 := by omega
      have hb : p % 12 < 12 := Nat.mod_lt _ (by omega)
      exact branch_sound (fun t x h => ih t x h) ⟨p / 12, ha⟩ ⟨p % 12, hb⟩
        (fun e => hne (congrArg Fin.val e)) hk
    | L k p pinv => exact leaf_sound h
    | P f => intro T O hO hmin ht; exact (prune_false hO hmin ht h).elim
    | D j => exact hsh j t h

theorem noShards_sound (j t : ℕ) (h : noShards j t = true) : SoundAt t := by
  exact absurd h Bool.false_ne_true

end K12.Cases
