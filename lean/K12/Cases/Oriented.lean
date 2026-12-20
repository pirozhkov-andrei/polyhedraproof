import K12.Steps.Relabel
import K12.Steps.MapLemmas

/-!
# Oriented links, keys and the minimal framing (paper lem:oriented, lem:framing)

For an orientation `O` of a neighbourly map `T` (`NeighbourlyMap.IsOrientation`):

* `olink T O v` is the oriented link of `v`: `O v x y ↔ olink T O v x = y` for `x ≠ v`
  (`olink_spec`); it is `linkPerm v` or its inverse, hence a single cycle on the labels `≠ v`
  (paper: lem:oriented, the direction from (M1), (M2) and orientability to `n-1`-cycles).
* `orev O` (reversed triples) and `orel π O` (relabelled triples) are again orientations.
* `keyL T O v s` is the key of the flag `(v, s)`: the positions, along the oriented link of `v`
  from `s`, of the eight labels that follow `σ_v⁻¹ s` in the oriented link of `s`.
* `exists_minimal`: every orientable map on 12 labels has a relabelling with an orientation that
  is *framed* (the oriented link of `0` is `1 → 2 → ⋯ → 11 → 1`) and whose standard flag
  `(0, 1)` has the least key among all flags of all orientations (paper: lem:framing; the
  minimality is the symmetry breaking of the certificate).
-/

namespace K12

open Finset

namespace NeighbourlyMap

variable {n : ℕ} {T : NeighbourlyMap n} {O : Fin n → Fin n → Fin n → Prop}

theorem ne_of_card_three {a b c : Fin n} (h : ({a, b, c} : Finset (Fin n)).card = 3) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · have : ({a, a, c} : Finset (Fin n)).card ≤ 2 :=
      (Finset.card_le_card (t := {a, c}) (by intro x; simp)).trans Finset.card_le_two
    omega
  · have : ({a, b, b} : Finset (Fin n)).card ≤ 2 :=
      (Finset.card_le_card (t := {a, b}) (by intro x; simp)).trans Finset.card_le_two
    omega
  · have : ({a, b, a} : Finset (Fin n)).card ≤ 2 :=
      (Finset.card_le_card (t := {a, b}) (by intro x; simp; tauto)).trans Finset.card_le_two
    omega

namespace IsOrientation

variable (hO : T.IsOrientation O)
include hO

theorem ne {a b c : Fin n} (h : O a b c) : a ≠ b ∧ b ≠ c ∧ a ≠ c :=
  ne_of_card_three (T.card_eq_three _ (hO.mem a b c h))

theorem uniq {a b c c' : Fin n} (h : O a b c) (h' : O a b c') : c = c' :=
  (hO.pair a b (hO.ne h).1).unique h h'

theorem exists_third {a b : Fin n} (hab : a ≠ b) : ∃ c, O a b c := (hO.pair a b hab).exists

/-- A triple does not carry both cyclic orders. -/
theorem not_rev {a b c : Fin n} (h : O a b c) (h' : O a c b) : False := by
  have ht := hO.mem a b c h
  obtain ⟨x, y, z, hxyz, hO1, hO2⟩ := hO.oriented _ ht
  have h1 := hO.rotate _ _ _ h
  have h2 := hO.rotate _ _ _ h1
  have h3 := hO.rotate _ _ _ h'
  have h4 := hO.rotate _ _ _ h3
  have hd := ne_of_card_three (hxyz ▸ T.card_eq_three _ ht)
  have hx : x ∈ ({a, b, c} : Finset (Fin n)) := by rw [hxyz]; simp
  have hy : y ∈ ({a, b, c} : Finset (Fin n)) := by rw [hxyz]; simp
  have hz : z ∈ ({a, b, c} : Finset (Fin n)) := by rw [hxyz]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  obtain ⟨d1, d2, d3⟩ := hd
  apply hO2
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> first | assumption | contradiction

end IsOrientation

/-! ### The oriented link -/

open Classical in
/-- The oriented link of `v`: `linkPerm v` or its inverse, whichever is the orientation's. -/
noncomputable def olink (T : NeighbourlyMap n) (O : Fin n → Fin n → Fin n → Prop) (v : Fin n) :
    Equiv.Perm (Fin n) :=
  if O v (T.linkStart v) (T.linkPerm v (T.linkStart v)) then T.linkPerm v else (T.linkPerm v)⁻¹

theorem olink_isCycleOn (O : Fin n → Fin n → Fin n → Prop) (v : Fin n) :
    (T.olink O v).IsCycleOn {x | x ≠ v} := by
  unfold olink
  split_ifs
  · exact T.linkPerm_isCycleOn v
  · exact Equiv.Perm.isCycleOn_inv.mpr (T.linkPerm_isCycleOn v)

theorem olink_apply_self (O : Fin n → Fin n → Fin n → Prop) (v : Fin n) : T.olink O v v = v := by
  unfold olink
  split_ifs
  · exact T.linkPerm_self v
  · rw [Equiv.Perm.inv_eq_iff_eq]; exact (T.linkPerm_self v).symm

theorem olink_ne (O : Fin n → Fin n → Fin n → Prop) {v x : Fin n} (hx : x ≠ v) :
    T.olink O v x ≠ v :=
  (T.olink_isCycleOn O v).1.mapsTo hx

theorem pow_olink_ne (O : Fin n → Fin n → Fin n → Prop) {v x : Fin n} (hx : x ≠ v) (k : ℕ) :
    (T.olink O v ^ k) x ≠ v := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact T.olink_ne O ih

/-- Following a cyclic permutation whose steps are link steps of the orientation. -/
theorem follow (hO : T.IsOrientation O) {v s : Fin n} (hs : s ≠ v) (ρ : Equiv.Perm (Fin n))
    (hρ : ρ.IsCycleOn {x | x ≠ v})
    (hnb : ∀ x y, x ≠ v → O v x y → y = ρ x ∨ ρ y = x) (h0 : O v s (ρ s)) :
    ∀ x, x ≠ v → O v x (ρ x) := by
  have hmem : ∀ k : ℕ, (ρ ^ k) s ≠ v := by
    intro k
    induction k with
    | zero => exact hs
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hρ.1.mapsTo ih
  have step : ∀ k : ℕ, O v ((ρ ^ k) s) ((ρ ^ (k + 1)) s) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      obtain ⟨y, hy⟩ := hO.exists_third (Ne.symm (hmem (k + 1)))
      rcases hnb _ y (hmem (k + 1)) hy with rfl | hback
      · rw [pow_succ' ρ (k + 1), Equiv.Perm.mul_apply]; exact hy
      · have : y = (ρ ^ k) s := ρ.injective (by
          rw [hback, pow_succ', Equiv.Perm.mul_apply])
        subst this
        exact (hO.not_rev ih hy).elim
  intro x hx
  have h := hρ
  rw [setOf_ne_eq_coe] at h
  obtain ⟨k, -, rfl⟩ := h.exists_pow_eq (by simpa using hs) (by simpa using hx)
  have := step k
  rwa [pow_succ', Equiv.Perm.mul_apply] at this

/-- **Oriented links** (paper: lem:oriented): `O v x y` iff `y` is the successor of `x` in the
oriented link of `v`. -/
theorem olink_spec (hO : T.IsOrientation O) {v x : Fin n} (hx : x ≠ v) (y : Fin n) :
    O v x y ↔ T.olink O v x = y := by
  set τ := T.linkPerm v
  set s := T.linkStart v
  have hs : s ≠ v := T.linkStart_ne v
  have hτ := T.linkPerm_isCycleOn v
  have hnb : ∀ x y, x ≠ v → O v x y → τ x = y ∨ τ y = x := by
    intro x y hx hxy
    have hy : y ≠ v := ((hO.ne hxy).2.2).symm
    exact (T.mem_triples_iff_linkPerm v x y hx hy).mp (hO.mem _ _ _ hxy)
  have key : ∀ x, x ≠ v → O v x (T.olink O v x) := by
    unfold olink
    split_ifs with h
    · exact follow hO hs τ hτ (fun x y hx hxy => (hnb x y hx hxy).imp Eq.symm id) h
    · refine follow hO hs τ⁻¹ (Equiv.Perm.isCycleOn_inv.mpr hτ) (fun x y hx hxy => ?_) ?_
      · rcases hnb x y hx hxy with h1 | h1
        · right; rw [← h1]; simp
        · left; rw [← h1]; simp
      · obtain ⟨y, hy⟩ := hO.exists_third (Ne.symm hs)
        rcases hnb s y hs hy with h1 | h1
        · exact absurd (h1 ▸ hy) h
        · have : τ⁻¹ s = y := by rw [← h1]; simp
          rw [this]; exact hy
  constructor
  · intro h; exact hO.uniq (key x hx) h
  · rintro rfl; exact key x hx

/-! ### Reversed and relabelled orientations -/

/-- The reversed orientation. -/
def orev (O : Fin n → Fin n → Fin n → Prop) : Fin n → Fin n → Fin n → Prop := fun a b c => O c b a

theorem IsOrientation.orev (hO : T.IsOrientation O) : T.IsOrientation (orev O) where
  rotate a b c h := hO.rotate _ _ _ (hO.rotate _ _ _ (show O c b a from h))
  mem a b c h := by
    have := hO.mem _ _ _ h
    convert this using 1
    ext x; simp; tauto
  oriented t ht := by
    obtain ⟨a, b, c, rfl, h1, h2⟩ := hO.oriented t ht
    refine ⟨a, c, b, by ext x; simp; tauto, hO.rotate _ _ _ h1, fun h => h2 ?_⟩
    exact hO.rotate _ _ _ (hO.rotate _ _ _ h)
  pair a b hab := by
    obtain ⟨c, hc, hu⟩ := hO.pair b a (Ne.symm hab)
    refine ⟨c, hO.rotate _ _ _ (hO.rotate _ _ _ hc), fun c' hc' => hu c' ?_⟩
    exact hO.rotate _ _ _ hc'

/-- The relabelled orientation: `(a, b, c)` is oriented iff `(π⁻¹ a, π⁻¹ b, π⁻¹ c)` was. -/
def orel (π : Equiv.Perm (Fin n)) (O : Fin n → Fin n → Fin n → Prop) :
    Fin n → Fin n → Fin n → Prop := fun a b c => O (π.symm a) (π.symm b) (π.symm c)

theorem IsOrientation.orel (hO : T.IsOrientation O) (π : Equiv.Perm (Fin n)) :
    (T.relabel π).IsOrientation (orel π O) where
  rotate a b c h := hO.rotate _ _ _ h
  mem a b c h := (T.mem_relabel_iff π a b c).mpr (hO.mem _ _ _ h)
  oriented t ht := by
    rw [relabel_triples, Finset.mem_image] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    obtain ⟨a, b, c, rfl, h1, h2⟩ := hO.oriented s hs
    refine ⟨π a, π b, π c, by simp [Finset.map_insert], ?_, ?_⟩ <;> simpa [K12.NeighbourlyMap.orel]
  pair a b hab := by
    obtain ⟨c, hc, hu⟩ := hO.pair (π.symm a) (π.symm b) (fun e => hab (π.symm.injective e))
    refine ⟨π c, by simpa [K12.NeighbourlyMap.orel] using hc, fun c' hc' => ?_⟩
    have := hu (π.symm c') hc'
    rw [← this]; simp

theorem olink_orel (hO : T.IsOrientation O) (π : Equiv.Perm (Fin n)) (v : Fin n) :
    (T.relabel π).olink (orel π O) (π v) = π * T.olink O v * π⁻¹ := by
  have hO' := hO.orel π
  ext y
  by_cases hy : y = π v
  · subst hy
    rw [olink_apply_self]
    simp [olink_apply_self]
  · have hy' : π.symm y ≠ v := fun e => hy (by rw [← e]; simp)
    have := (olink_spec hO' hy (π (T.olink O v (π.symm y)))).mp (by
      show O (π.symm (π v)) (π.symm y) (π.symm (π (T.olink O v (π.symm y))))
      simp only [Equiv.symm_apply_apply]
      exact (olink_spec hO hy' _).mpr rfl)
    rw [this]
    simp [Equiv.Perm.inv_def]

/-! ### Keys -/

open Classical in
/-- The position of `x` along the cycle of `σ` from `s` (`0` if `x` is not on it). -/
noncomputable def opos (σ : Equiv.Perm (Fin n)) (s x : Fin n) : ℕ :=
  if h : ∃ i, (σ ^ i) s = x then Nat.find h else 0

theorem opos_eq {σ : Equiv.Perm (Fin n)} {S : Finset (Fin n)} (hσ : σ.IsCycleOn (S : Set (Fin n)))
    {s x : Fin n} (hs : s ∈ S) {i : ℕ} (hi : i < S.card) (h : (σ ^ i) s = x) :
    opos σ s x = i := by
  have hex : ∃ i, (σ ^ i) s = x := ⟨i, h⟩
  unfold opos
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hle := Nat.find_min' hex h
  have hspec := Nat.find_spec hex
  have := (hσ.pow_apply_eq_pow_apply hs).mp (hspec.trans h.symm)
  exact Nat.ModEq.eq_of_lt_of_lt this (by omega) hi

theorem opos_eq_zero {σ : Equiv.Perm (Fin n)} {s x : Fin n} (h : ∀ i, (σ ^ i) s ≠ x) :
    opos σ s x = 0 := by
  unfold opos
  rw [dite_eq_right_of_eq_false]
  exact eq_false fun ⟨i, hi⟩ => h i hi

theorem opos_lt (O : Fin n → Fin n → Fin n → Prop) {v s : Fin n} (hs : s ≠ v) (x : Fin n) :
    opos (T.olink O v) s x < n - 1 := by
  have hσ := T.olink_isCycleOn O v
  rw [setOf_ne_eq_coe] at hσ
  have hcard : (Finset.univ.erase v).card = n - 1 := by simp
  by_cases hx : x = v
  · rw [opos_eq_zero (fun i e => T.pow_olink_ne O hs i (e.trans hx))]
    have := T.four_le; omega
  · obtain ⟨i, hi, h⟩ := hσ.exists_pow_eq (by simpa using hs) (by simpa using hx)
    rw [opos_eq hσ (by simpa using hs) hi h]
    omega

/-- The key of the flag `(v, s)`: for `k = 1..8`, one plus the position along the oriented link
of `v` from `s` of the `k`-th label after `σ_v⁻¹ s` in the oriented link of `s`. -/
noncomputable def keyL (T : NeighbourlyMap n) (O : Fin n → Fin n → Fin n → Prop) (v s : Fin n) :
    List ℕ :=
  (List.range 8).map fun k =>
    opos (T.olink O v) s ((T.olink O s ^ (k + 1)) ((T.olink O v)⁻¹ s)) + 1

/-- Base-16 value of a list of digits, most significant first. -/
def encB : List ℕ → ℕ
  | [] => 0
  | x :: xs => x * 16 ^ xs.length + encB xs

theorem opos_conj (hO : T.IsOrientation O) (π : Equiv.Perm (Fin n)) {v s : Fin n} (hs : s ≠ v)
    (x : Fin n) :
    opos ((T.relabel π).olink (orel π O) (π v)) (π s) (π x) = opos (T.olink O v) s x := by
  rw [olink_orel hO]
  have hσ := T.olink_isCycleOn O v
  rw [setOf_ne_eq_coe] at hσ
  have hpow : ∀ i : ℕ, ((π * T.olink O v * π⁻¹) ^ i) (π s) = π ((T.olink O v ^ i) s) := by
    intro i; rw [conj_pow]; simp [Equiv.Perm.inv_def]
  by_cases hx : x = v
  · subst hx
    rw [opos_eq_zero (fun i e => T.pow_olink_ne O hs i e),
      opos_eq_zero (fun i e => T.pow_olink_ne O hs i (π.injective ((hpow i).symm.trans e)))]
  · obtain ⟨i, hi, h⟩ := hσ.exists_pow_eq (by simpa using hs) (by simpa using hx)
    rw [opos_eq hσ (by simpa using hs) hi h]
    have hσ' := (T.relabel π).olink_isCycleOn (orel π O) (π v)
    rw [olink_orel hO, setOf_ne_eq_coe] at hσ'
    have hc : (Finset.univ.erase (π v)).card = (Finset.univ.erase v).card := by simp
    exact opos_eq hσ' (by simpa using hs) (hc ▸ hi) (by rw [hpow, h])

theorem keyL_orel (hO : T.IsOrientation O) (π : Equiv.Perm (Fin n)) {v s : Fin n} (hs : s ≠ v) :
    (T.relabel π).keyL (orel π O) (π v) (π s) = T.keyL O v s := by
  unfold keyL
  congr 1
  funext k
  have h1 : ((T.relabel π).olink (orel π O) (π v))⁻¹ (π s) = π ((T.olink O v)⁻¹ s) := by
    rw [olink_orel hO]; simp [Equiv.Perm.inv_def, mul_inv_rev]
  have h2 : ∀ w, ((T.relabel π).olink (orel π O) (π s) ^ (k + 1)) (π w) =
      π ((T.olink O s ^ (k + 1)) w) := by
    intro w; rw [olink_orel hO, conj_pow]; simp [Equiv.Perm.inv_def]
  rw [h1, h2, opos_conj hO π hs]

end NeighbourlyMap

/-! ### The minimal framing (n = 12) -/

namespace NeighbourlyMap

/-- The oriented link of `0` is `1 → 2 → ⋯ → 11 → 1`. -/
def Framed (O : Fin 12 → Fin 12 → Fin 12 → Prop) : Prop :=
  ∀ i : ℕ, (hi : i < 11) → O 0 ⟨i + 1, by omega⟩ ⟨(i + 1) % 11 + 1, by omega⟩

/-- The standard flag `(0, 1)` has the least key among all flags of all orientations. -/
def Minimal (T : NeighbourlyMap 12) (O : Fin 12 → Fin 12 → Fin 12 → Prop) : Prop :=
  ∀ O', T.IsOrientation O' → ∀ v s : Fin 12, s ≠ v → encB (T.keyL O 0 1) ≤ encB (T.keyL O' v s)

/-- **Framing** (paper: lem:framing, with a minimal key): every orientable neighbourly map on
twelve labels has a relabelling with a framed orientation of minimal key. -/
theorem exists_minimal (T : NeighbourlyMap 12) (hT : T.Orientable) :
    ∃ (π : Equiv.Perm (Fin 12)) (O : Fin 12 → Fin 12 → Fin 12 → Prop),
      (T.relabel π).IsOrientation O ∧ Framed O ∧ Minimal (T.relabel π) O := by
  classical
  have hex : ∃ m, ∃ O v s, T.IsOrientation O ∧ s ≠ v ∧ encB (T.keyL O v s) = m := by
    obtain ⟨O, hO⟩ := hT
    exact ⟨_, O, 0, 1, hO, by decide, rfl⟩
  obtain ⟨O, v, s, hO, hsv, hm⟩ := Nat.find_spec hex
  set σ := T.olink O v
  have hσ := T.olink_isCycleOn O v
  rw [setOf_ne_eq_coe] at hσ
  have hcard : (Finset.univ.erase v).card = 11 := by simp
  -- the framing relabelling
  let ψ : Fin 12 → Fin 12 := fun j => if (j : ℕ) = 0 then v else (σ ^ ((j : ℕ) - 1)) s
  have hψinj : Function.Injective ψ := by
    intro j₁ j₂ h
    simp only [ψ] at h
    split_ifs at h with h1 h2 h2
    · exact Fin.ext (by omega)
    · exact absurd h.symm (T.pow_olink_ne O hsv _)
    · exact absurd h (T.pow_olink_ne O hsv _)
    · have := (hσ.pow_apply_eq_pow_apply (by simpa using hsv)).mp h
      rw [hcard] at this
      have := Nat.ModEq.eq_of_lt_of_lt this (by omega) (by omega)
      exact Fin.ext (by omega)
  let e := Equiv.ofBijective ψ (Finite.injective_iff_bijective.mp hψinj)
  set π : Equiv.Perm (Fin 12) := e.symm
  have hπsymm : ∀ j, π.symm j = ψ j := fun j => rfl
  have hπv : π v = 0 := by
    show e.symm v = 0
    rw [Equiv.symm_apply_eq]; rfl
  have hπs : ∀ i : ℕ, (hi : i < 11) → π ((σ ^ i) s) = ⟨i + 1, by omega⟩ := by
    intro i hi
    show e.symm _ = _
    rw [Equiv.symm_apply_eq]
    change (σ ^ i) s = ψ ⟨i + 1, by omega⟩
    simp [ψ]
  have hπ1 : π s = 1 := by simpa using hπs 0 (by omega)
  refine ⟨π, orel π O, hO.orel π, ?_, ?_⟩
  · intro i hi
    show O (π.symm 0) (π.symm ⟨i + 1, _⟩) (π.symm ⟨(i + 1) % 11 + 1, _⟩)
    rw [hπsymm, hπsymm, hπsymm]
    simp only [ψ, Fin.isValue, Fin.val_zero, ↓reduceIte, Nat.add_one_sub_one,
      Nat.add_eq_zero_iff, one_ne_zero, and_false]
    rw [olink_spec hO (T.pow_olink_ne O hsv i)]
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
    apply (hσ.pow_apply_eq_pow_apply (by simpa using hsv)).mpr
    rw [hcard]
    exact (Nat.mod_modEq _ _).symm
  · intro O'' hO'' v' s' hs'
    have hO3' := hO''.orel π.symm
    rw [relabel_relabel, show π.symm * π = 1 from Equiv.Perm.ext fun x => by
      simp [Equiv.Perm.mul_apply], relabel_one] at hO3'
    have hs3 : π.symm s' ≠ π.symm v' := fun h => hs' (π.symm.injective h)
    have hmin := Nat.find_min' hex ⟨_, π.symm v', π.symm s', hO3', hs3, rfl⟩
    have k1 := keyL_orel hO π hsv
    rw [hπv, hπ1] at k1
    have k2 := keyL_orel hO3' π hs3
    simp only [Equiv.apply_symm_apply] at k2
    have horel : orel π (orel π.symm O'') = O'' := by
      funext a b c; simp [orel]
    rw [horel] at k2
    rw [k1, k2, hm]
    exact hmin

end NeighbourlyMap

end K12
