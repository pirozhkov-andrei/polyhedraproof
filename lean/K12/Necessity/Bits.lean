import K12.Necessity.Glue
import K12.Steps.Dictionary
import K12.Defs.Realization

/-!
# The bracket bits and the chirotope layers (paper: thm:necessity, thm:order,
thm:chirotope necessary direction, cor:gauge)

The valuation of the bracket variables is `bits q`: `X_{abcd}` is the negativity bit of the
bracket of the ordered tuple `(q_a, q_b, q_c, q_d)` of the extended family (label `0` the plane at
infinity, label `i ≥ 1` the face `q (i-1)`); on sorted tuples this is the bracket of the 4-set.

* `X_bits`: the encoder's derived `Spec.X` of `bits q` is `bits q` itself on distinct labels;
* `o_bits`, `ord_bits`: the order variables are `Ord` (paper thm:order, `ord_iff_xor`);
* `layerH`: transitivity of `Ord` along a line (`Ord.trans`);
* `layerA`: the cut order of the contraction at `{0,b}` is a strict total order
  (`contraction_satisfiesGP`, `satisfiesGP_iff_cutOrder`);
* `gauge_bits`: the pinned brackets are positive in gauge.
-/

noncomputable section

namespace K12.Necessity

open Encode

/-- The bracket label `a ∈ 0..12` as an index of `Fin 13`. -/
def bl (a : ℕ) : Fin 13 := ⟨a % 13, Nat.mod_lt _ (by norm_num)⟩

@[simp] theorem bl_zero : bl 0 = 0 := rfl

@[simp] theorem bl_succ (a : Fin 12) : bl ((a : ℕ) + 1) = a.succ := by
  apply Fin.ext; simp [bl, Nat.mod_eq_of_lt (show (a : ℕ) + 1 < 13 by omega)]

theorem bl_ne {a b : ℕ} (ha : a < 13) (hb : b < 13) (h : a ≠ b) : bl a ≠ bl b := by
  intro e
  apply h
  have := congrArg Fin.val e
  simpa [bl, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

theorem bl_lt {a b : ℕ} (ha : a < 13) (hb : b < 13) (h : a < b) : bl a < bl b := by
  rw [Fin.lt_def]; simpa [bl, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h

/-- **The bracket bits of a realization**: `X_{abcd} = [ [q_a,q_b,q_c,q_d] < 0 ]`. -/
def bits (q : Fin 12 → Covec) : BracketBits :=
  fun a b c d => negBit (bracket4 (ext q) (bl a) (bl b) (bl c) (bl d))

section H

variable {q : Fin 12 → Covec} (hG : GeneralPosition q)
include hG

theorem bracket4_bl_ne_zero {a b c d : ℕ} (la : a < 13) (lb : b < 13) (lc : c < 13)
    (ld : d < 13) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : bracket4 (ext q) (bl a) (bl b) (bl c) (bl d) ≠ 0 :=
  hG.bracket4_ne_zero (bl_ne la lb hab) (bl_ne la lc hac) (bl_ne la ld had) (bl_ne lb lc hbc)
    (bl_ne lb ld hbd) (bl_ne lc ld hcd)

/-- `bits q` is alternating on the labels `0..12`. -/
theorem flips_bits : Spec.Flips (· < 13) (bits q) := by
  constructor <;> intro a b c d la lb lc ld h1 h2 h3 h4 h5 h6 <;>
    have hne := bracket4_bl_ne_zero hG la lb lc ld h1 h2 h3 h4 h5 h6 <;> simp only [bits]
  · rw [bracket4_swap12, negBit_neg hne]
  · rw [bracket4_swap23, negBit_neg hne]
  · rw [bracket4_swap34, negBit_neg hne]

/-- The encoder's `X` of an ordered tuple of distinct labels is the bracket bit of that tuple. -/
theorem X_bits {a b c d : ℕ} (la : a < 13) (lb : b < 13) (lc : c < 13) (ld : d < 13)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Spec.X (bits q) a b c d = bits q a b c d :=
  Spec.X_of_flips (bits q) (flips_bits hG) (fun _ _ _ _ _ _ _ _ _ _ _ => rfl) la lb lc ld hab hac
    had hbc hbd hcd

/-- **thm:order** in the encoder's form: for distinct faces, the order variable
`o^{ij}_{kl} = X_{0ijk} ⊕ X_{0ijl} ⊕ X_{ijkl}` is `Ord(i,j;k,l)`. -/
theorem o_bits {i j k l : Fin 12} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (hkl : k ≠ l) :
    Spec.o (bits q) ((i : ℕ) + 1) ((j : ℕ) + 1) ((k : ℕ) + 1) ((l : ℕ) + 1) = ordBit q i j k l := by
  have := succ_ne hij; have := succ_ne hik; have := succ_ne hil; have := succ_ne hjk
  have := succ_ne hjl; have := succ_ne hkl
  unfold Spec.o
  rw [X_bits hG (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega),
    X_bits hG (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega),
    X_bits hG (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)]
  have key := ord_iff_xor hG hij hik hil hjk hjl hkl
  simp only [bits, bl_zero, bl_succ]
  rw [Bool.eq_iff_iff, ordBit_eq_true]
  exact key.symm

/-- `Ord(i,j;k,l)` in any index order (`Spec.ord`) is `Ord` for distinct faces. -/
theorem ord_bits {i j k l : Fin 12} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (hkl : k ≠ l) :
    Spec.ord (bits q) ((i : ℕ) + 1) ((j : ℕ) + 1) ((k : ℕ) + 1) ((l : ℕ) + 1) =
      ordBit q i j k l := by
  rw [Spec.ord_eq_o _ (by omega) (by omega) (by omega) (by omega) (succ_ne hij) (succ_ne hik)
    (succ_ne hil) (succ_ne hjk) (succ_ne hjl) (succ_ne hkl)]
  exact o_bits hG hij hik hil hjk hjl hkl

/-! ### Layer H -/

/-- Transitivity of the order bits along `L_ij`, both orientations. -/
theorem ordBit_trans {i j k l p : Fin 12} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hip : i ≠ p) (hjk : j ≠ k) (hjl : j ≠ l) (hjp : j ≠ p) (hkl : k ≠ l) (hlp : l ≠ p)
    (hkp : k ≠ p) :
    (ordBit q i j k l = true → ordBit q i j l p = true → ordBit q i j k p = true) ∧
      (ordBit q i j k l = false → ordBit q i j l p = false → ordBit q i j k p = false) := by
  simp only [ordBit_eq_true]
  refine ⟨fun h1 h2 => Ord.trans h1 h2, fun h1 h2 => ?_⟩
  have e1 : ordBit q i j l k = true := by
    rw [hG.ordBit_swap34 hij hik hil hjk hjl hkl, h1]; rfl
  have e2 : ordBit q i j p l = true := by
    rw [hG.ordBit_swap34 hij hil hip hjl hjp hlp, h2]; rfl
  rw [ordBit_eq_true] at e1 e2
  have e3 : ordBit q i j p k = true := ordBit_eq_true.mpr (Ord.trans e2 e1)
  rw [hG.ordBit_swap34 hij hik hip hjk hjp hkp] at e3
  simpa using e3

variable {T : NeighbourlyMap 12} {m : MapData} (hg : Glue T m)
include hg

/-- **Layer H** (paper thm:chirotope, necessary direction; here directly: the order on `L_ij`
is a linear order). -/
theorem layerH : ∀ i j k l p, m.IsFace i → m.IsFace j → m.IsFace k → m.IsFace l → m.IsFace p →
    i < j → k < l → l < p → k ≠ i → k ≠ j → l ≠ i → l ≠ j → p ≠ i → p ≠ j →
    (Spec.o (bits q) i j k l = true → Spec.o (bits q) i j l p = true →
      Spec.o (bits q) i j k p = true) ∧
    (Spec.o (bits q) i j k l = false → Spec.o (bits q) i j l p = false →
      Spec.o (bits q) i j k p = false) := by
  intro i j k l p hi hj hk hl hp hij hkl hlp hki hkj hli hlj hpi hpj
  obtain ⟨i, rfl⟩ := hg.exists_of_isFace hi
  obtain ⟨j, rfl⟩ := hg.exists_of_isFace hj
  obtain ⟨k, rfl⟩ := hg.exists_of_isFace hk
  obtain ⟨l, rfl⟩ := hg.exists_of_isFace hl
  obtain ⟨p, rfl⟩ := hg.exists_of_isFace hp
  have ne : ∀ {a b : Fin 12}, (a : ℕ) + 1 ≠ (b : ℕ) + 1 → a ≠ b := fun h e => h (by rw [e])
  have hij' : i ≠ j := ne (by omega)
  have hkl' : k ≠ l := ne (by omega)
  have hlp' : l ≠ p := ne (by omega)
  have hkp' : k ≠ p := ne (by omega)
  have hik : i ≠ k := ne (Ne.symm hki)
  have hjk : j ≠ k := ne (Ne.symm hkj)
  have hil : i ≠ l := ne (Ne.symm hli)
  have hjl : j ≠ l := ne (Ne.symm hlj)
  have hip : i ≠ p := ne (Ne.symm hpi)
  have hjp : j ≠ p := ne (Ne.symm hpj)
  rw [o_bits hG hij' hik hil hjk hjl hkl', o_bits hG hij' hil hip hjl hjp hlp',
    o_bits hG hij' hik hip hjk hjp hkp']
  exact ordBit_trans hG hij' hik hil hip hjk hjl hjp hkl' hlp' hkp'

end H

/-! ### Layer A -/

/-- Transitivity in both orientations of a strict total order. -/
theorem trans_both {α : Type*} {d : α → α → Bool} {Y : Finset α} (h : IsStrictTotalOrderOn d Y)
    {u v w : α} (hu : u ∈ Y) (hv : v ∈ Y) (hw : w ∈ Y) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    (d u v = true → d v w = true → d u w = true) ∧
      (d u v = false → d v w = false → d u w = false) := by
  obtain ⟨htot, hasym, htr⟩ := h
  refine ⟨htr u hu v hv w hw huv hvw huw, fun h1 h2 => ?_⟩
  have e1 : d v u = true := (htot u hu v hv huv).resolve_left (by simp [h1])
  have e2 : d w v = true := (htot v hv w hw hvw).resolve_left (by simp [h2])
  have e3 := htr w hw v hv u hu (Ne.symm hvw) (Ne.symm huv) (Ne.symm huw) e2 e1
  cases h : d u w
  · rfl
  · exact absurd ⟨h, e3⟩ (hasym u hu w hw huw)

section A

variable {q : Fin 12 → Covec} (hG : GeneralPosition q)
variable {T : NeighbourlyMap 12} {m : MapData} (hg : Glue T m)
include hG hg

/-- **Layer A** (paper thm:chirotope, necessary direction): the cut order of the contraction at
`{0, b}` at the cut point `r_b` is transitive in both orientations. -/
theorem layerA : ∀ b u v w, m.IsFace b → m.IsFace u → m.IsFace v → m.IsFace w →
    u < v → v < w → u ≠ b → v ≠ b → w ≠ b →
    u ≠ m.cutPoint b → v ≠ m.cutPoint b → w ≠ m.cutPoint b →
    (Spec.d (bits q) m b u v = true → Spec.d (bits q) m b v w = true →
      Spec.d (bits q) m b u w = true) ∧
    (Spec.d (bits q) m b u v = false → Spec.d (bits q) m b v w = false →
      Spec.d (bits q) m b u w = false) := by
  intro b u v w hb hu hv hw huv hvw hub hvb hwb hur hvr hwr
  have hr := Sound.cutPoint_spec m (by rw [hg.n_eq]; norm_num) b
  set r := m.cutPoint b
  have l13 : ∀ {x}, m.IsFace x → x < 13 := fun {x} h => by
    simp only [MapData.IsFace, hg.n_eq] at h; omega
  have p0 : ∀ {x}, m.IsFace x → x ≠ 0 := fun {x} h => by
    simp only [MapData.IsFace] at h; omega
  -- the contraction at `{0, b}`
  set χ : Fin 13 → Fin 13 → Bool := fun x y => negBit (bracket4 (ext q) 0 (bl b) x y)
  have hQ : ∀ a b c d : Fin 13, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      bracket4 (ext q) a b c d ≠ 0 := fun _ _ _ _ => hG.bracket4_ne_zero
  have hb0 : (0 : Fin 13) ≠ bl b := by
    rw [← bl_zero]; exact bl_ne (by norm_num) (l13 hb) (Ne.symm (p0 hb))
  obtain ⟨htour, hgp⟩ := contraction_satisfiesGP hQ hb0
  set X := ((Finset.univ : Finset (Fin 13)).erase 0).erase (bl b)
  have memX : ∀ {x}, m.IsFace x → x ≠ b → bl x ∈ X := fun {x} hx hxb => by
    simp only [X, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨bl_ne (l13 hx) (l13 hb) hxb, ?_⟩
    rw [← bl_zero]; exact bl_ne (l13 hx) (by norm_num) (p0 hx)
  have hcard : 4 ≤ X.card := by
    simp only [X]
    rw [Finset.card_erase_of_mem (by simp [Finset.mem_erase]; exact Ne.symm hb0),
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have hord := (satisfiesGP_iff_cutOrder htour hcard (memX hr.1 hr.2)).mp hgp
  have memY : ∀ {x}, m.IsFace x → x ≠ b → x ≠ r → bl x ∈ X.erase (bl r) := fun {x} hx hxb hxr =>
    Finset.mem_erase.mpr ⟨bl_ne (l13 hx) (l13 hr.1) hxr, memX hx hxb⟩
  -- `d` is the cut order
  have hd : ∀ {x y}, m.IsFace x → m.IsFace y → x ≠ b → y ≠ b → x ≠ r → y ≠ r → x ≠ y →
      Spec.d (bits q) m b x y = cutOrder χ (bl r) (bl x) (bl y) := by
    intro x y hx hy hxb hyb hxr hyr hxy
    have := l13 hx; have := l13 hy; have := l13 hb; have := l13 hr.1
    have := p0 hx; have := p0 hy; have := p0 hb; have := p0 hr.1; have := hr.2
    unfold Spec.d cutOrder
    rw [X_bits hG (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega),
      X_bits hG (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega),
      X_bits hG (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)]
    rfl
  have huw : u ≠ w := by omega
  rw [hd hu hv hub hvb hur hvr (by omega), hd hv hw hvb hwb hvr hwr (by omega),
    hd hu hw hub hwb hur hwr huw]
  exact trans_both hord (memY hu hub hur) (memY hv hvb hvr) (memY hw hwb hwr)
    (bl_ne (l13 hu) (l13 hv) (by omega)) (bl_ne (l13 hv) (l13 hw) (by omega))
    (bl_ne (l13 hu) (l13 hw) huw)

end A

/-! ### The gauge -/

theorem gauge_one {q : Fin 12 → Covec} (hgau : Gauged q) {a b c d : ℕ} (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hd : d < 13)
    (hS : ({bl a, bl b, bl c, bl d} : Finset (Fin 13)) ∈ gaugeBrackets) :
    bits q a b c d = false := by
  have h := hgau _ hS
  rw [bracketSet_of_lt _ (bl_lt (by omega) (by omega) hab) (bl_lt (by omega) (by omega) hbc)
    (bl_lt (by omega) hd hcd)] at h
  simp [bits, negBit, not_lt.mpr h.le]

/-- **The gauge** (paper cor:gauge): in gauge, the pinned brackets have bit `0`. -/
theorem gauge_bits {q : Fin 12 → Covec} (hgau : Gauged q) :
    ∀ S ∈ gaugeTargets 12 1, bits q S.1 S.2.1 S.2.2.1 S.2.2.2 = false := by
  rw [gaugeTargets_12_1]
  intro S hS
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact gauge_one hgau (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)

end K12.Necessity
