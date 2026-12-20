import K12.Compute.Cases.Checker

/-!
# The packed table of the case-list checker: reading after writing

`Cases.get t i` is the 4-bit field `i` of `t`; `Cases.put t i w` ors `w` into field `i`.
-/

namespace K12.Cases

theorem testBit_get (t i b : Nat) :
    (get t i).testBit b = (decide (b < 4) && t.testBit (4 * i + b)) := by
  unfold get
  rw [show (15 : Nat) = 2 ^ 4 - 1 by rfl, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftRight, Bool.and_comm]

theorem testBit_of_lt16 {w b : Nat} (hw : w < 16) (hb : 4 ≤ b) : w.testBit b = false := by
  apply Nat.testBit_lt_two_pow
  calc w < 16 := hw
    _ = 2 ^ 4 := rfl
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb

theorem get_put (t i w j : Nat) (hw : w < 16) :
    get (put t i w) j = if j = i then get t i ||| w else get t j := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_get]
  unfold put
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  split
  · subst j
    rw [Nat.testBit_or, testBit_get]
    by_cases hb : b < 4
    · simp [hb]
    · simp [hb]
      exact testBit_of_lt16 hw (by omega)
  · rw [testBit_get]
    by_cases hb : b < 4
    · simp only [hb, decide_true, Bool.true_and]
      rcases Nat.lt_or_ge (4 * j + b) (4 * i) with h | h
      · simp [show ¬ (4 * j + b ≥ 4 * i) by omega]
      · have : 4 ≤ 4 * j + b - 4 * i := by
          rcases Nat.lt_or_gt_of_ne ‹j ≠ i› with h' | h' <;> omega
        simp [testBit_of_lt16 hw this]
    · simp [hb]

theorem get_put_self (t i w : Nat) (hw : w < 16) (h : get t i = 0 ∨ get t i = w) :
    get (put t i w) i = w := by
  simp only [get_put t i w i hw, ↓reduceIte]
  rcases h with h | h <;> rw [h]
  · simp
  · simp

theorem get_put_ne (t i w j : Nat) (hw : w < 16) (h : j ≠ i) : get (put t i w) j = get t j := by
  simp only [get_put t i w j hw, h, ↓reduceIte]

theorem get_zero (i : Nat) : get 0 i = 0 := by simp [get]

end K12.Cases
