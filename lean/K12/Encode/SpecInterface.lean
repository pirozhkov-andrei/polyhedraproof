import K12.Encode.Spec

/-!
# Interface lemmas for the geometric side

`Spec` is stated with the encoder's bits: `x` on sorted 4-tuples and the derived `X`, `o`,
`ord`, `orientRhs`. A realization supplies an alternating sign function (a determinant
`χ a b c d = det(q_a, q_b, q_c, q_d)`), so these lemmas translate once and for all:

* `Spec.X_of_alternating`: if `x` is `χ < 0` on sorted tuples of labels for an alternating,
  nowhere-zero (on distinct labels) `χ : ... → Int`, then `X x a b c d = decide (χ a b c d < 0)`
  for all distinct labels; `Spec.X_of_flips` is the same for any Boolean alternating function
  (for `χ` valued in another ordered ring, apply it to `fun a b c d => decide (χ a b c d < 0)`).
* `Spec.ord_eq_o`: for distinct nonzero labels, `ord x i j k l = o x i j k l`, i.e. the formula
  `X_{0ijk} ⊕ X_{0ijl} ⊕ X_{ijkl}` holds in every index order.
* `Spec.orientRhs_eq_parity`: the right-hand side of the orientation equation is the parity of
  the number of faces `v ∉ {f, g, z0, z1}` with `C_v ∧ B_v` (paper lem:parity); `m.faces` is
  `[1, ..., n]` without repetitions, so this count is `#{v ∈ 1..n | ...}`.

Labels range over a predicate `L` (e.g. `fun i => i ≤ n`: the plane at infinity and the faces).
-/

namespace K12.Encode

open Layers

theorem insertSorted_comm (u v : Nat) (l : List Nat) :
    insertSorted u (insertSorted v l) = insertSorted v (insertSorted u l) := by
  induction l with
  | nil =>
    simp only [insertSorted]
    by_cases h1 : u ≤ v <;> by_cases h2 : v ≤ u <;> simp [h1, h2] <;> omega
  | cons z l ih =>
    simp only [insertSorted]
    by_cases h1 : u ≤ z <;> by_cases h2 : v ≤ z <;> simp [insertSorted, h1, h2, ih] <;>
      by_cases h3 : u ≤ v <;> by_cases h4 : v ≤ u <;> simp [h3, h4] <;> omega

namespace Spec

/-- `N` is alternating on the labels `L`: each adjacent transposition of four distinct labels
complements it. -/
structure Flips (L : Nat → Prop) (N : BracketBits) : Prop where
  s12 : ∀ a b c d, L a → L b → L c → L d → a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    N b a c d = !N a b c d
  s23 : ∀ a b c d, L a → L b → L c → L d → a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    N a c b d = !N a b c d
  s34 : ∀ a b c d, L a → L b → L c → L d → a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    N a b d c = !N a b c d

/-- Two alternating functions that agree on sorted tuples of labels agree on all tuples of
distinct labels (the 24 orders of four labels, each sorted by adjacent transpositions). -/
theorem Flips.agree {L : Nat → Prop} {F G : BracketBits} (hF : Flips L F) (hG : Flips L G)
    (hs : ∀ a b c d, L a → L b → L c → L d → a < b → b < c → c < d → F a b c d = G a b c d)
    {a b c d : Nat} (la : L a) (lb : L b) (lc : L c) (ld : L d) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : F a b c d = G a b c d := by
  have r12 : ∀ N : BracketBits, Flips L N → ∀ a b c d, L a → L b → L c → L d → a ≠ b → a ≠ c →
      a ≠ d → b ≠ c → b ≠ d → c ≠ d → b < a → N a b c d = !N b a c d :=
    fun N h a b c d la lb lc ld h1 h2 h3 h4 h5 h6 _ =>
      h.s12 b a c d lb la lc ld (Ne.symm h1) h4 h5 h2 h3 h6
  have r23 : ∀ N : BracketBits, Flips L N → ∀ a b c d, L a → L b → L c → L d → a ≠ b → a ≠ c →
      a ≠ d → b ≠ c → b ≠ d → c ≠ d → c < b → N a b c d = !N a c b d :=
    fun N h a b c d la lb lc ld h1 h2 h3 h4 h5 h6 _ =>
      h.s23 a c b d la lc lb ld h2 h1 h3 (Ne.symm h4) h6 h5
  have r34 : ∀ N : BracketBits, Flips L N → ∀ a b c d, L a → L b → L c → L d → a ≠ b → a ≠ c →
      a ≠ d → b ≠ c → b ≠ d → c ≠ d → d < c → N a b c d = !N a b d c :=
    fun N h a b c d la lb lc ld h1 h2 h3 h4 h5 h6 _ =>
      h.s34 a b d c la lb ld lc h1 h3 h2 h5 h4 (Ne.symm h6)
  have F12 := r12 F hF; have F23 := r23 F hF; have F34 := r34 F hF
  have G12 := r12 G hG; have G23 := r23 G hG; have G34 := r34 G hG
  rcases Nat.lt_or_gt_of_ne hab with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne had with h3 | h3 <;> rcases Nat.lt_or_gt_of_ne hbc with h4 | h4 <;>
    rcases Nat.lt_or_gt_of_ne hbd with h5 | h5 <;> rcases Nat.lt_or_gt_of_ne hcd with h6 | h6 <;>
    first
    | omega
    | simp (disch := first | assumption | omega) only
        [F12, F23, F34, G12, G23, G34, hs, Bool.not_not]

variable (x : BracketBits)

/-- On a sorted tuple, `X` is the bit itself. -/
theorem X_sorted {a b c d : Nat} (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    X x a b c d = x a b c d := by
  simp (disch := omega) only [X, sort4, isort, insertSorted, ite_eq_left,
    perm4Parity, decide_eq_false, Bool.xor_false]

theorem length_insertSorted (u : Nat) (l : List Nat) :
    (insertSorted u l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons z l ih => simp only [insertSorted]; split <;> simp [ih]

theorem isort_four (a b c d : Nat) : ∃ p q r t, isort [a, b, c, d] = [p, q, r, t] := by
  have h : (isort [a, b, c, d]).length = 4 := by simp [isort, length_insertSorted]
  match e : isort [a, b, c, d], h with
  | [p, q, r, t], _ => exact ⟨p, q, r, t, rfl⟩

/-- `X` through the sorted list. -/
theorem X_eq_of_isort {a b c d p q r t : Nat} (h : isort [a, b, c, d] = [p, q, r, t]) :
    X x a b c d = (x p q r t ^^ perm4Parity a b c d) := by
  simp only [X, sort4, h]

/-- Parity bookkeeping for the three adjacent transpositions. -/
theorem parity_flips (a b c d : Nat) (h1 : a ≠ b) (h4 : b ≠ c) (h6 : c ≠ d) :
    perm4Parity b a c d = !perm4Parity a b c d ∧ perm4Parity a c b d = !perm4Parity a b c d ∧
      perm4Parity a b d c = !perm4Parity a b c d := by
  have e1 : decide (a < b) = !decide (b < a) := by by_cases h : b < a <;> simp [h] <;> omega
  have e2 : decide (b < c) = !decide (c < b) := by by_cases h : c < b <;> simp [h] <;> omega
  have e3 : decide (c < d) = !decide (d < c) := by by_cases h : d < c <;> simp [h] <;> omega
  simp only [perm4Parity, e1, e2, e3]
  cases decide (b < a) <;> cases decide (c < a) <;> cases decide (d < a) <;>
    cases decide (c < b) <;> cases decide (d < b) <;> cases decide (d < c) <;> decide

/-- `X` complements under every adjacent transposition of distinct labels. -/
theorem X_flips (L : Nat → Prop) : Flips L (X x) := by
  constructor <;> intro a b c d _ _ _ _ h1 h2 h3 h4 h5 h6 <;>
    obtain ⟨p, q, r, t, h⟩ := isort_four a b c d
  · have h' : isort [b, a, c, d] = [p, q, r, t] := by
      rw [← h]; simp only [isort]; rw [insertSorted_comm]
    rw [X_eq_of_isort x h, X_eq_of_isort x h', (parity_flips a b c d h1 h4 h6).1]
    cases x p q r t <;> cases perm4Parity a b c d <;> rfl
  · have h' : isort [a, c, b, d] = [p, q, r, t] := by
      rw [← h]; simp only [isort]; rw [insertSorted_comm c b]
    rw [X_eq_of_isort x h, X_eq_of_isort x h', (parity_flips a b c d h1 h4 h6).2.1]
    cases x p q r t <;> cases perm4Parity a b c d <;> rfl
  · have h' : isort [a, b, d, c] = [p, q, r, t] := by
      rw [← h]; simp only [isort]; rw [insertSorted_comm d c]
    rw [X_eq_of_isort x h, X_eq_of_isort x h', (parity_flips a b c d h1 h4 h6).2.2]
    cases x p q r t <;> cases perm4Parity a b c d <;> rfl

/-- `X x` is the Boolean alternating function `N` on distinct labels if `x` is `N` on sorted
tuples of labels. -/
theorem X_of_flips {L : Nat → Prop} {N : BracketBits} (hN : Flips L N)
    (hx : ∀ a b c d, L a → L b → L c → L d → a < b → b < c → c < d → x a b c d = N a b c d)
    {a b c d : Nat} (la : L a) (lb : L b) (lc : L c) (ld : L d) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : X x a b c d = N a b c d :=
  Flips.agree (X_flips x L) hN
    (fun a b c d la lb lc ld h1 h2 h3 =>
      (X_sorted x h1 h2 h3).trans (hx a b c d la lb lc ld h1 h2 h3))
    la lb lc ld hab hac had hbc hbd hcd

/-- `χ` is alternating and nonzero on four distinct labels of `L` (a determinant of planes in
general position). -/
structure Alternating (L : Nat → Prop) (χ : Nat → Nat → Nat → Nat → Int) : Prop where
  s12 : ∀ a b c d, L a → L b → L c → L d → a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    χ b a c d = -χ a b c d
  s23 : ∀ a b c d, L a → L b → L c → L d → a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    χ a c b d = -χ a b c d
  s34 : ∀ a b c d, L a → L b → L c → L d → a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    χ a b d c = -χ a b c d
  ne_zero : ∀ a b c d, L a → L b → L c → L d → a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    χ a b c d ≠ 0

theorem Alternating.flips {L : Nat → Prop} {χ : Nat → Nat → Nat → Nat → Int}
    (h : Alternating L χ) : Flips L (fun a b c d => decide (χ a b c d < 0)) := by
  constructor <;> intro a b c d la lb lc ld h1 h2 h3 h4 h5 h6 <;>
    have hne := h.ne_zero a b c d la lb lc ld h1 h2 h3 h4 h5 h6
  · rw [h.s12 a b c d la lb lc ld h1 h2 h3 h4 h5 h6]
    by_cases hl : χ a b c d < 0 <;> simp [hl] <;> omega
  · rw [h.s23 a b c d la lb lc ld h1 h2 h3 h4 h5 h6]
    by_cases hl : χ a b c d < 0 <;> simp [hl] <;> omega
  · rw [h.s34 a b c d la lb lc ld h1 h2 h3 h4 h5 h6]
    by_cases hl : χ a b c d < 0 <;> simp [hl] <;> omega

/-- If `x` on sorted tuples of labels is the sign bit of an alternating `χ`, then so is `X x` on
every tuple of distinct labels: `X x a b c d = decide (χ a b c d < 0)`. -/
theorem X_of_alternating {L : Nat → Prop} {χ : Nat → Nat → Nat → Nat → Int}
    (hχ : Alternating L χ)
    (hx : ∀ a b c d, L a → L b → L c → L d → a < b → b < c → c < d →
      x a b c d = decide (χ a b c d < 0))
    {a b c d : Nat} (la : L a) (lb : L b) (lc : L c) (ld : L d) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    X x a b c d = decide (χ a b c d < 0) :=
  X_of_flips x hχ.flips hx la lb lc ld hab hac had hbc hbd hcd

/-- For distinct nonzero labels, `Ord(i,j;k,l) = X_{0ijk} ⊕ X_{0ijl} ⊕ X_{ijkl}` in every index
order (paper thm:order): the complementations in `ord` are those of `X`. -/
theorem ord_eq_o {i j k l : Nat} (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ord x i j k l = o x i j k l := by
  have F := X_flips x (fun _ => True)
  have e0k : X x 0 j i k = !X x 0 i j k :=
    F.s23 0 i j k trivial trivial trivial trivial (Ne.symm hi) (Ne.symm hj) (Ne.symm hk) hij hik
      hjk
  have e0l : X x 0 j i l = !X x 0 i j l :=
    F.s23 0 i j l trivial trivial trivial trivial (Ne.symm hi) (Ne.symm hj) (Ne.symm hl) hij hil
      hjl
  have eij : X x j i k l = !X x i j k l :=
    F.s12 i j k l trivial trivial trivial trivial hij hik hil hjk hjl hkl
  have ekl : X x i j l k = !X x i j k l :=
    F.s34 i j k l trivial trivial trivial trivial hij hik hil hjk hjl hkl
  have ejilk : X x j i l k = X x i j k l := by
    rw [F.s12 i j l k trivial trivial trivial trivial hij hil hik hjl hjk (Ne.symm hkl), ekl,
      Bool.not_not]
  unfold ord o
  by_cases h1 : j < i <;> by_cases h2 : l < k <;> simp only [h1, h2, ite_true, ite_false] <;>
    simp only [e0k, e0l, eij, ekl, ejilk] <;>
    cases X x 0 i j k <;> cases X x 0 i j l <;> cases X x i j k l <;> rfl

/-- A left fold that XORs `T v` into the accumulator for the `v` outside `P` is the parity of
the number of such `v` with `T v`. -/
theorem foldl_xor_eq_parity (P : Nat → Prop) [DecidablePred P] (T : Nat → Bool) (l : List Nat)
    (b : Bool) :
    l.foldl (fun acc v => if P v then acc else acc ^^ T v) b =
      (b ^^ decide (l.countP (fun v => !decide (P v) && T v) % 2 = 1)) := by
  induction l generalizing b with
  | nil => simp
  | cons v l ih =>
    rw [List.foldl_cons, ih, List.countP_cons]
    generalize l.countP (fun v => !decide (P v) && T v) = k
    by_cases hp : P v <;> simp only [hp, ite_true, ite_false, decide_true, decide_false,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and] <;>
      cases hT : T v <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.add_zero,
        Bool.xor_false] <;> by_cases hk : k % 2 = 1 <;> cases b <;> simp [hk] <;> omega

variable (m : MapData)

/-- The orientation equation's right-hand side as a parity (paper lem:parity): with
`g = linkStart f` and `(z0, z1) = Ends(f,g)`, `orientRhs f` is `1` iff an odd number of faces
`v ∉ {f, g, z0, z1}` have `C_v ∧ B_v` (`parityTerm`: `C_v = OnB(f,v;g)`,
`B_v = Ord(f,g;z1,z0) ⊕ Ord(f,g;z1,v)`). -/
theorem orientRhs_eq_parity (f : Nat) :
    orientRhs x m f =
      decide ((m.faces.countP fun v =>
        !decide (v = f ∨ v = m.linkStart f ∨ v = (m.endPair f (m.linkStart f)).1 ∨
            v = (m.endPair f (m.linkStart f)).2) &&
          parityTerm x m f (m.linkStart f) (m.endPair f (m.linkStart f)).1
            (m.endPair f (m.linkStart f)).2 v) % 2 = 1) := by
  unfold orientRhs
  rw [foldl_xor_eq_parity (fun v => v = f ∨ v = m.linkStart f ∨
    v = (m.endPair f (m.linkStart f)).1 ∨ v = (m.endPair f (m.linkStart f)).2)]
  exact Bool.false_xor _

end Spec

end K12.Encode
