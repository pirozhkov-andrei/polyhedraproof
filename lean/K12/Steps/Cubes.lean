module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Set.Lattice.Indexed

/-!
# Cubes, splits and cube trees (paper: Section 9.1 `sub:cases`, def:cube, lem:split,
def:cubetree, thm:coverage, lem:closure)

Generic over a formula given by its set of models `Φ : Assignment → Prop`; `K12/Interface.lean`
instantiates `Φ` with the models of `K12.Encode.formula`. Variables are positive naturals, a
literal is a non-zero integer (DIMACS convention), an assignment is `ℕ → Bool`.

**Modelling choice.** A cube is a list of literals (no variable twice); the `2^k` children of a
split are indexed by `c : Fin (2^k)`, bit `j` of `c` choosing the sign of the `j`-th split
variable. A cube tree is an inductive type whose node carries a function from that index to the
subtrees, so it has exactly `2^|W|` children, one per child cube, as in def:cubetree. Closed cubes
(lem:closure) are an inductive predicate (the least set closed under the two rules), which is the
article's definition by induction on `V - |C|`.
-/

@[expose] public section

namespace K12.Cubes

/-- Assignments of the variables `1, 2, …` (the value at `0` is irrelevant). -/
abbrev Assignment := ℕ → Bool

/-- `α` satisfies the literal `l` (`l > 0`: variable `l` is true; `l < 0`: variable `-l` is
false). -/
def LitSat (α : Assignment) (l : ℤ) : Prop := α l.natAbs = decide (0 < l)

/-- A cube: non-zero literals, no variable twice (paper: def:cube). -/
def IsCube (C : List ℤ) : Prop := 0 ∉ C ∧ (C.map Int.natAbs).Nodup

/-- `α` satisfies every literal of `C`. -/
def CubeSat (α : Assignment) (C : List ℤ) : Prop := ∀ l ∈ C, LitSat α l

/-- `Φ ∧ C` is unsatisfiable. -/
def Refutes (Φ : Assignment → Prop) (C : List ℤ) : Prop := ∀ α, Φ α → ¬ CubeSat α C

/-- A split of `C`: a non-empty list of distinct variables none of which occurs in `C`
(paper: def:cube). -/
def IsSplit (C : List ℤ) (W : List ℕ) : Prop :=
  W ≠ [] ∧ W.Nodup ∧ ∀ w ∈ W, 0 < w ∧ w ∉ C.map Int.natAbs

/-- The child of `C` under `W` with index `c`: literal `w_j` if bit `j` of `c` is set, `¬w_j`
otherwise. -/
def child (C : List ℤ) (W : List ℕ) (c : ℕ) : List ℤ :=
  C ++ W.mapIdx (fun j w => if c.testBit j then (w : ℤ) else -(w : ℤ))

/-- Cube trees (paper: def:cubetree). -/
inductive CubeTree
  | leaf (C : List ℤ)
  | node (C : List ℤ) (W : List ℕ) (kids : Fin (2 ^ W.length) → CubeTree)

namespace CubeTree

/-- The label of the root. -/
def label : CubeTree → List ℤ
  | leaf C => C
  | node C _ _ => C

/-- Well-formedness: labels are cubes, each node carries a split of its label, and the child
with index `c` is labelled by the corresponding child cube. -/
def WF : CubeTree → Prop
  | leaf C => IsCube C
  | node C W kids => IsCube C ∧ IsSplit C W ∧ ∀ c, (kids c).label = child C W c ∧ (kids c).WF

/-- The labels of the leaves. -/
def leafLabels : CubeTree → Set (List ℤ)
  | leaf C => {C}
  | node _ _ kids => ⋃ c, (kids c).leafLabels

/-- The tree is refuted for `Φ`: `Φ ∧ L` is unsatisfiable for every leaf label `L`. -/
def Refuted (Φ : Assignment → Prop) (t : CubeTree) : Prop := ∀ L ∈ t.leafLabels, Refutes Φ L

end CubeTree

/-! ### Auxiliary facts -/

/-- The number whose bit `j` is the `j`-th entry of `l` (least significant bit first). -/
def bitsOf : List Bool → ℕ
  | [] => 0
  | b :: l => Nat.bit b (bitsOf l)

theorem bitsOf_lt (l : List Bool) : bitsOf l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsOf]
  | cons b l ih => simpa [bitsOf, List.length_cons] using ih

theorem testBit_bitsOf (l : List Bool) (j : ℕ) (hj : j < l.length) :
    (bitsOf l).testBit j = l[j] := by
  induction l generalizing j with
  | nil => simp at hj
  | cons b l ih =>
    cases j with
    | zero => simp [bitsOf]
    | succ j =>
      simp only [bitsOf, Nat.testBit_bit_succ, List.getElem_cons_succ]
      exact ih j (by simpa using hj)

theorem cubeSat_append {α : Assignment} {C D : List ℤ} :
    CubeSat α (C ++ D) ↔ CubeSat α C ∧ CubeSat α D := by
  simp only [CubeSat, List.mem_append]
  constructor
  · intro h; exact ⟨fun l hl => h l (Or.inl hl), fun l hl => h l (Or.inr hl)⟩
  · rintro ⟨h1, h2⟩ l (hl | hl)
    exacts [h1 l hl, h2 l hl]

theorem litSat_signed {α : Assignment} {w : ℕ} (hw : 0 < w) (b : Bool) :
    LitSat α (if b then (w : ℤ) else -(w : ℤ)) ↔ α w = b := by
  cases b <;> simp [LitSat, hw, show ¬ ((w : ℤ) < 0) by omega]

/-- `child` with the coercion of the split variables made explicit: the definition elaborates
`W` as a list of integers (`List ℕ ↪ List ℤ` through the list monad) before `mapIdx`. -/
theorem child_eq (C : List ℤ) (W : List ℕ) (c : ℕ) :
    child C W c = C ++ (W.map (Nat.cast : ℕ → ℤ)).mapIdx
      (fun j w => if c.testBit j then w else -w) := by
  simp [child, List.map_eq_flatMap]

/-- Satisfying a child cube: satisfy the parent and give each split variable the value of the
corresponding bit of the index. -/
theorem cubeSat_child_iff {α : Assignment} {C : List ℤ} {W : List ℕ} (hW : ∀ w ∈ W, 0 < w)
    (c : ℕ) :
    CubeSat α (child C W c) ↔
      CubeSat α C ∧ ∀ (j : ℕ) (hj : j < W.length), α W[j] = c.testBit j := by
  rw [child_eq, cubeSat_append]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h j hj
    have hj' : j < (W.map (Nat.cast : ℕ → ℤ)).length := by simpa using hj
    have := h _ (List.mem_mapIdx.mpr ⟨j, hj', rfl⟩)
    rw [List.getElem_map] at this
    exact (litSat_signed (hW _ (List.getElem_mem hj)) _).mp this
  · intro h l hl
    obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hl
    have hj' : j < W.length := by simpa using hj
    rw [List.getElem_map]
    exact (litSat_signed (hW _ (List.getElem_mem hj')) _).mpr (h j hj')

theorem eq_of_testBit_lt {k a b : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (h : ∀ j < k, a.testBit j = b.testBit j) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < k
  · exact h j hj
  · have hk : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right Nat.two_pos (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hk),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hk)]

theorem natAbs_mapIdx (W : List ℕ) (c : ℕ) :
    ((W.map (Nat.cast : ℕ → ℤ)).mapIdx
      (fun j w => if c.testBit j then w else -w)).map Int.natAbs = W := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_mapIdx]
  split <;> simp

/-- The children of a cube under a split are cubes (paper: def:cube). -/
theorem isCube_child {C : List ℤ} {W : List ℕ} (hC : IsCube C) (hW : IsSplit C W) (c : ℕ) :
    IsCube (child C W c) := by
  obtain ⟨_, hnd, hw⟩ := hW
  refine ⟨?_, ?_⟩
  · rw [child_eq, List.mem_append, not_or]
    refine ⟨hC.1, fun h => ?_⟩
    obtain ⟨j, hj, h⟩ := List.mem_mapIdx.mp h
    have hj' : j < W.length := by simpa using hj
    have := (hw _ (List.getElem_mem hj')).1
    rw [List.getElem_map] at h
    split at h <;> omega
  · rw [child_eq, List.map_append, natAbs_mapIdx, List.nodup_append]
    refine ⟨hC.2, hnd, ?_⟩
    intro a ha b hb hab
    subst hab
    exact (hw a hb).2 ha

/-- Every leaf label contains the label of the root, so an assignment satisfying a leaf label
satisfies the root (paper: proof of thm:coverage, "each label contains the label of its
parent"). -/
theorem cubeSat_label_of_mem_leafLabels {t : CubeTree} (ht : t.WF) {L : List ℤ}
    (hL : L ∈ t.leafLabels) {α : Assignment} (hα : CubeSat α L) : CubeSat α t.label := by
  induction t with
  | leaf C =>
    have hL : L = C := hL
    subst hL; exact hα
  | node C W kids ih =>
    obtain ⟨-, hW, hk⟩ := ht
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hL
    have h := ih c (hk c).2 hc
    rw [(hk c).1, child, cubeSat_append] at h
    exact h.1

/-- **lem:split**: every assignment satisfying `C` satisfies exactly one child under a split.
-/
theorem existsUnique_child {C : List ℤ} {W : List ℕ} (hW : IsSplit C W) {α : Assignment}
    (hα : CubeSat α C) : ∃! c : Fin (2 ^ W.length), CubeSat α (child C W c) := by
  have hpos : ∀ w ∈ W, 0 < w := fun w hw => (hW.2.2 w hw).1
  refine ⟨⟨bitsOf (W.map α), by simpa using bitsOf_lt (W.map α)⟩, ?_, ?_⟩
  · refine (cubeSat_child_iff hpos _).mpr ⟨hα, fun j hj => ?_⟩
    rw [testBit_bitsOf _ _ (by simpa using hj), List.getElem_map]
  · intro c hc
    rw [cubeSat_child_iff hpos] at hc
    apply Fin.ext
    refine eq_of_testBit_lt c.isLt (by simpa using bitsOf_lt (W.map α)) fun j hj => ?_
    rw [← hc.2 j hj, testBit_bitsOf _ _ (by simpa using hj), List.getElem_map]

/-- **thm:coverage (a)**: an assignment satisfying the root satisfies exactly one leaf label.
-/
theorem CubeTree.existsUnique_leaf {t : CubeTree} (ht : t.WF) {α : Assignment}
    (hα : CubeSat α t.label) : ∃! L, L ∈ t.leafLabels ∧ CubeSat α L := by
  induction t with
  | leaf C =>
    refine ⟨C, ⟨rfl, hα⟩, ?_⟩
    rintro L ⟨hL, -⟩
    exact hL
  | node C W kids ih =>
    obtain ⟨hC, hW, hk⟩ := ht
    have hroot : ∀ c, CubeSat α (kids c).label ↔ CubeSat α (child C W c) := fun c => by
      rw [(hk c).1]
    obtain ⟨c, hc, hcu⟩ := existsUnique_child hW hα
    obtain ⟨L, ⟨hL, hLα⟩, hLu⟩ := ih c (hk c).2 ((hroot c).mpr hc)
    refine ⟨L, ⟨Set.mem_iUnion.mpr ⟨c, hL⟩, hLα⟩, ?_⟩
    rintro L' ⟨hL', hL'α⟩
    obtain ⟨c', hc'⟩ := Set.mem_iUnion.mp hL'
    have : c' = c := hcu c' ((hroot c').mp (cubeSat_label_of_mem_leafLabels (hk c').2 hc' hL'α))
    subst this
    exact hLu L' ⟨hc', hL'α⟩

/-- **thm:coverage (b)**: a refuted cube tree refutes its root; with the empty root it refutes
`Φ`. -/
theorem CubeTree.refutes_label {Φ : Assignment → Prop} {t : CubeTree} (ht : t.WF)
    (hr : t.Refuted Φ) : Refutes Φ t.label := by
  intro α hΦ hα
  obtain ⟨L, ⟨hL, hLα⟩, -⟩ := CubeTree.existsUnique_leaf ht hα
  exact hr L hL α hΦ hLα

/-- Closed cubes for a set `R` of refuted cubes and a set `S` of recorded splits
(paper: lem:closure). -/
inductive Closed (R : Set (List ℤ)) (S : Set (List ℤ × List ℕ)) : List ℤ → Prop
  | refuted {C} : C ∈ R → Closed R S C
  | split {C W} : (C, W) ∈ S → IsSplit C W →
      (∀ c : Fin (2 ^ W.length), Closed R S (child C W c)) → Closed R S C

/-- **lem:closure**: a closed cube is the root of a well-formed cube tree whose leaves lie in `R`
and whose splits come from `S`; hence it is refuted if every cube of `R` is. -/
theorem Closed.exists_tree {R : Set (List ℤ)} {S : Set (List ℤ × List ℕ)} {C : List ℤ}
    (hC : Closed R S C) (hcube : IsCube C) :
    ∃ t : CubeTree, t.WF ∧ t.label = C ∧ t.leafLabels ⊆ R := by
  induction hC with
  | @refuted C hR => exact ⟨.leaf C, hcube, rfl, by simpa [CubeTree.leafLabels] using hR⟩
  | @split C W _ hW _ ih =>
    choose kids hwf hlab hsub using fun c => ih c (isCube_child hcube hW c)
    refine ⟨.node C W kids, ⟨hcube, hW, fun c => ⟨hlab c, hwf c⟩⟩, rfl, ?_⟩
    exact Set.iUnion_subset hsub

theorem Closed.refutes {Φ : Assignment → Prop} {R : Set (List ℤ)} {S : Set (List ℤ × List ℕ)}
    {C : List ℤ} (hC : Closed R S C) (hcube : IsCube C) (hR : ∀ L ∈ R, Refutes Φ L) :
    Refutes Φ C := by
  obtain ⟨t, hwf, rfl, hsub⟩ := hC.exists_tree hcube
  exact CubeTree.refutes_label hwf (fun L hL => hR L (hsub hL))

end K12.Cubes

end
