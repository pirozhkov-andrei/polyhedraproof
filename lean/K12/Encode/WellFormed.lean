import K12.Encode.Sound
import K12.Encode.Data59

/-!
# The 59 maps are well formed

`MapData.WellFormed` (what the soundness theorem needs of a map) follows from a cheap
Boolean check: every vertex is a triple of three distinct faces, and every ordered pair of
distinct faces lies in exactly two vertices. The check is run on the 59 maps by the kernel.
-/

namespace K12.Encode

namespace MapData

/-- A vertex is a strictly increasing triple of faces. -/
def tripleOk (n : Nat) (t : Nat × Nat × Nat) : Bool :=
  Nat.blt 0 t.1 && Nat.blt t.1 t.2.1 && Nat.blt t.2.1 t.2.2 && Nat.ble t.2.2 n

/-- The Boolean structural check behind `WellFormed`: at least two faces, every vertex a
strictly increasing triple of faces, every pair `i < j` of faces in exactly two vertices. -/
def wellFormedB (m : MapData) : Bool :=
  Nat.ble 2 m.n && m.triples.all (tripleOk m.n) &&
  m.faces.all (fun i => m.faces.all (fun j => Nat.ble j i || Nat.beq (m.thirds i j).length 2))

theorem thirds_comm (m : MapData) (i j : Nat) : m.thirds i j = m.thirds j i := by
  unfold thirds
  congr 1
  funext t
  rw [Bool.and_comm (triHas t i), Sound.thirdOf_comm]

theorem thirdOf_iff (t : Nat × Nat × Nat) (i j u : Nat)
    (hd : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    (hij : i ≠ j) (hi : triHas t i = true) (hj : triHas t j = true) (hui : u ≠ i) (huj : u ≠ j) :
    triHas t u = true ↔ thirdOf t i j = u := by
  obtain ⟨p, q, r⟩ := t
  simp only [triHas, thirdOf, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.and_eq_true,
    ne_eq] at hi hj hd ⊢
  split <;> (try split) <;> omega

theorem mem_thirds (m : MapData) (i j u : Nat) :
    u ∈ m.thirds i j ↔
      ∃ t ∈ m.triples, triHas t i = true ∧ triHas t j = true ∧ thirdOf t i j = u := by
  unfold thirds
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, h⟩
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      cases h
      exact ⟨t, ht, hc.1, hc.2, rfl⟩
    · cases h
  · rintro ⟨t, ht, hi, hj, rfl⟩
    exact ⟨t, ht, by simp [hi, hj]⟩

theorem isReal_iff (m : MapData) (a b c : Nat) :
    m.isReal a b c = true ↔
      ∃ t ∈ m.triples, triHas t a = true ∧ triHas t b = true ∧ triHas t c = true := by
  simp [isReal, List.any_eq_true, Bool.and_eq_true, and_assoc]

theorem wellFormed_of_wellFormedB (m : MapData) (h : m.wellFormedB = true) : m.WellFormed := by
  simp only [wellFormedB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨hn, ht⟩, hp⟩ := h
  have ht : ∀ t ∈ m.triples, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
    intro t htm
    have := ht t htm
    simp only [tripleOk, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at this
    omega
  refine ⟨hn, fun i j u hi hj hu hij hui huj => ?_⟩
  have hi' : i ∈ m.faces := by simp only [faces, List.mem_range'_1, IsFace] at hi ⊢; omega
  have hj' : j ∈ m.faces := by simp only [faces, List.mem_range'_1, IsFace] at hj ⊢; omega
  have hlen : (m.thirds i j).length = 2 := by
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact (hp i hi' j hj').resolve_left (by omega)
    · rw [thirds_comm]; exact (hp j hj' i hi').resolve_left (by omega)
  have key : m.isReal i j u = true ↔ u ∈ m.thirds i j := by
    rw [isReal_iff, mem_thirds]
    constructor
    · rintro ⟨t, htm, h1, h2, h3⟩
      have hd := ht t htm
      exact ⟨t, htm, h1, h2, (thirdOf_iff t i j u hd hij h1 h2 hui huj).mp h3⟩
    · rintro ⟨t, htm, h1, h2, h3⟩
      have hd := ht t htm
      exact ⟨t, htm, h1, h2, (thirdOf_iff t i j u hd hij h1 h2 hui huj).mpr h3⟩
  rw [key]
  unfold endPair
  generalize m.thirds i j = L at hlen
  match L, hlen with
  | [a, b], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

end MapData

/-! The check on each of the 59 maps (kernel computation, about 1 s each). -/

theorem map01_wellFormedB : map01.wellFormedB = true := by decide +kernel
theorem map02_wellFormedB : map02.wellFormedB = true := by decide +kernel
theorem map03_wellFormedB : map03.wellFormedB = true := by decide +kernel
theorem map04_wellFormedB : map04.wellFormedB = true := by decide +kernel
theorem map05_wellFormedB : map05.wellFormedB = true := by decide +kernel
theorem map06_wellFormedB : map06.wellFormedB = true := by decide +kernel
theorem map07_wellFormedB : map07.wellFormedB = true := by decide +kernel
theorem map08_wellFormedB : map08.wellFormedB = true := by decide +kernel
theorem map09_wellFormedB : map09.wellFormedB = true := by decide +kernel
theorem map10_wellFormedB : map10.wellFormedB = true := by decide +kernel
theorem map11_wellFormedB : map11.wellFormedB = true := by decide +kernel
theorem map12_wellFormedB : map12.wellFormedB = true := by decide +kernel
theorem map13_wellFormedB : map13.wellFormedB = true := by decide +kernel
theorem map14_wellFormedB : map14.wellFormedB = true := by decide +kernel
theorem map15_wellFormedB : map15.wellFormedB = true := by decide +kernel
theorem map16_wellFormedB : map16.wellFormedB = true := by decide +kernel
theorem map17_wellFormedB : map17.wellFormedB = true := by decide +kernel
theorem map18_wellFormedB : map18.wellFormedB = true := by decide +kernel
theorem map19_wellFormedB : map19.wellFormedB = true := by decide +kernel
theorem map20_wellFormedB : map20.wellFormedB = true := by decide +kernel
theorem map21_wellFormedB : map21.wellFormedB = true := by decide +kernel
theorem map22_wellFormedB : map22.wellFormedB = true := by decide +kernel
theorem map23_wellFormedB : map23.wellFormedB = true := by decide +kernel
theorem map24_wellFormedB : map24.wellFormedB = true := by decide +kernel
theorem map25_wellFormedB : map25.wellFormedB = true := by decide +kernel
theorem map26_wellFormedB : map26.wellFormedB = true := by decide +kernel
theorem map27_wellFormedB : map27.wellFormedB = true := by decide +kernel
theorem map28_wellFormedB : map28.wellFormedB = true := by decide +kernel
theorem map29_wellFormedB : map29.wellFormedB = true := by decide +kernel
theorem map30_wellFormedB : map30.wellFormedB = true := by decide +kernel
theorem map31_wellFormedB : map31.wellFormedB = true := by decide +kernel
theorem map32_wellFormedB : map32.wellFormedB = true := by decide +kernel
theorem map33_wellFormedB : map33.wellFormedB = true := by decide +kernel
theorem map34_wellFormedB : map34.wellFormedB = true := by decide +kernel
theorem map35_wellFormedB : map35.wellFormedB = true := by decide +kernel
theorem map36_wellFormedB : map36.wellFormedB = true := by decide +kernel
theorem map37_wellFormedB : map37.wellFormedB = true := by decide +kernel
theorem map38_wellFormedB : map38.wellFormedB = true := by decide +kernel
theorem map39_wellFormedB : map39.wellFormedB = true := by decide +kernel
theorem map40_wellFormedB : map40.wellFormedB = true := by decide +kernel
theorem map41_wellFormedB : map41.wellFormedB = true := by decide +kernel
theorem map42_wellFormedB : map42.wellFormedB = true := by decide +kernel
theorem map43_wellFormedB : map43.wellFormedB = true := by decide +kernel
theorem map44_wellFormedB : map44.wellFormedB = true := by decide +kernel
theorem map45_wellFormedB : map45.wellFormedB = true := by decide +kernel
theorem map46_wellFormedB : map46.wellFormedB = true := by decide +kernel
theorem map47_wellFormedB : map47.wellFormedB = true := by decide +kernel
theorem map48_wellFormedB : map48.wellFormedB = true := by decide +kernel
theorem map49_wellFormedB : map49.wellFormedB = true := by decide +kernel
theorem map50_wellFormedB : map50.wellFormedB = true := by decide +kernel
theorem map51_wellFormedB : map51.wellFormedB = true := by decide +kernel
theorem map52_wellFormedB : map52.wellFormedB = true := by decide +kernel
theorem map53_wellFormedB : map53.wellFormedB = true := by decide +kernel
theorem map54_wellFormedB : map54.wellFormedB = true := by decide +kernel
theorem map55_wellFormedB : map55.wellFormedB = true := by decide +kernel
theorem map56_wellFormedB : map56.wellFormedB = true := by decide +kernel
theorem map57_wellFormedB : map57.wellFormedB = true := by decide +kernel
theorem map58_wellFormedB : map58.wellFormedB = true := by decide +kernel
theorem map59_wellFormedB : map59.wellFormedB = true := by decide +kernel

/-- All 59 maps pass the structural check. -/
theorem mapList_wellFormedB : mapList.all MapData.wellFormedB = true := by
  simp only [mapList, List.all_cons, List.all_nil, Bool.and_true,
    map01_wellFormedB, map02_wellFormedB, map03_wellFormedB, map04_wellFormedB, map05_wellFormedB,
    map06_wellFormedB, map07_wellFormedB, map08_wellFormedB, map09_wellFormedB, map10_wellFormedB,
    map11_wellFormedB, map12_wellFormedB, map13_wellFormedB, map14_wellFormedB, map15_wellFormedB,
    map16_wellFormedB, map17_wellFormedB, map18_wellFormedB, map19_wellFormedB, map20_wellFormedB,
    map21_wellFormedB, map22_wellFormedB, map23_wellFormedB, map24_wellFormedB, map25_wellFormedB,
    map26_wellFormedB, map27_wellFormedB, map28_wellFormedB, map29_wellFormedB, map30_wellFormedB,
    map31_wellFormedB, map32_wellFormedB, map33_wellFormedB, map34_wellFormedB, map35_wellFormedB,
    map36_wellFormedB, map37_wellFormedB, map38_wellFormedB, map39_wellFormedB, map40_wellFormedB,
    map41_wellFormedB, map42_wellFormedB, map43_wellFormedB, map44_wellFormedB, map45_wellFormedB,
    map46_wellFormedB, map47_wellFormedB, map48_wellFormedB, map49_wellFormedB, map50_wellFormedB,
    map51_wellFormedB, map52_wellFormedB, map53_wellFormedB, map54_wellFormedB, map55_wellFormedB,
    map56_wellFormedB, map57_wellFormedB, map58_wellFormedB, map59_wellFormedB]
/-- Each of the 59 maps satisfies `MapData.WellFormed`. -/
theorem maps59_wellFormed (k : Fin 59) : (maps59 k).WellFormed := by
  apply MapData.wellFormed_of_wellFormedB
  have h := List.all_eq_true.mp mapList_wellFormedB
  unfold maps59
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [mapList])]
  exact h _ (List.getElem_mem _)

end K12.Encode

namespace K12.Encode

/-- The soundness theorem for the 59 base formulas (gauge face 1): bits satisfying `Spec`
make the formula of map `k + 1` satisfiable. -/
theorem maps59_satisfiable_of_spec (k : Fin 59) (x : BracketBits) (s : Nat → Bool)
    (h : Spec (maps59 k) 1 x s) : (formula (maps59 k) 1).Satisfiable :=
  formula_satisfiable_of_spec (maps59 k) (maps59_wellFormed k) 1 x s h

end K12.Encode
