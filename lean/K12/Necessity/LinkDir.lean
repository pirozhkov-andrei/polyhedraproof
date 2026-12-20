import K12.Encode.LinkMaps

/-!
# Direction of the encoder's link cycles

`MapData.linkDirB`: in every link cycle `[c_0, c_1, …, c_last]` the second entry is smaller than
the last one, i.e. the traversal goes from the start `c_0` to the smaller of its two link
neighbours (paper sec:geometric, "In release 1.0.0 each traversal starts at the smallest label in
the link and proceeds to the smaller of its two neighbours"). Checked on the 59 maps by the kernel;
used to identify the encoder's link order with `NeighbourlyMap.linkPerm`
(`K12/Necessity/Glue.lean`).
-/

namespace K12.Encode

namespace MapData

/-- The second entry of every link cycle is smaller than its last entry. -/
def linkDirB (m : MapData) : Bool :=
  m.faces.all fun f => decide ((m.linkCycle f).getD 1 0 < (m.linkCycle f).getLastD 0)

end MapData

theorem map01_linkDirB : map01.linkDirB = true := by decide +kernel
theorem map02_linkDirB : map02.linkDirB = true := by decide +kernel
theorem map03_linkDirB : map03.linkDirB = true := by decide +kernel
theorem map04_linkDirB : map04.linkDirB = true := by decide +kernel
theorem map05_linkDirB : map05.linkDirB = true := by decide +kernel
theorem map06_linkDirB : map06.linkDirB = true := by decide +kernel
theorem map07_linkDirB : map07.linkDirB = true := by decide +kernel
theorem map08_linkDirB : map08.linkDirB = true := by decide +kernel
theorem map09_linkDirB : map09.linkDirB = true := by decide +kernel
theorem map10_linkDirB : map10.linkDirB = true := by decide +kernel
theorem map11_linkDirB : map11.linkDirB = true := by decide +kernel
theorem map12_linkDirB : map12.linkDirB = true := by decide +kernel
theorem map13_linkDirB : map13.linkDirB = true := by decide +kernel
theorem map14_linkDirB : map14.linkDirB = true := by decide +kernel
theorem map15_linkDirB : map15.linkDirB = true := by decide +kernel
theorem map16_linkDirB : map16.linkDirB = true := by decide +kernel
theorem map17_linkDirB : map17.linkDirB = true := by decide +kernel
theorem map18_linkDirB : map18.linkDirB = true := by decide +kernel
theorem map19_linkDirB : map19.linkDirB = true := by decide +kernel
theorem map20_linkDirB : map20.linkDirB = true := by decide +kernel
theorem map21_linkDirB : map21.linkDirB = true := by decide +kernel
theorem map22_linkDirB : map22.linkDirB = true := by decide +kernel
theorem map23_linkDirB : map23.linkDirB = true := by decide +kernel
theorem map24_linkDirB : map24.linkDirB = true := by decide +kernel
theorem map25_linkDirB : map25.linkDirB = true := by decide +kernel
theorem map26_linkDirB : map26.linkDirB = true := by decide +kernel
theorem map27_linkDirB : map27.linkDirB = true := by decide +kernel
theorem map28_linkDirB : map28.linkDirB = true := by decide +kernel
theorem map29_linkDirB : map29.linkDirB = true := by decide +kernel
theorem map30_linkDirB : map30.linkDirB = true := by decide +kernel
theorem map31_linkDirB : map31.linkDirB = true := by decide +kernel
theorem map32_linkDirB : map32.linkDirB = true := by decide +kernel
theorem map33_linkDirB : map33.linkDirB = true := by decide +kernel
theorem map34_linkDirB : map34.linkDirB = true := by decide +kernel
theorem map35_linkDirB : map35.linkDirB = true := by decide +kernel
theorem map36_linkDirB : map36.linkDirB = true := by decide +kernel
theorem map37_linkDirB : map37.linkDirB = true := by decide +kernel
theorem map38_linkDirB : map38.linkDirB = true := by decide +kernel
theorem map39_linkDirB : map39.linkDirB = true := by decide +kernel
theorem map40_linkDirB : map40.linkDirB = true := by decide +kernel
theorem map41_linkDirB : map41.linkDirB = true := by decide +kernel
theorem map42_linkDirB : map42.linkDirB = true := by decide +kernel
theorem map43_linkDirB : map43.linkDirB = true := by decide +kernel
theorem map44_linkDirB : map44.linkDirB = true := by decide +kernel
theorem map45_linkDirB : map45.linkDirB = true := by decide +kernel
theorem map46_linkDirB : map46.linkDirB = true := by decide +kernel
theorem map47_linkDirB : map47.linkDirB = true := by decide +kernel
theorem map48_linkDirB : map48.linkDirB = true := by decide +kernel
theorem map49_linkDirB : map49.linkDirB = true := by decide +kernel
theorem map50_linkDirB : map50.linkDirB = true := by decide +kernel
theorem map51_linkDirB : map51.linkDirB = true := by decide +kernel
theorem map52_linkDirB : map52.linkDirB = true := by decide +kernel
theorem map53_linkDirB : map53.linkDirB = true := by decide +kernel
theorem map54_linkDirB : map54.linkDirB = true := by decide +kernel
theorem map55_linkDirB : map55.linkDirB = true := by decide +kernel
theorem map56_linkDirB : map56.linkDirB = true := by decide +kernel
theorem map57_linkDirB : map57.linkDirB = true := by decide +kernel
theorem map58_linkDirB : map58.linkDirB = true := by decide +kernel
theorem map59_linkDirB : map59.linkDirB = true := by decide +kernel

/-- All 59 maps pass the direction check. -/
theorem mapList_linkDirB : mapList.all MapData.linkDirB = true := by
  simp only [mapList, List.all_cons, List.all_nil, Bool.and_true,
    map01_linkDirB, map02_linkDirB, map03_linkDirB, map04_linkDirB, map05_linkDirB,
    map06_linkDirB, map07_linkDirB, map08_linkDirB, map09_linkDirB, map10_linkDirB,
    map11_linkDirB, map12_linkDirB, map13_linkDirB, map14_linkDirB, map15_linkDirB,
    map16_linkDirB, map17_linkDirB, map18_linkDirB, map19_linkDirB, map20_linkDirB,
    map21_linkDirB, map22_linkDirB, map23_linkDirB, map24_linkDirB, map25_linkDirB,
    map26_linkDirB, map27_linkDirB, map28_linkDirB, map29_linkDirB, map30_linkDirB,
    map31_linkDirB, map32_linkDirB, map33_linkDirB, map34_linkDirB, map35_linkDirB,
    map36_linkDirB, map37_linkDirB, map38_linkDirB, map39_linkDirB, map40_linkDirB,
    map41_linkDirB, map42_linkDirB, map43_linkDirB, map44_linkDirB, map45_linkDirB,
    map46_linkDirB, map47_linkDirB, map48_linkDirB, map49_linkDirB, map50_linkDirB,
    map51_linkDirB, map52_linkDirB, map53_linkDirB, map54_linkDirB, map55_linkDirB,
    map56_linkDirB, map57_linkDirB, map58_linkDirB, map59_linkDirB]

/-- Each of the 59 maps passes the direction check. -/
theorem maps59_linkDirB (k : Fin 59) : (maps59 k).linkDirB = true := by
  have hl := List.all_eq_true.mp mapList_linkDirB
  unfold maps59
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [mapList])]
  exact hl _ (List.getElem_mem _)

end K12.Encode
