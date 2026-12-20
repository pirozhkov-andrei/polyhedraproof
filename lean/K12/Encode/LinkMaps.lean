import K12.Encode.Link

/-!
# The link-cycle facts for the 59 maps

`linkOkB` on each map is a kernel computation (about 1 s per map).
-/

namespace K12.Encode

theorem map01_linkOkB : map01.linkOkB = true := by decide +kernel
theorem map02_linkOkB : map02.linkOkB = true := by decide +kernel
theorem map03_linkOkB : map03.linkOkB = true := by decide +kernel
theorem map04_linkOkB : map04.linkOkB = true := by decide +kernel
theorem map05_linkOkB : map05.linkOkB = true := by decide +kernel
theorem map06_linkOkB : map06.linkOkB = true := by decide +kernel
theorem map07_linkOkB : map07.linkOkB = true := by decide +kernel
theorem map08_linkOkB : map08.linkOkB = true := by decide +kernel
theorem map09_linkOkB : map09.linkOkB = true := by decide +kernel
theorem map10_linkOkB : map10.linkOkB = true := by decide +kernel
theorem map11_linkOkB : map11.linkOkB = true := by decide +kernel
theorem map12_linkOkB : map12.linkOkB = true := by decide +kernel
theorem map13_linkOkB : map13.linkOkB = true := by decide +kernel
theorem map14_linkOkB : map14.linkOkB = true := by decide +kernel
theorem map15_linkOkB : map15.linkOkB = true := by decide +kernel
theorem map16_linkOkB : map16.linkOkB = true := by decide +kernel
theorem map17_linkOkB : map17.linkOkB = true := by decide +kernel
theorem map18_linkOkB : map18.linkOkB = true := by decide +kernel
theorem map19_linkOkB : map19.linkOkB = true := by decide +kernel
theorem map20_linkOkB : map20.linkOkB = true := by decide +kernel
theorem map21_linkOkB : map21.linkOkB = true := by decide +kernel
theorem map22_linkOkB : map22.linkOkB = true := by decide +kernel
theorem map23_linkOkB : map23.linkOkB = true := by decide +kernel
theorem map24_linkOkB : map24.linkOkB = true := by decide +kernel
theorem map25_linkOkB : map25.linkOkB = true := by decide +kernel
theorem map26_linkOkB : map26.linkOkB = true := by decide +kernel
theorem map27_linkOkB : map27.linkOkB = true := by decide +kernel
theorem map28_linkOkB : map28.linkOkB = true := by decide +kernel
theorem map29_linkOkB : map29.linkOkB = true := by decide +kernel
theorem map30_linkOkB : map30.linkOkB = true := by decide +kernel
theorem map31_linkOkB : map31.linkOkB = true := by decide +kernel
theorem map32_linkOkB : map32.linkOkB = true := by decide +kernel
theorem map33_linkOkB : map33.linkOkB = true := by decide +kernel
theorem map34_linkOkB : map34.linkOkB = true := by decide +kernel
theorem map35_linkOkB : map35.linkOkB = true := by decide +kernel
theorem map36_linkOkB : map36.linkOkB = true := by decide +kernel
theorem map37_linkOkB : map37.linkOkB = true := by decide +kernel
theorem map38_linkOkB : map38.linkOkB = true := by decide +kernel
theorem map39_linkOkB : map39.linkOkB = true := by decide +kernel
theorem map40_linkOkB : map40.linkOkB = true := by decide +kernel
theorem map41_linkOkB : map41.linkOkB = true := by decide +kernel
theorem map42_linkOkB : map42.linkOkB = true := by decide +kernel
theorem map43_linkOkB : map43.linkOkB = true := by decide +kernel
theorem map44_linkOkB : map44.linkOkB = true := by decide +kernel
theorem map45_linkOkB : map45.linkOkB = true := by decide +kernel
theorem map46_linkOkB : map46.linkOkB = true := by decide +kernel
theorem map47_linkOkB : map47.linkOkB = true := by decide +kernel
theorem map48_linkOkB : map48.linkOkB = true := by decide +kernel
theorem map49_linkOkB : map49.linkOkB = true := by decide +kernel
theorem map50_linkOkB : map50.linkOkB = true := by decide +kernel
theorem map51_linkOkB : map51.linkOkB = true := by decide +kernel
theorem map52_linkOkB : map52.linkOkB = true := by decide +kernel
theorem map53_linkOkB : map53.linkOkB = true := by decide +kernel
theorem map54_linkOkB : map54.linkOkB = true := by decide +kernel
theorem map55_linkOkB : map55.linkOkB = true := by decide +kernel
theorem map56_linkOkB : map56.linkOkB = true := by decide +kernel
theorem map57_linkOkB : map57.linkOkB = true := by decide +kernel
theorem map58_linkOkB : map58.linkOkB = true := by decide +kernel
theorem map59_linkOkB : map59.linkOkB = true := by decide +kernel

/-- All 59 maps pass the link-cycle check. -/
theorem mapList_linkOkB : mapList.all MapData.linkOkB = true := by
  simp only [mapList, List.all_cons, List.all_nil, Bool.and_true,
    map01_linkOkB, map02_linkOkB, map03_linkOkB, map04_linkOkB, map05_linkOkB,
    map06_linkOkB, map07_linkOkB, map08_linkOkB, map09_linkOkB, map10_linkOkB,
    map11_linkOkB, map12_linkOkB, map13_linkOkB, map14_linkOkB, map15_linkOkB,
    map16_linkOkB, map17_linkOkB, map18_linkOkB, map19_linkOkB, map20_linkOkB,
    map21_linkOkB, map22_linkOkB, map23_linkOkB, map24_linkOkB, map25_linkOkB,
    map26_linkOkB, map27_linkOkB, map28_linkOkB, map29_linkOkB, map30_linkOkB,
    map31_linkOkB, map32_linkOkB, map33_linkOkB, map34_linkOkB, map35_linkOkB,
    map36_linkOkB, map37_linkOkB, map38_linkOkB, map39_linkOkB, map40_linkOkB,
    map41_linkOkB, map42_linkOkB, map43_linkOkB, map44_linkOkB, map45_linkOkB,
    map46_linkOkB, map47_linkOkB, map48_linkOkB, map49_linkOkB, map50_linkOkB,
    map51_linkOkB, map52_linkOkB, map53_linkOkB, map54_linkOkB, map55_linkOkB,
    map56_linkOkB, map57_linkOkB, map58_linkOkB, map59_linkOkB]

/-- Each of the 59 maps satisfies `MapData.LinkOk`. -/
theorem maps59_linkOk (k : Fin 59) : (maps59 k).LinkOk := by
  have hw := List.all_eq_true.mp mapList_wellFormedB
  have hl := List.all_eq_true.mp mapList_linkOkB
  unfold maps59
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [mapList])]
  exact MapData.linkOk_of_linkOkB _ (hw _ (List.getElem_mem _)) (hl _ (List.getElem_mem _))

end K12.Encode
