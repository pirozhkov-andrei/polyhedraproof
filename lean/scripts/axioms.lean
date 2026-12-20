import K12

/-! Axiom audit: run `lake lean scripts/axioms.lean` from `lean/` (it builds the imports
first). It prints one line per declaration. The expected output is `lean/AXIOMS.txt`;
`scripts/verify.sh` compares the two and fails if any line names an axiom other than
`propext`, `Classical.choice` and `Quot.sound` (so also on `sorryAx`, or on the auxiliary
axiom that `native_decide` adds). The first two lines are the final theorems. -/

#print axioms K12.theoremA
#print axioms K12.theoremA_article
#print axioms K12.satisfiable_of_weakRealization
#print axioms K12.unsat_of_cubeTree
#print axioms K12.SurfaceN.exists_realization
#print axioms K12.NeighbourlyMap.facePolygon_edgeSet
#print axioms K12.SurfaceN.isRealization_toMap
#print axioms K12.IsRealization.orientable
#print axioms K12.caseList
#print axioms K12.Cases.check_sound
#print axioms K12.NeighbourlyMap.exists_minimal
#print axioms K12.mapOf
#print axioms K12.mem_mapOf_triples
#print axioms K12.NeighbourlyMap.card_ends
#print axioms K12.NeighbourlyMap.linkSeq_bijOn
#print axioms K12.IsRealization.relabel
#print axioms K12.IsRealization.toWeak
#print axioms K12.WeakRealization.isOpen
#print axioms K12.dense_generalPosition
#print axioms K12.WeakRealization.exists_generalPosition
#print axioms K12.exists_gauged
#print axioms K12.necessity
#print axioms K12.ord_iff_xor
#print axioms K12.onB_iff
#print axioms K12.turn_negBit
#print axioms K12.satisfiesGP_iff_cutOrder
#print axioms K12.contraction_satisfiesGP
#print axioms Polygon.exists_reflex_iff_turn
#print axioms Polygon.odd_card_crossed_iff
#print axioms K12.Cubes.CubeTree.refutes_label
#print axioms K12.Cubes.Closed.refutes
#print axioms K12.NeighbourlyMap.relabel
#print axioms K12.eq_vertexPt_of_mem_plane
#print axioms K12.tetrahedronMap_orientable
#print axioms K12.bracket4_zero_succ
#print axioms K12.bracket4_succ_eq
#print axioms K12.plucker_three_term
#print axioms K12.NeighbourlyMap.linkPerm_unique
#print axioms K12.NeighbourlyMap.linkPerm_start_lt
#print axioms Polygon.hasNoStraightAngles_iff
#print axioms K12.tetrahedron_surface
#print axioms K12.maps59_n
#print axioms K12.GeneralPosition.bracket4_ne_zero
-- the encoder
#print axioms K12.Encode.formula_satisfiable_of_spec
#print axioms K12.Encode.maps59_satisfiable_of_spec
#print axioms K12.Encode.maps59_wellFormed
#print axioms K12.Encode.gaugeTargets_12_1
#print axioms K12.Encode.maps59_linkOk
#print axioms K12.Encode.Spec.X_of_alternating
#print axioms K12.Encode.Spec.ord_eq_o
#print axioms K12.Encode.Spec.orientRhs_eq_parity
-- necessity
#print axioms K12.Necessity.spec_of_weakRealization
#print axioms K12.Necessity.Glue.linkSucc_eq
#print axioms K12.Necessity.orientation
#print axioms K12.Necessity.layerB
#print axioms K12.Necessity.vertexClauses
#print axioms K12.Encode.maps59_linkDirB
#print axioms K12.OfData.tripleOk_of_wellFormedB
#print axioms K12.glue_mapOf
#print axioms K12.Necessity.layerH
#print axioms K12.Necessity.layerA
#print axioms K12.Necessity.gauge_bits
-- the article's statement
#print axioms K12.PolyhedralSurface.toSurfaceN
#print axioms K12.PolyhedralSurface.exists_other_face
#print axioms K12.PolyhedralSurface.notMem_third
#print axioms K12.PolygonalDisk.exists_halfDisk
#print axioms K12.boundary_subset_closure_regionIn_sdiff
#print axioms K12.PolyhedralSurface.not_isVertex_of_straight
#print axioms K12.PolyhedralSurface.MinPres.exists_edgeSet_eq_inter
#print axioms Polygon.exists_minimal
#print axioms K12.SurfaceN.toPolyhedralSurface
#print axioms K12.isSurface_of_homeomorph_sphere
#print axioms K12.tetrahedron_polyhedralSurface
