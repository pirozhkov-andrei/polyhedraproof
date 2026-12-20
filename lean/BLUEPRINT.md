# Blueprint: article statements → Lean

Article: `paper/faces12-en.tex` (version of 20 December 2026). Article statements are cited by
their `\label` in the source; [`docs/THEORY_MAP.md`](../docs/THEORY_MAP.md) gives the number of each
(for example `thm:necessity` is Theorem 9.2). Status: **proved**: a Lean theorem checked by the
kernel, with no `sorry` (the final theorems depend only on `propext`, `Classical.choice` and
`Quot.sound`: `AXIOMS.txt`); **def**: a definition (no proof obligation). Paths are relative to
`lean/`. How to build and check: `README.md`.

## From the article's statement to `Surface12` (formal)

Theorem A is stated in Lean in the article's terms, with fewer hypotheses:

```lean
theorem K12.theoremA_article (hB : K12.PropB) : ¬ Nonempty K12.PolyhedralSurface12
```

(`K12/TheoremAArticle.lean`). It is proved as `fun ⟨S⟩ => theoremA hB ⟨S.toSurfaceN⟩`, where
`PolyhedralSurface.toSurfaceN : PolyhedralSurface n → SurfaceN n` is the construction below, done
for every `n`. The hypotheses (`K12/Defs/Polyhedron.lean`) transcribe Theorem A and
def:polyhedron:

- `PolygonalDisk`: a simple closed polygon (Tau Ceti `IsSimple`) in a plane, with an
  **arbitrary** vertex list (straight angles allowed); `carrier := regionIn plane boundary`
  (the closed disk), `rim := boundary` (its relative frontier, `Polygon.frontier_regionIn`).
- `IsSurface X`: every point of `X` has an open neighbourhood `U` in `ℝ³` with
  `U ∩ X ≃ₜ ℝ²` ("closed embedded surface"; compactness is a lemma,
  `PolyhedralSurface.isCompact_carrier`, not a hypothesis).
- `IsVertex`: a point in three pairwise distinct faces. `IsEdgeOf face f a b`: `a ≠ b` are
  vertices, `[a,b] ⊆ rim f`, and no vertex lies in the open segment `(a,b)` ("straight segments
  of the face boundaries between successive vertices"). Both are kept for documentation; neither
  occurs in the hypotheses of `PolyhedralSurface`.
- `PolyhedralSurface n`: `n` such disks with pairwise distinct planes (H3), whose union is a
  surface, and with (H1) for a neighbourly surface ("the intersection of any two of them is a
  single common edge of both") in its weakest form:

  ```lean
  inter : ∀ f g, f ≠ g → ∃ a b, a ≠ b ∧ segment ℝ a b ⊆ (face f).rim ∧
    segment ℝ a b ⊆ (face g).rim ∧ (face f).carrier ∩ (face g).carrier = segment ℝ a b
  ```

  that is, `F^f ∩ F^g` is a non-degenerate segment lying on both rims. Nothing is assumed about
  vertices: neither that `a, b` are vertices nor that no vertex lies in `(a,b)`. Both readings of
  "a single common edge of both" imply it: the article's proof of Theorem A reads it as "a side
  of both", and the reading through def:polyhedron's edges implies it by
  `PolyhedralSurface.inter_of_isEdgeOf` (`K12/Polyhedron/Basic.lean`). As in the article, that no
  third face passes through `(a,b)` is derived from the surface property (step 3′ below).
  `PolyhedralSurface12 := PolyhedralSurface 12`.

Not assumed: maximality of faces, the regular cell
decomposition of def:polyhedron, orientability, connectedness, compactness.

The construction of `toSurfaceN` (files `K12/Polyhedron/*.lean`):

1. **Face = filled hull of its boundary** holds by definition of `PolygonalDisk.carrier`.
2. **Minimal vertex lists** (`Minimal.lean`, `Polygon.exists_minimal`): deleting a vertex with
   a straight angle keeps simplicity and the point set; strong induction on the number of
   vertices gives a simple polygon with `HasNoStraightAngles`, the same boundary and vertices in
   the same plane. `toSurfaceN` uses one such minimal presentation, chosen by `Classical.choice`
   (`minPoly`).
3. **Every rim point lies in a second face** (`Manifold.lean`,
   `PolyhedralSurface.exists_other_face`; first use of `IsSurface`). If `x ∈ rim f` lay in no
   other face, a neighbourhood of `x` in the surface would lie in `F^f ⊆ H_f`. The orthogonal
   projection to `H_f` composed with the inverse chart is an injective continuous map from an
   open set of `ℝ²` into `H_f ≅ ℝ²`; by invariance of domain (Tau Ceti) its image is open in
   `H_f`, so `x` would be an interior point of `F^f` in `H_f`, contradicting
   `x ∈ rim f = frontier`.

   3′. **No third face through an open common segment** (`Third.lean`,
   `PolyhedralSurface.notMem_third`; second use of `IsSurface`; paper: proof of Theorem A,
   "three polygons through a common segment do not form a surface"). Let
   `F^f ∩ F^g = [a,b]` and `y ∈ (a,b)`.
   - Each of `F^f`, `F^g` contains a closed half-disc at `y` bounded by the line `ab`: the germ
     `y + s(b-a) + t u_f`, `|s|, t` small, `t ≥ 0`, for a vector `u_f` of `H_f` transverse to
     `b - a` (`PolygonalDisk.exists_halfDisk`, from `Polygon.exists_halfDisk` applied to a
     minimal presentation of the rim, in which `y` is not a corner by
     `Polygon.IsSimple.notMem_openSegment`).
   - `b - a`, `u_f`, `u_g` are linearly independent, since `H_f ≠ H_g` (H3). So
     `σ(s,t) = y + s(b-a) + max(t,0) u_f + max(-t,0) u_g` is continuous and injective, and maps a
     neighbourhood of `0 ∈ ℝ²` into `F^f ∪ F^g`.
   - Composed with a chart of the surface at `y`, invariance of domain shows that the image of
     `σ` is open in the surface: near `y` the surface lies in `F^f ∪ F^g`.
   - If `y ∈ F^h` with `h ≠ f, g`, then near `y` the face `F^h` lies in
     `(F^h ∩ F^f) ∪ (F^h ∩ F^g)`, two segments on its rim (by `inter`). But every rim point is a
     limit of interior points of the face (`boundary_subset_closure_regionIn_sdiff`, from the
     Jordan curve theorem in Tau Ceti). Contradiction.

   Hence no point of `(a,b)` is a vertex (`not_isVertex_of_mem_openSegment`, `exists_inter`).
4. **No vertex where the rim is straight (three germs on a line)** (`Edges.lean`,
   `not_isVertex_of_straight`, with segment lemmas in `Straight.lean`). Suppose that near
   `w ∈ rim f` the rim lies on a line `L`, and that `w` is a vertex: `w ∈ F^g ∩ F^h` with
   `f, g, h` distinct.
   - The common segments `E_fg = F^f ∩ F^g` and `E_fh` contain `w` and lie on the rim of `f`, so
     near `w` they lie on `L`; being segments, they lie on `L` entirely
     (`Seg.segment_subset_of_nhds`).
   - Hence `L ⊆ H_g` and `L ⊆ H_h`, and all three segments `E_fg`, `E_fh`, `E_gh` lie in
     `H_g ∩ H_h`, so they are collinear (H3, `collinear_of_subset_two_planes`).
   - Three non-degenerate segments on a line through a common point `w`: the open parts of two
     of them meet (`Seg.exists_two_openSegment`). A point there lies in `F^f`, `F^g` and `F^h`,
     so it is a vertex inside the open part of `E_fg` or `E_fh`, which contradicts 3′.
5. **Sides of the minimal polygon are the pairwise intersections** (`Edges.lean`, `MinPres`):
   - every side lies in one other face `F^g` (`exists_side_subset`): by 4 its open part contains
     no vertex; by 3 each of its points lies in a second face; and the open side is connected;
   - such a side equals `F^f ∩ F^g = [a,b]` (`edgeSet_eq_inter`): it lies in `[a,b]`, and a
     corner of a minimal polygon is never inside a segment of its rim
     (`Polygon.IsSimple.notMem_openSegment`), so the two ends of the side are `a` and `b`;
   - so for every `g ≠ f`, `F^f ∩ F^g` is a side of the minimal polygon of `f`
     (`exists_edgeSet_eq_inter`): the midpoint of `(a,b)` lies on some side, which lies in some
     `F^{g'}` and equals `F^f ∩ F^{g'}`; `g' = g` by 3′.
6. **`inter` and `closed`** of `SurfaceN` follow from 5 applied to `f` and to `g`
   (`K12/TheoremAArticle.lean`).

The construction uses orientability, connectedness and maximality of faces nowhere.

**Non-vacuity** (`K12/Polyhedron/Tetrahedron.lean`, `K12.tetrahedron_polyhedralSurface :
Nonempty (PolyhedralSurface 4)`): `SurfaceN.toPolyhedralSurface` turns a `SurfaceN` whose union
is a surface into a `PolyhedralSurface` (`F^f ∩ F^g` is a side of both polygons),
and the boundary of the tetrahedron `conv(0, e₁, e₂, e₃)` is a surface: it is the frontier of a convex
body, which Mathlib's `gaugeRescaleHomeomorph` maps onto the unit sphere, and the sphere minus a
point is homeomorphic to `ℝ²` (`stereographic'`; `isSurface_of_homeomorph_sphere`).

## Definitions the final statement depends on

`theorem K12.theoremA_article (hB : K12.PropB) : ¬ Nonempty K12.PolyhedralSurface12` (and the
intermediate `theorem K12.theoremA (hB : K12.PropB) : ¬ Nonempty K12.Surface12`). A reader who
checks the meaning of the result reads exactly these definitions (and what they unfold to in
Mathlib and Tau Ceti):

- **the article's hypotheses of Theorem A** (for `theoremA_article`): `K12.PolygonalDisk`
  (`.carrier`, `.rim`), `K12.IsSurface`, `K12.PolyhedralSurface`, `K12.PolyhedralSurface12`,
  `K12.Pt`, `K12.regionIn`; from Mathlib `Polygon`, `Polygon.boundary`, `AffineSubspace`,
  `Module.finrank`, `segment`, `Homeomorph`, `EuclideanSpace`; from Tau Ceti `Polygon.IsSimple`,
  `TauCeti.filledHull`;
- **the hypotheses of `theoremA`** (`SurfaceN`, an intermediate form): `K12.SurfaceN`,
  `K12.Surface12`, `K12.Pt`, `K12.regionIn`,
  `Polygon.HasNoStraightAngles` (with `K12.prevIdx`, `K12.nextIdx`); from Mathlib `Polygon`,
  `Polygon.boundary`, `Polygon.edgeSet`, `AffineSubspace`, `Module.finrank`; from Tau Ceti
  `Polygon.IsSimple`, `TauCeti.filledHull`;
- **Proposition B**: `K12.PropB`, `K12.Encode.maps59` (with `K12.Encode.MapData` and the data
  in `K12/Encode/Data59.lean`), `K12.Encode.formula` (the emitter), `K12.Encode.Cnf`,
  `K12.Encode.Cnf.Eval` (with `K12.Encode.litValue`), `K12.Encode.Cnf.Satisfiable`;
- **the hash link** (that `K12.Encode.formula (K12.Encode.maps59 k) 1` is the formula whose
  cube-tree certificate was checked by the campaign): `K12.Encode.Cnf.toDimacs`, whose output
  `scripts/check_hashes.sh` checks for canonical DIMACS, the numbers of variables and clauses and the
  SHA-256 hash recorded in `data/fixtures/formula_hashes.json` (the same file as the packaged
  `formula_hashes_n12.json`); for map 1 it also compares the bytes with the Python encoder's output.


| Article | Lean | File | Status |
|---|---|---|---|
| Theorem A, intermediate form of the hypotheses | `K12.SurfaceN`, `K12.Surface12 := SurfaceN 12` | `K12/Defs/Surface.lean` | def |
| Theorem A (the article's hypotheses), def:polyhedron (2-manifold) | `K12.PolygonalDisk`, `K12.IsSurface`, `K12.PolyhedralSurface`, `K12.PolyhedralSurface12` | `K12/Defs/Polyhedron.lean` | def |
| Proposition B | `K12.PropB` | `K12/Statement.lean` | def |
| points, covectors, normal, `h_q(x)`, plane | `K12.Pt`, `K12.Covec`, `K12.normal`, `K12.Covec.eval`, `K12.plane` | `K12/Defs/Space.lean` | def |
| plane at infinity `q0`, labels `0..n` | `K12.q0`, `K12.ext` | `K12/Defs/Space.lean` | def |
| bracket `[S]` (set / ordered tuple) | `K12.bracketSet`, `K12.bracket4` | `K12/Defs/Space.lean` | def |
| `X_S` | `K12.negBit`, `K12.X` | `K12/Defs/Space.lean`, `K12/Steps/Dictionary.lean` | def |
| hyp:G | `K12.GeneralPosition` | `K12/Defs/Space.lean` | def |
| `P_{ijk}`, `d_{ij}`, `det(n_i,n_j,n_k)` | `K12.vertexPt`, `K12.lineDir`, `K12.normalDet` | `K12/Defs/Space.lean` | def (+ `vertexPt_mem_plane`, `eq_vertexPt_of_mem_plane`, symmetries: proved) |
| def:map (M1), (M2), `Ends`, link | `K12.NeighbourlyMap`, `.ends`, `.linkPerm`, `.linkSeq` | `K12/Defs/Map.lean` | def |
| def:map orientable | `K12.NeighbourlyMap.IsOrientation`, `.Orientable` | `K12/Defs/Map.lean` | def |
| relabelling, isomorphism | `K12.NeighbourlyMap.relabel`, `.Iso` | `K12/Defs/Map.lean` | def |
| closed region bounded by a polygon in a plane | `K12.regionIn`, `Polygon.regionIn` | `K12/Defs/Polygon.lean` | def |
| reflex corner (interior angle `> π`) | `K12.IsReflexAtIn`, `Polygon.IsReflexCorner`, `K12.NeighbourlyMap.IsReflexAt` | `K12/Defs/Polygon.lean`, `K12/Defs/Realization.lean` | def |
| no straight angles / minimal vertex list | `Polygon.HasNoStraightAngles` (`K12.prevIdx`, `K12.nextIdx`); `= HasNondegenerateVertices ℝ`: `Polygon.hasNoStraightAngles_iff` | `K12/Defs/Polygon.lean` | def (iff: proved) |
| turn `w` at a corner | `Polygon.turnAt`, `K12.turnW` | `K12/Defs/Polygon.lean`, `K12/Steps/Dictionary.lean` | def |
| def:realization `E(i,j)`, face polygon, `F^f` | `K12.NeighbourlyMap.edge`, `.facePolygon`, `.faceBoundary`, `.face` | `K12/Defs/Realization.lean` | def |
| def:realization (R1)–(R4) | `K12.IsRealization` | `K12/Defs/Realization.lean` | def |
| weak realization | `K12.WeakRealization` | `K12/Defs/Realization.lean` | def |
| cor:gauge pinned brackets | `K12.gaugeBrackets`, `K12.Gauged` | `K12/Defs/Realization.lean` | def |
| `Ord(i,j;k,l)` | `K12.Ord`, `K12.ordBit` | `K12/Steps/Dictionary.lean` | def |
| (GP), tournament, cut order | `K12.GPAt`, `K12.IsTournamentOn`, `K12.SatisfiesGP`, `K12.cutOrder`, `K12.IsStrictTotalOrderOn` | `K12/Steps/Dictionary.lean` | def |
| def:cube, split, def:cubetree, closed cubes | `K12.Cubes.IsCube`, `.IsSplit`, `.child`, `.CubeTree`, `.Closed` | `K12/Steps/Cubes.lean` | def |
| the 59 maps from the encoder data (labels shifted by one) | `K12.mapOf`, `K12.encTriple`, `K12.mem_mapOf_triples`; generic `K12.OfData.*` | `K12/Interface.lean`, `K12/Maps/OfData.lean` | def (fields proved) |
| the 59 maps (data), def:map in the encoder's form | `K12.Encode.MapData`, `K12.Encode.maps59` | `K12/Encode/{Map,Data59}.lean` | def (data generated from `data/matrices`, checked by `check_hashes.sh`) |
| CNF, evaluation, satisfiability, canonical DIMACS | `K12.Encode.Cnf`, `.Cnf.Eval`, `.Cnf.Satisfiable`, `.Cnf.toDimacs` | `K12/Encode/Cnf.lean` | def |
| def:formula (the emitter) | `K12.Encode.formula` | `K12/Encode/Formula.lean` | def |
| specification of a satisfying base valuation | `K12.Encode.Spec`, `K12.Encode.BracketBits`, `K12.Encode.MapData.WellFormed`, `K12.Encode.MapData.LinkOk` | `K12/Encode/{Spec,Link}.lean` | def |

## Statements

| Article | Lean | File | Status |
|---|---|---|---|
| Theorem A from Prop. B, in the article's terms | `K12.theoremA_article` | `K12/TheoremAArticle.lean` | **proved** |
| def:polyhedron vertex and edge (documentation; the edge reading implies `inter`) | `K12.IsVertex`, `K12.IsEdgeOf`; `K12.PolyhedralSurface.inter_of_isEdgeOf` | `K12/Defs/Polyhedron.lean`, `K12/Polyhedron/Basic.lean` | def (lemma proved) |
| from a surface as in Theorem A to `SurfaceN` | `K12.PolyhedralSurface.toSurfaceN`; steps `exists_other_face`, `notMem_third`, `not_isVertex_of_straight`, `MinPres.exists_edgeSet_eq_inter`, `Polygon.exists_minimal` | `K12/TheoremAArticle.lean`, `K12/Polyhedron/*.lean` | **proved** |
| non-vacuity: the tetrahedron is a surface as in Theorem A (with 4 faces) | `K12.tetrahedron_polyhedralSurface` (via `K12.SurfaceN.toPolyhedralSurface`, `K12.isSurface_of_homeomorph_sphere`) | `K12/Polyhedron/Tetrahedron.lean` | **proved** |
| cor:conditional / Theorem A from Prop. B | `K12.theoremA` | `K12/TheoremA.lean` | **proved** |
| lem:trivalent, lem:inducedmap, lem:bridge (converse) | `K12.SurfaceN.exists_realization` | `K12/Steps/Bridge.lean`, `K12/Bridge/*` | **proved** (deviation: (R1) independence at a corner uses minimality of the vertex lists, where the article argues from the regular cell structure (two edge germs would overlap)) |
| (M1) `card (Ends(i,j)) = 2` | `K12.NeighbourlyMap.card_ends` | `K12/Steps/Bridge.lean` | **proved** |
| link traversal closes up | `K12.NeighbourlyMap.linkSeq_bijOn` | `K12/Steps/Bridge.lean` | **proved** |
| lem:adjacency (the order of the edges of the face polygon) | `K12.NeighbourlyMap.facePolygon_edgeSet`, `K12.NeighbourlyMap.mem_triples_iff_linkPerm` | `K12/Steps/Bridge.lean`, `K12/Bridge/Adjacency.lean`, `K12/Defs/Map.lean` | **proved** (the first identifies edge `m` with `E(f,u)`, the second says which faces are consecutive in the link; that consecutive edges meet only at their vertex is simplicity, part of (R2)) |
| prop:euler (orientability), lem:oriented | `K12.IsRealization.orientable` | `K12/Steps/Orientability.lean` | **proved** (route: ray-crossing parity, `K12/Orient/*`) |
| lem:oriented (oriented links are `(n-1)`-cycles) | `K12.NeighbourlyMap.olink_spec`, `.olink_isCycleOn` | `K12/Cases/Oriented.lean` | **proved** |
| lem:framing (with a minimal key) | `K12.NeighbourlyMap.exists_minimal` | `K12/Cases/Oriented.lean` | **proved** |
| soundness of the case-list certificate checker | `K12.Cases.check_sound` | `K12/Cases/Sound.lean` | **proved** |
| the case-list certificate (346,589 nodes) | `K12.Cases.Shards.topOk`, `.shardOk`, `okNNN` | `K12/Compute/Cases/*.lean` (generated by `scripts/gen_cases.py`) | **proved** (`decide +kernel`) |
| thm:59 (case list), completeness | `K12.caseList` (via `K12.Cases.caseGoal_of_orientable`) | `K12/Interface.lean`, `K12/Cases/Final.lean` | **proved in the form Theorem A needs**: every orientable `NeighbourlyMap 12` is a relabelling of one of the 59 maps; that the 59 are pairwise non-isomorphic ("exactly 59") is not formalized (deviation: the case list is recomputed by a minimal-key search, `NeighbourlyMap.exists_minimal` + the kernel-checked certificate, not by the article's framed enumeration; leaves are matched to `Encode.maps59` by explicit relabellings) |
| the 59 maps as `NeighbourlyMap 12` | `K12.mem_mapOf_triples`; fields of `K12.mapOf` | `K12/Interface.lean` | **proved** |
| the 59 maps have 12 faces | `K12.maps59_n` | `K12/Maps/OfData.lean` | **proved** (`decide +kernel`) |
| relabelling realizations | `K12.IsRealization.relabel` | `K12/Steps/Relabel.lean` | **proved** |
| lem:onereflex | `K12.IsRealization.toWeak` | `K12/Steps/GeneralPosition.lean` | **proved** |
| thm:genpos (openness) | `K12.WeakRealization.isOpen` | `K12/Steps/GeneralPosition.lean` | **proved** |
| thm:genpos (density of (G)) | `K12.dense_generalPosition` | `K12/Steps/GeneralPosition.lean` | **proved** (each bracket a non-zero `MvPolynomial`; Tau Ceti `MvPolynomial.dense_setOf_eval_ne_zero`) |
| thm:genpos, for weak realizations | `K12.WeakRealization.exists_generalPosition` | `K12/Steps/GeneralPosition.lean` | **proved for weak realizations**: a weak realization gives a weak realization satisfying (G); with `IsRealization.toWeak` this is what the rest needs. The article's conclusion, a realization satisfying (R1)–(R4) and (G), is not formalized |
| lem:gaugegroup | `K12.bracketSet_ext_neg`, `K12.bracketSet_ext_reflect`, `K12.WeakRealization.neg`, `K12.WeakRealization.reflect` (also `K12.WeakRealization.smul`, `K12.bracketSet_ext_smul`) | `K12/Steps/Gauge.lean` | **proved** for the two operations and their action on the brackets; that the functionals φ_S span the dual of G is not formalized (`exists_gauged` writes the gauge element down explicitly) |
| cor:gauge, existence | `K12.exists_gauged` (explicit gauge element `K12.gaugeGamma`, `K12.gaugeEps`) | `K12/Steps/Gauge.lean` | **proved** (existence, for a weak realization in general position; that the 13 pinned functionals form a basis, and the uniqueness of the group element, are not formalized) |
| cor:gauge: the pinned brackets are the encoder's | `K12.gaugeBrackets_eq_gaugeTargets`, `K12.gaugeTargets_sorted`, `K12.encQuad` | `K12/Interface.lean` | **proved** (`decide`) |
| thm:necessity (core), for the 59 maps | `K12.necessity` (from `K12.Necessity.spec_of_weakRealization` and `K12.glue_mapOf`) | `K12/Interface.lean`, `K12/Necessity/Main.lean` | **proved** for `mapOf k`, gauge face 1; `spec_of_weakRealization` itself holds for any map with a `Necessity.Glue` to encoder data |
| glue map ↔ encoder data; link convention (encoder link order = `linkPerm`) | `K12.Necessity.Glue`, `.Glue.isReal_iff`, `.Glue.endPair_eq`, `.Glue.linkSucc_eq`, `.Glue.linkStart_eq`; `K12.Encode.MapData.linkDirB`, `K12.Encode.maps59_linkDirB` | `K12/Necessity/{Glue,LinkDir}.lean` | **proved** (`decide +kernel` for `linkDirB`) |
| thm:order in the encoder's form; layers H, A (thm:chirotope necessary direction; deviation: layer H directly from `Ord.trans`, not through (GP)); gauge | `K12.Necessity.bits`, `.X_bits`, `.o_bits`, `.ord_bits`, `.layerH`, `.layerA`, `.gauge_bits` | `K12/Necessity/Bits.lean` | **proved** |
| lem:onb (encoder form), lem:B | `K12.Necessity.onb_iff`, `K12.Necessity.layerB` | `K12/Necessity/LayerB.lean` | **proved** |
| lem:sf bit, corner bits, lem:I vertex clauses | `K12.Necessity.sbit`, `.sv`, `.refl_index`, `.refl_iff`, `.vertexClauses` | `K12/Necessity/Corners.lean` | **proved** |
| lem:parity in the encoder's form (orientation equation) | `K12.Necessity.ordBit_xor_iff_ray`, `.corner_germ`, `.crossed_iff`, `.orientation` | `K12/Necessity/Orientation.lean` | **proved** |
| thm:necessity, for the 59 maps | `K12.satisfiable_of_weakRealization` (from `necessity` and `Encode.maps59_satisfiable_of_spec`) | `K12/Interface.lean` | **proved for the 59 maps of the case list, gauge face 1, from a weak realization satisfying (G) and the gauge** (`theoremA` supplies general position and the gauge); the article states it for every neighbourly map on twelve faces |
| soundness of the emitter (`Spec` ⇒ satisfiable) | `K12.Encode.formula_satisfiable_of_spec`, `K12.Encode.maps59_satisfiable_of_spec` | `K12/Encode/{Sound,WellFormed}.lean` | **proved** |
| the 59 maps are well formed; link-cycle conventions | `K12.Encode.maps59_wellFormed`, `K12.Encode.maps59_linkOk` | `K12/Encode/{WellFormed,LinkMaps}.lean` | **proved** (`decide +kernel`) |
| gauge targets for gauge face 1 | `K12.Encode.gaugeTargets_12_1` | `K12/Encode/Gauge.lean` | **proved** |
| `Spec` in geometric terms (used for necessity) | `K12.Encode.Spec.X_of_alternating`, `K12.Encode.Spec.ord_eq_o`, `K12.Encode.Spec.orientRhs_eq_parity` | `K12/Encode/SpecInterface.lean` | **proved** |
| hash link: emitted DIMACS = release formulas | `K12.Encode.Cnf.toDimacs`, `k12-emit` | `scripts/check_hashes.sh` | checked by script (59/59 SHA-256) |
| lem:cofactor | `K12.bracket4_zero_succ`, `K12.bracket4_succ_eq` | `K12/Steps/Dictionary.lean` | **proved** |
| (G) for ordered tuples | `K12.GeneralPosition.bracket4_ne_zero` | `K12/Steps/Dictionary.lean` | **proved** |
| thm:order | `K12.ord_iff_xor` | `K12/Steps/Dictionary.lean` | **proved** |
| def:onb, lem:onb | `K12.onB_iff` | `K12/Steps/Dictionary.lean` | **proved** |
| lem:turn | `K12.turn_negBit` | `K12/Steps/Dictionary.lean` | **proved** |
| ordered tuple vs sorted 4-subset (inversion parity; shape of `Spec.X`) | `K12.bracket4_eq_inv4`, `K12.GeneralPosition.X_eq_inv4`, `K12.bracketSet_of_lt`, `K12.inv4` | `K12/Steps/Dictionary.lean`, `K12/Dictionary/Basic.lean` | **proved** |
| `Ord` symmetries and transitivity | `K12.GeneralPosition.ordBit_swap12`, `K12.GeneralPosition.ordBit_swap34`, `K12.Ord.trans` | `K12/Steps/Dictionary.lean` | **proved** |
| contraction at `{0,b}` (documentation only) | `K12.X_zero_succ` | `K12/Steps/Dictionary.lean` | **proved** |
| three-term Plücker relation | `K12.plucker_three_term` | `K12/Steps/Dictionary.lean` | **proved** |
| lem:cutorder | `K12.satisfiesGP_iff_cutOrder` | `K12/Steps/Dictionary.lean` | **proved** |
| thm:chirotope (necessary direction, per contraction) | `K12.contraction_satisfiesGP` | `K12/Steps/Dictionary.lean` | **proved** |
| region via Tau Ceti charts | `K12.regionIn_chart`, `K12.regionIn_map`, `Polygon.regionIn_eq_affineSpan` | `K12/Steps/Polygons.lean` | **proved** |
| reflexness along either edge | `Polygon.isReflexCorner_iff_prev`, `K12.WeakRealization.isReflexAt_comm`, `K12.WeakRealization.isReflexAt_iff_isReflexCorner` | `K12/Steps/Polygons.lean` | **proved** |
| No straight angles at a weak realization (first assertion of lem:step2) | `K12.WeakRealization.facePolygon_planar` | `K12/Steps/Polygons.lean` | **proved** |
| lem:sf | `Polygon.exists_reflex_iff_turn` | `K12/Steps/Polygons.lean` | **proved** |
| lem:parity | `Polygon.odd_card_crossed_iff` | `K12/Steps/Polygons.lean` | **proved** |
| Local stability of simplicity, absence of straight angles and reflexness (for thm:genpos) | `Polygon.eventually_stable` | `K12/Steps/Polygons.lean` | **proved** |
| lem:split | `K12.Cubes.existsUnique_child` | `K12/Steps/Cubes.lean` | **proved** |
| thm:coverage (a), (b) | `K12.Cubes.CubeTree.existsUnique_leaf`, `K12.Cubes.CubeTree.refutes_label` | `K12/Steps/Cubes.lean` | **proved** |
| lem:closure | `K12.Cubes.Closed.exists_tree`, `K12.Cubes.Closed.refutes` | `K12/Steps/Cubes.lean` | **proved**: a closed cube is the root of a well-formed tree with leaves in `R`, and it is refuted; that the splits of the tree come from `S` is not in the statement |
| thm:coverage (b) with the empty root (the step used in cor:treecover) | `K12.unsat_of_cubeTree` | `K12/Interface.lean` | **proved** |
| sanity: `K₄` is a neighbourly, orientable map | `K12.tetrahedronMap`, `K12.tetrahedronMap_orientable` | `K12/Sanity.lean` | **proved** |
| sanity: the tetrahedron satisfies the hypotheses (n = 4) | `K12.tetrahedron_surface` | `K12/Polygon/Tetrahedron.lean` | **proved** |

Not formalized because the Lean route does not need it:

- on maps: the direction of lem:oriented from oriented triples to maps, lem:framing's count of framed
  maps, the pairwise non-isomorphism of the 59 maps (thm:59);
- on geometry and signs: prop:euler's genus count, the first statement of lem:bridge (a realization
  gives a polyhedron), lem:plstability and the triangulation proof of thm:genpos (replaced by openness
  of weak realizations), lem:step1, the equivalence in thm:chirotope between S, H and A and
  the axioms of a uniform chirotope (BLSWZ), of which Lean proves only the conditions needed for signs
  that arise from covectors in general position, the span claim of lem:gaugegroup, the basis and
  uniqueness claims of cor:gauge;
- on the computation: prop:cases (for d ≥ 1 the case of a single split in thm:coverage), in
  lem:closure that the splits of the tree come from `S`, the verification protocol (sec:protocol).
