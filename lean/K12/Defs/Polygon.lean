module

public import K12.Defs.Space
public import TauCeti.Geometry.Polygon.Simple
public import TauCeti.Topology.FilledHull
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Order.Basic
/-!
# Polygons in a plane of `ℝ³`, their regions, and reflex corners

Polygons are Mathlib's `Polygon Pt m` (a cyclic list of `m` vertices of `ℝ³`), with Tau Ceti's
`Polygon.IsSimple` (non-degenerate edges; two distinct edges meet only when consecutive, and then
only at their common vertex). Both notions make sense in `ℝ³` directly, so no chart is needed for
them.

**The closed region bounded by a polygon in a plane** (paper: def:realization, "the closed region
bounded in `h_f` by the closed polygon"). For an affine plane `H ⊆ ℝ³` and a set `C`, `regionIn H C`
is Tau Ceti's `filledHull` computed *in the plane `H` itself* (as a subspace of `ℝ³`): the points
of `H` whose connected component in `H \ C` is bounded, i.e. `C ∩ H` together with the bounded
components of `H \ C`. For a simple closed polygon `C ⊆ H` (a Jordan curve) this is the Jordan
interior together with the polygon: the closed disk it bounds. The definition is intrinsic, so it
does not depend on any chart of `H`; `K12.regionIn_chart` (`K12/Steps/Polygons.lean`) states
that it agrees with `φ '' filledHull K` for every affine chart `φ : ℂ → H`, which is what lets the
Jordan-curve API of Tau Ceti (stated in `ℂ`) be used.

**Reflex corners** (paper: Section 2 before lem:onereflex, and the proofs of lem:onereflex and
lem:parity). The corner at `v` is reflex when its interior angle exceeds `π`. Geometrically
(paper, proof of lem:onereflex): *a plane wedge has interior angle exceeding `π` iff its interior
contains the ray opposite to each of its two bounding rays*. We define: the corner at `v`
bounded by an edge from `v` towards `w` is reflex iff a germ at `v` of the ray from `v` *away from*
`w` lies in the interior `regionIn H C \ C` of the region. (For a straight angle that germ lies on
the polygon, so a straight angle is not reflex.) The definition uses one bounding edge; that the
other bounding edge gives the same answer at a non-straight corner of a simple polygon is
`Polygon.isReflexCorner_iff_prev`.
-/

@[expose] public section

noncomputable section

namespace K12

open Filter Topology Matrix

/-- The closed region bounded in the plane `H` by `C`: `TauCeti.filledHull` of `C ∩ H` computed in
the subspace `H` (points of `H` whose component in `H \ C` is bounded), viewed in `ℝ³`. -/
def regionIn (H : AffineSubspace ℝ Pt) (C : Set Pt) : Set Pt :=
  Subtype.val '' TauCeti.filledHull (E := H) (Subtype.val ⁻¹' C)

/-- A germ at `v` of the open ray from `v` in the direction `v - w` (away from `w`) lies in `S`. -/
def GermAwayIn (S : Set Pt) (v w : Pt) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), v + t • (v - w) ∈ S

/-- The corner at `v` of the region bounded in `H` by `C`, along a bounding edge from `v` towards
`w`, is reflex: a germ of the ray opposite to that edge lies in the interior `regionIn H C \ C`. -/
def IsReflexAtIn (H : AffineSubspace ℝ Pt) (C : Set Pt) (v w : Pt) : Prop :=
  GermAwayIn (regionIn H C \ C) v w

/-- The index of the previous vertex of an `m`-gon. -/
def prevIdx {m : ℕ} (i : Fin m) : Fin m := (finRotate m).symm i
/-- The index of the next vertex of an `m`-gon. -/
def nextIdx {m : ℕ} (i : Fin m) : Fin m := finRotate m i

end K12

/-! ### Polygon-level notions (in Mathlib's `Polygon` namespace, for dot notation) -/

namespace Polygon

open K12 Matrix

variable {m : ℕ} (p : Polygon Pt m)

/-- No three consecutive vertices are collinear, i.e. the vertex list is minimal and there are
no straight angles (paper: Theorem A "simple polygon" with its corners as vertices; lem:step2).
Equivalent to Mathlib's `HasNondegenerateVertices ℝ` (`hasNoStraightAngles_iff`). -/
def HasNoStraightAngles : Prop :=
  ∀ i : Fin m, ¬ Collinear ℝ ({p (prevIdx i), p i, p (nextIdx i)} : Set Pt)

/-- The closed region bounded by the polygon in the plane `H`. -/
def regionIn (H : AffineSubspace ℝ Pt) : Set Pt := K12.regionIn H (p.boundary ℝ)

/-- The corner of the polygon at vertex `i` is reflex (interior angle `> π`), read along the
outgoing edge `p i → p (nextIdx i)`: a germ of the ray from `p i` away from `p (nextIdx i)` lies in
the interior of the region bounded in `H`. -/
def IsReflexCorner (H : AffineSubspace ℝ Pt) (i : Fin m) : Prop :=
  IsReflexAtIn H (p.boundary ℝ) (p i) (p (nextIdx i))

/-- The turn at vertex `i` with respect to the normal `N`:
`((p i - p (prevIdx i)) × (p (nextIdx i) - p i)) · N` (paper: `w(f;a,b)` before lem:turn). -/
noncomputable def turnAt (N : Fin 3 → ℝ) (i : Fin m) : ℝ :=
  (WithLp.ofLp (p i - p (prevIdx i)) ⨯₃ WithLp.ofLp (p (nextIdx i) - p i)) ⬝ᵥ N

/-- `HasNoStraightAngles` is Mathlib's `HasNondegenerateVertices ℝ` (indices shifted by one). -/
theorem hasNoStraightAngles_iff [NeZero m] :
    p.HasNoStraightAngles ↔ p.HasNondegenerateVertices ℝ := by
  have key : ∀ i : Fin m, (¬ Collinear ℝ ({p (prevIdx i), p i, p (nextIdx i)} : Set Pt) ↔
      AffineIndependent ℝ ![p (i - 1), p (i - 1 + 1), p (i - 1 + 2)]) := by
    intro i
    rw [affineIndependent_iff_not_collinear_set]
    have h1 : i - 1 + 1 = i := sub_add_cancel i 1
    have two : (2 : Fin m) = 1 + 1 := by
      apply Fin.ext
      simp [Fin.val_add]
    have h2 : i - 1 + 2 = i + 1 := by rw [two, ← add_assoc, h1]
    simp only [prevIdx, nextIdx, finRotate_symm_apply, finRotate_apply, h1, h2]
  constructor
  · intro h j
    have := (key (j + 1)).mp (h (j + 1))
    simpa [add_sub_cancel_right, add_assoc, one_add_one_eq_two] using this
  · intro h i
    exact (key i).mpr (h (i - 1))

end Polygon

end

end
