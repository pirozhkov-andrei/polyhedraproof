module

public import K12.Defs.Realization
public import K12.Orient.Edge

/-!
# The map of a realization is orientable

Replaces the Alexander-duality step of prop:euler by ray-crossing parity (proofs in
`K12/Orient/`). Write `Σ = ⋃ F^f` for the surface, `K` for the union of the face polygons and
`n_g` for the normal of face `g`. Fix a direction `e₀` with `n_g · e₀ ≠ 0` for every `g`; the
*chamber* is the open cone of the directions `e` with the same signs `n_g · e` as `e₀`. A
direction is *line-good* for `y` if the line `y + ℝe` misses `K`. For `y ∉ Σ`, `count(y,e)` is
the number of faces met by the open ray from `y` in direction `e`. The outline, whose lemma
numbers the files in `K12/Orient/` cite:

1. (`Combinatorics.lean`) If one bit `ε f` per face makes the heads of every edge agree,
   `σ_f a = σ_a f`, exactly when `ε f ≠ ε a`, then the map is orientable: reverse the link
   traversal of the faces with `ε f = true`.
2. (`Generic.lean`) An open nonempty set of directions has a point outside finitely many proper
   subspaces; so line-good directions exist in the chamber, and line-goodness is open in `y`.
3. (`Count.lean`) For `y ∉ Σ` and line-good, independent `e, e'` with `n_g · e` and `n_g · e'`
   of opposite signs for every `g` (and no polygon vertex in the plane they span through `y`),
   `count(y,e) + count(y,e')` is even: per face, ray parity in the face's plane; summed over the
   faces, each edge `E(g,b) = E(b,g)` is counted twice.
4. (`Count.lean`) Any two line-good directions of the chamber give counts of the same parity
   (Lemma 3 twice, through a third generic direction, negated).
5. (`Chi.lean`) The *inside parity* `χ(y)`, the parity of `count(y,e)` for a line-good `e` of the
   chamber, is well defined and locally constant on the complement of `Σ`.
6. (`Chi.lean`) Across a relative-interior point of a face, `χ` takes different values on the
   two sides.
7. (`Chi.lean`) Hence one bit per face gives the value of `χ` on the positive side of the face.
8. (`Edge.lean`) The heads of `E(f,a)` agree iff the face bits of Lemma 7, corrected by the side
   bits of the two face polygons, differ; with Lemma 1 this orients the map.
-/

@[expose] public section

noncomputable section

namespace K12

open Filter Topology Matrix

variable {n : ℕ} {T : NeighbourlyMap n} {q : Fin n → Covec}

/-- The map of a realization is orientable (paper: prop:euler, "a compact closed surface embedded
in `ℝ³` is orientable", and lem:oriented). -/
theorem IsRealization.orientable (h : IsRealization T q) : T.Orientable := by
  classical
  have hr := h.toR1R2
  -- a direction off every face plane's direction
  obtain ⟨e₀, -, he₀⟩ := Orient.exists_avoid isOpen_univ Set.univ_nonempty
    (Finset.univ.image fun g => Orient.kerN (normal (q g))) (by
      intro V hV
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hV
      exact Orient.kerN_ne_top (hr.normal_ne_zero g))
  have he₀' : ∀ g, normal (q g) ⬝ᵥ WithLp.ofLp e₀ ≠ 0 := fun g =>
    he₀ _ (Finset.mem_image_of_mem _ (Finset.mem_univ g))
  -- one bit per face (Lemma 7)
  obtain ⟨I, hI⟩ := Orient.exists_faceBit h he₀'
  -- one side bit per face polygon
  have hside : ∀ f, ∃ ℓ : ℝ, (ℓ = 1 ∨ ℓ = -1) ∧ ∀ i : Fin (n - 1),
      ∀ x ∈ (T.facePolygon q f).edgeSet ℝ i, (∀ j, x ≠ T.facePolygon q f j) →
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), x + (ℓ * δ) • leftNormal (normal (q f))
          (T.facePolygon q f (nextIdx i) - T.facePolygon q f i) ∈ Orient.relint T q f := by
    intro f
    obtain ⟨ℓ, hℓ, hL⟩ := Polygon.exists_side (planeData_plane (hr.normal_ne_zero f))
      (hr.facePolygon_mem f) (h.simple f) (hr.facePolygon_planar' f).2.2
    exact ⟨ℓ, hℓ, fun i x hx hxv => (hL i x hx hxv).mono fun _ hδ => hδ.1⟩
  choose ℓ hℓ hL using hside
  -- the edge lemma is the hypothesis of the combinatorial Lemma 1
  exact T.orientable_of_heads (fun f => I f ^^ decide (ℓ f = -1)) fun f a hfa =>
    Orient.edge_bit h he₀' I hI ℓ hℓ hL hfa

end K12

end

end
