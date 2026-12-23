import Canon.Topology.PiecewiseLinear.CombinatorialManifold.OrderedOriented
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.OrderSign
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic.Sanity
import Canon.Lemmas.SimplicialComplex.FacetUnion
import Canon.Lemmas.SimplicialComplex.SimplexBoundaryOrientation

/-!
# Tests for ordered oriented combinatorial manifolds

* The closed example is the boundary `∂Δⁿ⁺¹` of the standard simplex with its vertices ordered
  by their indices and the boundary orientation; for `n = 4` it is the ordered oriented
  combinatorial `4`-manifold `∂Δ⁵`, and the signs that compare its orientation with its order
  are computed.
* The examples with boundary are the pieces of `∂Δᵐ⁺²`: the union of the facets opposite to the
  vertices of a set `A`, with the order by indices and the orientation induced from `∂Δᵐ⁺²` or
  the opposite one. For `∂Δ⁵` these are the complexes `I` and `J` of the `(3, 3)`-, `(2, 4)`-
  and `(1, 5)`-bistellar moves, and their signs are those of the source's table; in particular
  the simplex with the vertices `1, …, 5` of `J` in the `(2, 4)`-move has the sign `-1`.
* An edge of a triangle carries a structure though it is no closed manifold. A point and a
  triod carry no structure of dimension `1`.
* On a combinatorial manifold with boundary every orientation and every total order of the
  vertices give a structure, which they determine; so reversing the orientation gives another
  one, with the same order.
-/

namespace Geometry.SimplicialComplex.OrderedOrientedSanity

universe u

open Geometry Geometry.SimplicialComplex

section Boundary

open stdSimplexBoundary

/-- The boundary `∂Δⁿ⁺¹` of the standard simplex as an ordered oriented combinatorial
`n`-manifold: the vertices are ordered by their indices, and the orientation is the boundary
orientation, induced from the simplex `⟨e₀, …, eₙ₊₁⟩`. -/
noncomputable def boundary (n : ℕ) :
    (stdSimplexBoundary (n + 1)).OrderedOrientedCombinatorialManifold n where
  isCombinatorialManifoldWithBoundary :=
    BasicSanity.isCombinatorialManifoldWithBoundary_of_isCombinatorialManifold
      (BasicSanity.isCombinatorialManifold_stdSimplexBoundary n)
  orientation := stdSimplexBoundary.orientation n
  order := stdSimplexBoundary.vertexOrder n

/-- The boundary `∂Δ⁵` of the standard `5`-simplex is an ordered oriented combinatorial
`4`-manifold. -/
theorem nonempty_boundary_five :
    Nonempty ((stdSimplexBoundary 5).OrderedOrientedCombinatorialManifold 4) :=
  ⟨boundary 4⟩

/-- In the example `∂Δⁿ⁺¹` the vertices are ordered as their indices. -/
theorem boundary_order_lt (n : ℕ) (j k : Fin (n + 2)) :
    (boundary n).order.lt (vertex j) (vertex k) ↔ j < k :=
  vertex_lt_vertex

/-- In the example `∂Δⁿ⁺¹` the orientation of the simplex opposite to the vertex `k` is
`(-1) ^ k ⟨e₀, …, eₖ₋₁, eₖ₊₁, …, eₙ₊₁⟩`. -/
theorem boundary_orientation_toFun (n : ℕ) (k : Fin (n + 2)) :
    (boundary n).orientation.toFun (fun i => Finsupp.single (k.succAbove i) (1 : ℝ)) =
      (-1) ^ (k : ℕ) :=
  orientation_toFun_succAbove k

/-- In the ordered oriented combinatorial `4`-manifold `∂Δ⁵` the `4`-simplex opposite to the
vertex `k` has the sign `ε_o = (-1) ^ k`. -/
theorem boundary_five_orderSign (k : Fin 6) :
    (@Orientation.orderSigns _ _ _ _ _ (boundary 4).order 3
      (boundary 4).orientation).1 (facet k) = (-1) ^ (k : ℕ) :=
  orientation_toFun_orderEmbOfFin_facet k

end Boundary

section Pieces

variable {m : ℕ}

/-- The piece of `∂Δᵐ⁺²` that is the union of the facets opposite to the vertices in `A`, as an
ordered oriented combinatorial `(m + 1)`-manifold: the vertices are ordered by their indices,
and the orientation is the one induced from `∂Δᵐ⁺²`. -/
noncomputable def piece (A : Finset (Fin (m + 3))) :
    (onFinsupp (𝕜 := ℝ) (omittingFaces Finset.univ A)).OrderedOrientedCombinatorialManifold
      (m + 1) where
  isCombinatorialManifoldWithBoundary :=
    isCombinatorialManifoldWithBoundary_onFinsupp_omittingFaces A
  orientation :=
    (stdSimplexBoundary.orientation (m + 1)).restrict (faces_onFinsupp_omittingFaces_subset A)
  order := onFinsuppIndexOrder _

/-- The same piece of `∂Δᵐ⁺²` with the same order and the orientation opposite to the induced
one. -/
noncomputable def pieceOpposite (A : Finset (Fin (m + 3))) :
    (onFinsupp (𝕜 := ℝ) (omittingFaces Finset.univ A)).OrderedOrientedCombinatorialManifold
      (m + 1) where
  isCombinatorialManifoldWithBoundary :=
    isCombinatorialManifoldWithBoundary_onFinsupp_omittingFaces A
  orientation := (piece A).orientation.reverse
  order := onFinsuppIndexOrder _

/-- The `(m + 1)`-simplex of a piece of `∂Δᵐ⁺²` opposite to a vertex `k` of the set `A`: its
vertices are all the vertices of the simplex but `k`. -/
noncomputable def pieceFacet {A : Finset (Fin (m + 3))} {k : Fin (m + 3)} (hk : k ∈ A) :
    (onFinsupp (𝕜 := ℝ) (omittingFaces Finset.univ A)).Simplices (m + 1) :=
  onFinsuppSimplex (omittingFaces Finset.univ A) (Finset.univ.erase k)
    ((erase_mem_faces_omittingFaces_iff A k).2 hk) (card_univ_erase k)

/-- The faces of a piece are the sets of basis vectors that miss a vertex of `A`; so the piece
is the union of the facets of `∂Δᵐ⁺²` opposite to the vertices in `A`, and the facet opposite to
`k` lies in it exactly when `k` is in `A`. -/
theorem image_single_mem_faces_piece_iff (A : Finset (Fin (m + 3))) :
    (∀ u : Finset (Fin (m + 3)), (u.image fun i => Finsupp.single i (1 : ℝ)) ∈
        (onFinsupp (𝕜 := ℝ) (omittingFaces Finset.univ A)).faces ↔
          u.Nonempty ∧ ∃ k ∈ A, u ⊆ Finset.univ.erase k) ∧
      ∀ k : Fin (m + 3), ((Finset.univ.erase k).image fun i => Finsupp.single i (1 : ℝ)) ∈
        (onFinsupp (𝕜 := ℝ) (omittingFaces Finset.univ A)).faces ↔ k ∈ A := by
  refine ⟨fun u => (image_single_mem_faces_onFinsupp _ u).trans ⟨?_, ?_⟩, fun k =>
    (image_single_mem_faces_onFinsupp _ _).trans (erase_mem_faces_omittingFaces_iff A k)⟩
  · rintro ⟨hne, -, k, hk, hku⟩
    exact ⟨hne, k, hk, fun x hx => Finset.mem_erase.2 ⟨fun h => hku (h ▸ hx), Finset.mem_univ x⟩⟩
  · rintro ⟨hne, k, hk, hku⟩
    exact ⟨hne, Finset.subset_univ u, k, hk, fun h => (Finset.mem_erase.1 (hku h)).1 rfl⟩

/-- The pieces of two complementary sets of vertices make up `∂Δᵐ⁺²`: every face of the
boundary lies in one of them. These are the complexes `I` and `J` of a bistellar move. -/
theorem faces_piece_union_compl (A : Finset (Fin (m + 3))) :
    (onFinsupp (𝕜 := ℝ) (omittingFaces Finset.univ A)).faces ∪
        (onFinsupp (𝕜 := ℝ) (omittingFaces Finset.univ Aᶜ)).faces =
      (stdSimplexBoundary (m + 2)).faces := by
  refine Set.Subset.antisymm (Set.union_subset (faces_onFinsupp_omittingFaces_subset A)
    (faces_onFinsupp_omittingFaces_subset Aᶜ)) fun t ht => ?_
  obtain ⟨u, ⟨hne, hu⟩, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht
  obtain ⟨k, hk⟩ : ∃ k, k ∉ u := by
    by_contra hcon
    exact hu (Finset.eq_univ_iff_forall.2 fun k => not_not.1 fun hk => hcon ⟨k, hk⟩)
  by_cases hkA : k ∈ A
  · exact Or.inl ((image_single_mem_faces_onFinsupp _ u).2
      ⟨hne, Finset.subset_univ u, k, hkA, hk⟩)
  · exact Or.inr ((image_single_mem_faces_onFinsupp _ u).2
      ⟨hne, Finset.subset_univ u, k, Finset.mem_compl.2 hkA, hk⟩)

/-- In a piece of `∂Δᵐ⁺²` the vertices are ordered as their indices: this is the order of
`∂Δᵐ⁺²` restricted to the piece. -/
theorem piece_order_lt (A : Finset (Fin (m + 3))) {j k : Fin (m + 3)}
    (hj : Finsupp.single j (1 : ℝ) ∈
      (onFinsupp (𝕜 := ℝ) (omittingFaces Finset.univ A)).vertices)
    (hk : Finsupp.single k (1 : ℝ) ∈
      (onFinsupp (𝕜 := ℝ) (omittingFaces Finset.univ A)).vertices) :
    ((piece A).order.lt ⟨_, hj⟩ ⟨_, hk⟩ ↔ j < k) ∧
      ((pieceOpposite A).order.lt ⟨_, hj⟩ ⟨_, hk⟩ ↔ j < k) := by
  have h : onFinsuppIndex (omittingFaces Finset.univ A) ⟨_, hj⟩ <
      onFinsuppIndex (omittingFaces Finset.univ A) ⟨_, hk⟩ ↔ j < k := by
    rw [onFinsuppIndex_mk, onFinsuppIndex_mk]
  exact ⟨h, h⟩

/-- The orientation of a piece of `∂Δᵐ⁺²` is the one induced from `∂Δᵐ⁺²`: on every ordered
simplex of the piece it is the boundary orientation; and the opposite piece has the opposite
orientation. -/
theorem piece_orientation_toFun (A : Finset (Fin (m + 3)))
    (f : Fin (m + 2) → (Fin (m + 3) →₀ ℝ)) :
    ((onFinsupp (𝕜 := ℝ) (omittingFaces Finset.univ A)).IsOrderedFace f →
        (piece A).orientation.toFun f = (boundary (m + 1)).orientation.toFun f) ∧
      (pieceOpposite A).orientation.toFun f = -(piece A).orientation.toFun f :=
  ⟨fun hf => Orientation.restrict_toFun _ (faces_onFinsupp_omittingFaces_subset A) hf, rfl⟩

/-- In a piece of `∂Δᵐ⁺²` with the induced orientation the simplex opposite to the vertex `k`
has the sign `ε_o = (-1) ^ k`, and with the opposite orientation the sign `-(-1) ^ k`. -/
theorem piece_orderSign {A : Finset (Fin (m + 3))} {k : Fin (m + 3)} (hk : k ∈ A) :
    (@Orientation.orderSigns _ _ _ _ _ (piece A).order m (piece A).orientation).1
        (pieceFacet hk) = (-1) ^ (k : ℕ) ∧
      (@Orientation.orderSigns _ _ _ _ _ (pieceOpposite A).order m
        (pieceOpposite A).orientation).1 (pieceFacet hk) = -(-1) ^ (k : ℕ) :=
  ⟨restrict_orientation_toFun_orderEmbOfFin hk,
    congrArg Neg.neg (restrict_orientation_toFun_orderEmbOfFin hk)⟩

end Pieces

section Bistellar

/-- The `(3, 3)`-bistellar move: `I` is the union of the `4`-simplices `⟨01235⟩`, `⟨01345⟩`,
`⟨12345⟩` of `∂Δ⁵`, opposite to the vertices `4`, `2`, `0`, with the induced orientation, and
`J` the union of `⟨01234⟩`, `⟨01245⟩`, `⟨02345⟩`, opposite to `5`, `3`, `1`, with the opposite
orientation. All six signs `ε_o` are `1`. -/
theorem orderSign_three_three :
    (∀ (k : Fin 6) (hk : k ∈ ({0, 2, 4} : Finset (Fin 6))),
      (@Orientation.orderSigns _ _ _ _ _ (piece ({0, 2, 4} : Finset (Fin 6))).order 3
        (piece ({0, 2, 4} : Finset (Fin 6))).orientation).1 (pieceFacet hk) = 1) ∧
    ∀ (k : Fin 6) (hk : k ∈ ({1, 3, 5} : Finset (Fin 6))),
      (@Orientation.orderSigns _ _ _ _ _ (pieceOpposite ({1, 3, 5} : Finset (Fin 6))).order 3
        (pieceOpposite ({1, 3, 5} : Finset (Fin 6))).orientation).1 (pieceFacet hk) = 1 := by
  refine ⟨fun k hk => (piece_orderSign hk).1.trans ?_, fun k hk => (piece_orderSign hk).2.trans ?_⟩
  · revert k
    decide
  · revert k
    decide

/-- The `(2, 4)`-bistellar move: `I` is the union of `⟨01235⟩` and `⟨01345⟩`, opposite to the
vertices `4` and `2`, with the induced orientation, and both signs are `1`; `J` is the union of
`⟨01234⟩`, `⟨01245⟩`, `⟨02345⟩` and `⟨12345⟩`, opposite to `5`, `3`, `1` and `0`, with the
opposite orientation, and the signs are `1`, `1`, `1` and `-1`. -/
theorem orderSign_two_four :
    (∀ (k : Fin 6) (hk : k ∈ ({2, 4} : Finset (Fin 6))),
      (@Orientation.orderSigns _ _ _ _ _ (piece ({2, 4} : Finset (Fin 6))).order 3
        (piece ({2, 4} : Finset (Fin 6))).orientation).1 (pieceFacet hk) = 1) ∧
    ∀ (k : Fin 6) (hk : k ∈ ({0, 1, 3, 5} : Finset (Fin 6))),
      (@Orientation.orderSigns _ _ _ _ _ (pieceOpposite ({0, 1, 3, 5} : Finset (Fin 6))).order 3
        (pieceOpposite ({0, 1, 3, 5} : Finset (Fin 6))).orientation).1 (pieceFacet hk) =
          if k = 0 then -1 else 1 := by
  refine ⟨fun k hk => (piece_orderSign hk).1.trans ?_, fun k hk => (piece_orderSign hk).2.trans ?_⟩
  · revert k
    decide
  · revert k
    decide

/-- The value of the source: in the complex `J` of the `(2, 4)`-bistellar move, ordered by
`0 < 1 < … < 5` and with the orientation opposite to the one induced from `∂Δ⁵`, the `4`-simplex
`μ` with the vertices `1, 2, 3, 4, 5` has `ε_o(μ) = -1`. -/
theorem orderSign_two_four_mu :
    (@Orientation.orderSigns _ _ _ _ _ (pieceOpposite ({0, 1, 3, 5} : Finset (Fin 6))).order 3
      (pieceOpposite ({0, 1, 3, 5} : Finset (Fin 6))).orientation).1
        (pieceFacet (A := {0, 1, 3, 5}) (k := 0) (by decide)) = -1 :=
  (piece_orderSign _).2.trans (by decide)

/-- The `(1, 5)`-bistellar move: `I` is the `4`-simplex `⟨01235⟩`, opposite to the vertex `4`,
with the induced orientation and the sign `1`; `J` is the union of the other five `4`-simplices
of `∂Δ⁵` with the opposite orientation, and the signs are `-1` for `⟨12345⟩` and `⟨01345⟩`,
opposite to `0` and `2`, and `1` for the other three. -/
theorem orderSign_one_five :
    (∀ (k : Fin 6) (hk : k ∈ ({4} : Finset (Fin 6))),
      (@Orientation.orderSigns _ _ _ _ _ (piece ({4} : Finset (Fin 6))).order 3
        (piece ({4} : Finset (Fin 6))).orientation).1 (pieceFacet hk) = 1) ∧
    ∀ (k : Fin 6) (hk : k ∈ ({0, 1, 2, 3, 5} : Finset (Fin 6))),
      (@Orientation.orderSigns _ _ _ _ _
        (pieceOpposite ({0, 1, 2, 3, 5} : Finset (Fin 6))).order 3
          (pieceOpposite ({0, 1, 2, 3, 5} : Finset (Fin 6))).orientation).1 (pieceFacet hk) =
            if k = 0 ∨ k = 2 then -1 else 1 := by
  refine ⟨fun k hk => (piece_orderSign hk).1.trans ?_, fun k hk => (piece_orderSign hk).2.trans ?_⟩
  · revert k
    decide
  · revert k
    decide

/-- The complexes `I` and `J` of the three bistellar moves of `∂Δ⁵` are ordered oriented
combinatorial `4`-manifolds. -/
theorem nonempty_bistellar (A : Finset (Fin 6)) :
    Nonempty ((onFinsupp (𝕜 := ℝ)
      (omittingFaces Finset.univ A)).OrderedOrientedCombinatorialManifold 4) :=
  ⟨piece A⟩

end Bistellar

section Edge

/-- The boundary is allowed. An edge of a triangle with its two ends, the facet of `∂Δ²`
opposite to the vertex `0`, carries a structure of dimension `1`, though it is no closed
combinatorial `1`-manifold: the link of an end is a single vertex. -/
theorem nonempty_edge_and_not_isCombinatorialManifold :
    Nonempty ((onFinsupp (𝕜 := ℝ) (omittingFaces Finset.univ
      ({0} : Finset (Fin 3)))).OrderedOrientedCombinatorialManifold 1) ∧
    ¬ (onFinsupp (𝕜 := ℝ) (omittingFaces Finset.univ
      ({0} : Finset (Fin 3)))).IsCombinatorialManifold 1 :=
  ⟨⟨piece {0}⟩, not_isCombinatorialManifold_onFinsupp_omittingFaces_edge⟩

end Edge

section NoStructure

/-- A point carries no structure of an ordered oriented combinatorial `1`-manifold: the link of
the point has no faces and is neither a `0`-sphere nor a `0`-ball. -/
theorem isEmpty_point_one : IsEmpty ((stdSimplex 0).OrderedOrientedCombinatorialManifold 1) := by
  refine ⟨fun X => ?_⟩
  have hv : (Finsupp.single 0 1 : Fin 1 →₀ ℝ) ∈ (stdSimplex 0).vertices :=
    (single_mem_vertices_onFinsupp _ 0).2 (Finset.singleton_nonempty 0)
  have hlink : (stdSimplex 0).link {Finsupp.single 0 1} = ⊥ := by
    refine SimplicialComplex.ext (Set.eq_empty_iff_forall_notMem.2 fun t ht => ?_)
    obtain ⟨u, -, hu⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht.2.2
    have hcard : ({Finsupp.single 0 1} ∪ t : Finset (Fin 1 →₀ ℝ)).card ≤ 1 := by
      rw [← hu]
      exact Finset.card_image_le.trans (Finset.card_le_univ u)
    rw [Finset.card_union_of_disjoint ht.2.1, Finset.card_singleton] at hcard
    have hpos := Finset.card_pos.2 ((stdSimplex 0).nonempty_of_mem_faces ht.1)
    omega
  have hball : ((stdSimplex 0).link {Finsupp.single 0 1}).IsCombinatorialSphere 0 ∨
      ((stdSimplex 0).link {Finsupp.single 0 1}).IsCombinatorialBall 0 :=
    X.isCombinatorialManifoldWithBoundary.2 _ hv
  rw [hlink] at hball
  exact hball.elim (BasicSanity.not_isCombinatorialBall_bot_and_not_isCombinatorialSphere_bot 0).2
    (BasicSanity.not_isCombinatorialBall_bot_and_not_isCombinatorialSphere_bot 0).1

/-- A triod, three edges with a common end, carries no structure of an ordered oriented
combinatorial `1`-manifold: the link of the common end consists of three vertices. -/
theorem isEmpty_triod_one :
    IsEmpty ((onFinsupp (𝕜 := ℝ) triod).OrderedOrientedCombinatorialManifold 1) :=
  ⟨fun X => BasicSanity.not_isCombinatorialManifoldWithBoundary_onFinsupp_triod
    X.isCombinatorialManifoldWithBoundary⟩

end NoStructure

section General

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {K : SimplicialComplex ℝ E}
  {n : ℕ}

/-- On a combinatorial manifold with boundary every orientation and every total order of the
vertices make up an ordered oriented combinatorial manifold: no relation between the two is
asked. -/
theorem exists_orientation_eq_and_order_eq (hK : K.IsCombinatorialManifoldWithBoundary n)
    (ω : K.Orientation n) (o : LinearOrder K.vertices) :
    ∃ X : K.OrderedOrientedCombinatorialManifold n, X.orientation = ω ∧ X.order = o :=
  ⟨⟨hK, ω, o⟩, rfl, rfl⟩

/-- The closed case: on a combinatorial manifold without boundary, whose vertex links are all
spheres, every orientation and every total order of the vertices make up an ordered oriented
combinatorial manifold. -/
theorem exists_of_isCombinatorialManifold (hK : K.IsCombinatorialManifold n)
    (ω : K.Orientation n) (o : LinearOrder K.vertices) :
    ∃ X : K.OrderedOrientedCombinatorialManifold n, X.orientation = ω ∧ X.order = o :=
  exists_orientation_eq_and_order_eq
    (BasicSanity.isCombinatorialManifoldWithBoundary_of_isCombinatorialManifold hK) ω o

/-- An ordered oriented combinatorial manifold is determined by its orientation and its order. -/
theorem eq_of_orientation_eq_of_order_eq {X Y : K.OrderedOrientedCombinatorialManifold n}
    (hω : X.orientation = Y.orientation) (ho : X.order = Y.order) : X = Y := by
  cases X
  cases Y
  cases hω
  cases ho
  rfl

/-- An ordered oriented combinatorial manifold has finitely many faces, and in dimension `n + 1`
the link of each of its vertices is a combinatorial `n`-sphere or a combinatorial `n`-ball. -/
theorem finite_faces_and_isCombinatorialSphere_link
    (X : K.OrderedOrientedCombinatorialManifold (n + 1)) :
    K.faces.Finite ∧ ∀ v ∈ K.vertices,
      (K.link {v}).IsCombinatorialSphere n ∨ (K.link {v}).IsCombinatorialBall n :=
  X.isCombinatorialManifoldWithBoundary

/-- Reversing the orientation of an ordered oriented combinatorial manifold gives another one
with the same order; it is different when the manifold has an `n`-simplex. -/
theorem exists_orientation_eq_reverse (X : K.OrderedOrientedCombinatorialManifold n) :
    ∃ Y : K.OrderedOrientedCombinatorialManifold n,
      Y.orientation = X.orientation.reverse ∧ Y.order = X.order ∧
        ∀ f, K.IsOrderedFace f → Y.orientation.toFun f ≠ X.orientation.toFun f := by
  refine ⟨⟨X.isCombinatorialManifoldWithBoundary, X.orientation.reverse, X.order⟩, rfl, rfl,
    fun f hf h => ?_⟩
  have h' : -X.orientation.toFun f = X.orientation.toFun f := h
  rcases X.orientation.toFun_eq_one_or f hf with h1 | h1 <;> omega

end General

end Geometry.SimplicialComplex.OrderedOrientedSanity
