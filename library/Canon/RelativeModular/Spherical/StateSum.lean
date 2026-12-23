/-
The state sum of modified 6j-symbols of an H-triangulation.
-/
import Canon.RelativeModular.Spherical
import Canon.RelativeModular.Spherical.ModifiedSixJ
import Canon.RelativeModular.Spherical.HTriangulation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The state sum of modified 6j-symbols

For an H-triangulation with an admissible colouring by the grading group, a state gives a generic
simple object of the prescribed degree to every edge. Each tetrahedron then has a modified
6j-symbol: its graph has a vertex for each face and an edge for each edge of the tetrahedron.
The symbols are contracted along the faces by the pairings of theta graphs and summed over the
states with the weights `b` on the edges of the link and `d` on the others.

## Main definitions

* `RelativeModular.RepresentativeSystem`: representatives of the simple objects, by degree.
* `RelativeModular.IsStateSumWeight`: the functions `b` of the state sum.
* `TuraevViro.HTriangulation.EdgeDirection`: a direction for each edge.
* `TuraevViro.HTriangulation.Colouring.IsAdmissible`: a colouring by generic degrees.
* `TuraevViro.HTriangulation.states`: the states of a colouring.
* `TuraevViro.HTriangulation.FaceBases`: dual bases of the multiplicity spaces of the faces.
* `TuraevViro.HTriangulation.stateSum`: the state sum.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory StringDiagram

universe w₁ w v u

namespace RelativeModular

/-- The simple objects `V_i` of the state sum, sorted by degree, in a relative spherical category.
There are no non-zero morphisms between different ones, and the dual of each is isomorphic to one of
them, `V_{i*}`. For each degree `g` they give the set `I^g` of the `V_i` of that degree. For `g`
outside `X` the set `I^g` is finite, and every object of degree `g` is a direct sum of finitely many
of its members. Every simple object of a degree outside `X` is isomorphic to exactly one member, by
`TuraevViro.StateSumSanity.existsUnique_representative`.

See more: gpt-modified-6j-symbols p.25
See more: gpt-modified-6j-symbols p.5
See more: costantino-geer-patureau-surgery-non-semisimple p.24
Convention: `I^g` is a set of objects, so `i*` is the member isomorphic to the dual; a modified dimension `d` exists but is not part of the data, it is an argument of the state sum; in degrees of `X` nothing more is asked; the isomorphisms `w_i` of the source's basic data are not asked for, and systems whose members have them are the source's (`RelativeModular.IsRelativeSpherical.exists_representativeSystem_iff`). -/
structure RepresentativeSystem (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] {G : Type w₁} [AddCommGroup G]
    (𝒞 : G → ObjectProperty C) (X : Set G) where
  /-- The category is relative spherical for some modified dimension. -/
  exists_isRelativeSpherical : ∃ d : C → k, IsRelativeSpherical k 𝒞 X d
  /-- The set `I^g` of the `V_i` of degree `g`. -/
  reps : G → Set C
  /-- Its members have degree `g`. -/
  mem_degree : ∀ g, ∀ V ∈ reps g, 𝒞 g V
  /-- Its members are simple. -/
  isSimple : ∀ g, ∀ V ∈ reps g, ModifiedTrace.IsSimple k V
  /-- There is no non-zero morphism between two different members of a degree. -/
  hom_eq_zero : ∀ g, ∀ V ∈ reps g, ∀ W ∈ reps g, V ≠ W → ∀ f : V ⟶ W, f = 0
  /-- The dual of a member is isomorphic to a member of the opposite degree. -/
  exists_dual : ∀ g, ∀ V ∈ reps g, ∃ W ∈ reps (-g), Nonempty ((Vᘁ : C) ≅ W)
  /-- There are finitely many members of a degree outside `X`. -/
  finite : ∀ g, g ∉ X → (reps g).Finite
  /-- Every object of a degree outside `X` is a direct sum of finitely many of them. -/
  exists_decomposition : ∀ g, g ∉ X → ∀ V, 𝒞 g V →
    ∃ (n : ℕ) (W : Fin n → C) (b : Bicone W),
      b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, W i ∈ reps g

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {G : Type w₁} [AddCommGroup G]

/-- A function `b` on the generic simple objects, invariant under isomorphism and duality, that
is multiplicative for the fusion of generic degrees: for `g₁, g₂, g₁ + g₂ ∉ X` and `V` simple of
degree `g₁ + g₂`, `b V` is the sum over simple `V₁, V₂` of degrees `g₁, g₂` of
`b V₁ * b V₂ * dim Hom(V, V₁ ⊗ V₂)`.  It is the source's law, for three degrees with sum zero and
the multiplicity spaces of three objects: `RelativeModular.isStateSumWeight_iff_multiplicity`.

See more: gpt-modified-6j-symbols p.26
Convention: `I₀` is the generic simple objects, the index set of `IsRelativeSpherical`: only the values there are constrained or read, so `b` on all objects is `b` on `I₀`; the source's `H(j, j₁, j₂)`, `g + g₁ + g₂ = 0`, is `Hom(V, V₁ ⊗ V₂)` for `V` dual to `j`. -/
structure IsStateSumWeight (𝒞 : G → ObjectProperty C) (X : Set G) (b : C → k) : Prop where
  /-- Isomorphic generic simple objects have the same weight. -/
  eq_of_iso : ∀ V W : C, IsGenericSimple k 𝒞 X V → (V ≅ W) → b V = b W
  /-- A generic simple object and its dual have the same weight. -/
  rightDual : ∀ V : C, IsGenericSimple k 𝒞 X V → b (Vᘁ : C) = b V
  /-- The multiplicative law. -/
  fusion : ∀ (A : RepresentativeSystem k 𝒞 X) (g₁ g₂ : G) (h₁ : g₁ ∉ X) (h₂ : g₂ ∉ X),
    g₁ + g₂ ∉ X → ∀ V ∈ A.reps (g₁ + g₂),
      b V = ∑ V₁ ∈ (A.finite g₁ h₁).toFinset, ∑ V₂ ∈ (A.finite g₂ h₂).toFinset,
        b V₁ * b V₂ * (Module.finrank k (V ⟶ V₁ ⊗ V₂) : k)

end RelativeModular

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- An end of an edge seen from the other vertex: the same colour, the opposite direction. -/
def flipEnd (e : C × Bool) : C × Bool :=
  (e.1, !e.2)

/-- The theta graph with the vector `x` on the left vertex and `y` on the right one, its marked
point on the outer edge. -/
def thetaGraph (e₁ e₂ e₃ : C × Bool) (x : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃]))
    (y : 𝟙_ C ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁])) : MarkedDrawing C where
  before := []
  edge := e₁
  after := [flipEnd e₁]
  lower :=
    drawingLayer (graphCoupons C) [] (.inl ⟨[e₁, e₂, e₃], x⟩) [] [] [e₁, e₂, e₃] rfl rfl ≫
    drawingLayer (graphCoupons C) [e₁, e₂, e₃] (.inl ⟨[flipEnd e₃, flipEnd e₂, flipEnd e₁], y⟩)
      [] [e₁, e₂, e₃] [e₁, e₂, e₃, flipEnd e₃, flipEnd e₂, flipEnd e₁] rfl rfl ≫
    drawingLayer (graphCoupons C) [e₁, e₂] (.inr (.inl (e₃.1, e₃.2, true)))
      [flipEnd e₂, flipEnd e₁] _ [e₁, e₂, flipEnd e₂, flipEnd e₁] rfl rfl ≫
    drawingLayer (graphCoupons C) [e₁] (.inr (.inl (e₂.1, e₂.2, true)))
      [flipEnd e₁] _ [e₁, flipEnd e₁] rfl rfl
  upper := drawingLayer (graphCoupons C) [] (.inr (.inl (e₁.1, e₁.2, true))) [] _ [] rfl rfl

/-- The cyclic isomorphism at a vertex with three ends: the first becomes the last. -/
def turnEnds [PivotalCategoryB C] {e₁ e₂ e₃ : C × Bool}
    (x : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃])) : 𝟙_ C ⟶ rowObj (endRow id [e₂, e₃, e₁]) :=
  (denote (graphCoupons C)).map (bendVertex (graphCoupons C) e₁.1 e₁.2 [e₂, e₃] x)

open Classical in
/-- The pairing `(x, y)` of the multiplicity spaces of three oriented coloured edges seen from
their two ends, at least one colour lying in `I₀`: the number `d(V)⟨T⟩` of their theta graph cut
at the first edge with colour in `I₀`, after turning both vertices to make that edge the first.
Any other edge with colour in `I₀` gives the same number:
`ModifiedTrace.IsPairwiseAmbidextrous.thetaPairing_turnEnds_of_or`.

See more: gpt-modified-6j-symbols p.9
Convention: the cut is at the first edge in `I₀`, any other giving the same number for a t-ambi pair `(I₀, d)`; with no colour in `I₀`, outside the source's domain, it is at the third. -/
noncomputable def thetaPairing [PivotalCategoryB C] (k : Type w) [Field k] [Preadditive C]
    [Linear k C] (I₀ : ObjectProperty C) (d : C → k) {e₁ e₂ e₃ : C × Bool}
    (x : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃]))
    (y : 𝟙_ C ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁])) : k :=
  if I₀ e₁.1 then (thetaGraph e₁ e₂ e₃ x y).cutValue k d
  else if I₀ e₂.1 then (thetaGraph e₂ e₃ e₁ (turnEnds x) (turnEnds (turnEnds y))).cutValue k d
  else (thetaGraph e₃ e₁ e₂ (turnEnds (turnEnds x)) (turnEnds y)).cutValue k d

end CategoryTheory.PivotalCategoryB

namespace TuraevViro

open PivotalCategoryB
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] {L : Set M} (H : HTriangulation M L)

/-- A direction on every edge: `forward t a b` says that the edge of the tetrahedron `t` between `a`
and `b` is directed from `a` to `b`, and glued edges are directed alike. The states read along these
directions are the source's maps with `φ(-e) = φ(e)*`
(`TuraevViro.HTriangulation.exists_equiv_orientedStates`).

See more: gpt-modified-6j-symbols p.26
Convention: a state is given by its colours on the edges so directed, the reversed edge having the dual colour; a vertex is not joined to itself. -/
structure HTriangulation.EdgeDirection where
  /-- Whether the edge goes from the first vertex to the second. -/
  forward : H.tri.Tet → Fin 4 → Fin 4 → Bool
  /-- A vertex is not joined to itself. -/
  forward_self : ∀ t a, forward t a a = false
  /-- Exactly one of the two directions is chosen. -/
  forward_swap : ∀ t a b, a ≠ b → forward t b a = !forward t a b
  /-- Glued edges are directed alike. -/
  forward_perm : ∀ f a b, a ≠ (H.tri.side (f, false)).2 → b ≠ (H.tri.side (f, false)).2 →
    forward (H.tri.side (f, true)).1 (H.tri.perm f a) (H.tri.perm f b) =
      forward (H.tri.side (f, false)).1 a b

variable {C : Type u} [Category.{v} C] {G : Type w₁} [AddCommGroup G]

/-- The edge of the triangulation between two vertices of a tetrahedron. -/
def HTriangulation.edgeBetween (t : H.tri.Tet) (a b : Fin 4) (h : a ≠ b) : H.tri.Edge :=
  H.tri.edge t ⟨{a, b}, Finset.card_pair h⟩

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {𝒞 : G → ObjectProperty C} {X : Set G}

omit [Category.{v} C] in
/-- A colouring is *admissible* when it gives every edge a degree outside `X`.

See more: gpt-modified-6j-symbols p.26 -/
def HTriangulation.Colouring.IsAdmissible {H : HTriangulation M L} (Φ : H.Colouring G)
    (X : Set G) : Prop :=
  ∀ t a b, a ≠ b → Φ.value t a b ∉ X

/-- The *states* of a colouring: a chosen simple object on every edge, of the degree that the
colouring gives to the directed edge.  They correspond one to one to the maps `φ` on all oriented
edges `e`, with values in the representatives `I^g` of the degree `g` of `e`, such that
`φ(-e) = φ(e)*` (`TuraevViro.HTriangulation.exists_equiv_orientedStates`).

See more: gpt-modified-6j-symbols p.26 -/
def HTriangulation.states [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C]
    (Φ : H.Colouring G) (ε : H.EdgeDirection)
    (A : RelativeModular.RepresentativeSystem k 𝒞 X) : Set (H.tri.Edge → C) :=
  {c | ∀ t a b (h : a ≠ b), ε.forward t a b = true →
    c (H.edgeBetween t a b h) ∈ A.reps (Φ.value t a b)}

/-- For two vertices `a, b` of the graph of a tetrahedron, which are two faces, the edge `x, y`
of the tetrahedron common to the faces, directed so that `a, b, x, y` is an even order. -/
def oppositeEdge : Fin 4 → Fin 4 → Fin 4 × Fin 4 :=
  ![![(0, 0), (2, 3), (3, 1), (1, 2)], ![(3, 2), (1, 1), (0, 3), (2, 0)],
    ![(1, 3), (3, 0), (2, 2), (0, 1)], ![(2, 1), (0, 2), (1, 0), (3, 3)]]

/-- The labelled graph of the tetrahedron `t` in the state `c`, for a numbering `π` of its
vertices: its vertex `a` is the face opposite to `π a` and its edges are the edges of `t`; at a
face each edge counts as directed along the boundary of that face. An edge of the graph carries the
opposite edge of the tetrahedron, by `TuraevViro.HTriangulation.labelling_edgeEnd`.

See more: gpt-modified-6j-symbols p.26, gpt-modified-6j-symbols p.8
Convention: for a positive numbering the graph from `a` to `b` gets the edge `π x → π y` with `a, b, x, y` even, so that the face opposite to `v₄` has the space `H(φ(v₂v₁), φ(v₃v₂), φ(v₁v₃))`, as on the page. -/
def HTriangulation.labelling (c : H.tri.Edge → C) (ε : H.EdgeDirection) (t : H.tri.Tet)
    (π : Equiv.Perm (Fin 4)) : TetrahedralLabelling C where
  edgeEnd a b h :=
    (c (H.edgeBetween t (π (oppositeEdge a b).1) (π (oppositeEdge a b).2)
        (π.injective.ne (by revert a b; decide))),
      ε.forward t (π (oppositeEdge a b).1) (π (oppositeEdge a b).2))
  edgeEnd_symm a b h := by
    have hs : oppositeEdge b a = ((oppositeEdge a b).2, (oppositeEdge a b).1) := by
      revert a b; decide
    have hn : (oppositeEdge a b).1 ≠ (oppositeEdge a b).2 := by revert a b; decide
    simp only [hs, HTriangulation.edgeBetween, Finset.pair_comm (π (oppositeEdge a b).2)]
    exact Prod.ext rfl (ε.forward_swap t _ _ (π.injective.ne hn))

variable [PivotalCategoryB C]

/-- Vectors on the side `(f, s)` of a face: one for every first edge at the corresponding vertex
of the graph of the tetrahedron of that side. -/
abbrev HTriangulation.SideVectors (c : H.tri.Edge → C) (ε : H.EdgeDirection)
    (π : H.tri.Tet → Equiv.Perm (Fin 4)) (f : H.tri.Face) (s : Bool) : Type v :=
  ∀ (t : H.tri.Tet) (τ : alternatingGroup (Fin 4)),
    H.tri.side (f, s) = (t, π t (τ.1 0)) → (H.labelling c ε t (π t)).multiplicitySpace τ

/-- The vectors on a side are symmetrised: they correspond under the cyclic isomorphisms. -/
def HTriangulation.IsSymmetrizedSide (c : H.tri.Edge → C) (ε : H.EdgeDirection)
    (π : H.tri.Tet → Equiv.Perm (Fin 4)) {f : H.tri.Face} {s : Bool}
    (x : H.SideVectors c ε π f s) : Prop :=
  ∀ t τ (h : H.tri.side (f, s) = (t, π t (τ.1 0))),
    x t (τ * TetrahedralLabelling.turn) h = (H.labelling c ε t (π t)).cyclicMap τ (x t τ h)

/-- Dual bases of the symmetrised multiplicity spaces on the two sides of every face: families
that span them and are dual for the theta pairing, the first edge on one side matched with the
last on the other through the gluing of the face.

See more: gpt-modified-6j-symbols p.26, gpt-modified-6j-symbols p.9
Convention: the contraction along a face is the sum over a pair of dual bases, which is the inverse of the pairing. -/
structure HTriangulation.FaceBases (k : Type w) [Field k] [Linear k C]
    (𝒞 : G → ObjectProperty C) (X : Set G) (d : C → k) (c : H.tri.Edge → C) (ε : H.EdgeDirection)
    (π : H.tri.Tet → Equiv.Perm (Fin 4)) where
  /-- The dimension of the spaces of a face. -/
  dim : H.tri.Face → ℕ
  /-- The basis vectors. -/
  vec : ∀ (f : H.tri.Face) (s : Bool), Fin (dim f) → H.SideVectors c ε π f s
  /-- They are symmetrised. -/
  symmetrized : ∀ f s i, H.IsSymmetrizedSide c ε π (vec f s i)
  /-- They span the symmetrised vectors. -/
  span : ∀ f s (x : H.SideVectors c ε π f s), H.IsSymmetrizedSide c ε π x →
    ∃ a : Fin (dim f) → k, ∀ t τ h, x t τ h = ∑ i, a i • vec f s i t τ h
  /-- The families on the two sides are dual. -/
  dual : ∀ f (i j : Fin (dim f)) t τ (h : H.tri.side (f, false) = (t, π t (τ.1 0))),
    ∃ (t' : H.tri.Tet) (τ' : alternatingGroup (Fin 4))
      (h' : H.tri.side (f, true) = (t', π t' (τ'.1 0))),
      π t' (τ'.1 1) = H.tri.perm f (π t (τ.1 2)) ∧ π t' (τ'.1 2) = H.tri.perm f (π t (τ.1 1)) ∧
      ∃ he : (H.labelling c ε t' (π t')).ends τ' =
          [flipEnd ((H.labelling c ε t (π t)).edgeEnd (τ.1 0) (τ.1 2)
              (τ.1.injective.ne (by decide))),
            flipEnd ((H.labelling c ε t (π t)).edgeEnd (τ.1 0) (τ.1 3)
              (τ.1.injective.ne (by decide))),
            flipEnd ((H.labelling c ε t (π t)).edgeEnd (τ.1 0) (τ.1 1)
              (τ.1.injective.ne (by decide)))],
        thetaPairing k (RelativeModular.IsGenericSimple k 𝒞 X) d (vec f false i t τ h)
            (vec f true j t' τ' h' ≫ eqToHom (congrArg (fun l => rowObj (endRow id l)) he)) =
          if i = j then 1 else 0

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]

open Classical in
/-- The state sum of modified 6j-symbols of an admissible colouring on an oriented manifold, in a
relative spherical category with modified dimension `d` and weight `b`, for a positive numbering of
the vertices of every tetrahedron: over the states, the product of `b` over the edges of the link
and of `d` over the other edges, times the contraction of the symbols of the tetrahedra along the
faces.  It depends on the colouring alone and not on the other choices, by
`RelativeModular.stateSum_independent`.

See more: gpt-modified-6j-symbols p.26
Convention: the auxiliary choices are arguments: edge directions, positive numberings, representatives, and dual bases that write the contraction; that they exist and that the sum does not depend on them is asked by `RelativeModular.stateSum_independent`, not built in. -/
noncomputable def HTriangulation.stateSum [MonoidalPreadditive C] [MonoidalLinear k C]
    (o : Manifold.Orientation (𝓡 3) M) (d b : C → k)
    (Φ : H.Colouring G) (_hΦ : Φ.IsAdmissible X) (ε : H.EdgeDirection)
    (π : H.tri.Tet → Equiv.Perm (Fin 4)) (_hπ : H.tri.IsPositiveNumbering o π)
    (A : RelativeModular.RepresentativeSystem k 𝒞 X)
    (B : ∀ c ∈ H.states Φ ε A, H.FaceBases k 𝒞 X d c ε π)
    (_hd : RelativeModular.IsRelativeSpherical k 𝒞 X d := by assumption)
    (_hb : RelativeModular.IsStateSumWeight k 𝒞 X b := by assumption) : k :=
  ∑ᶠ c : H.states Φ ε A,
    (∏ e, if e ∈ H.linkEdges then b (c.1 e) else d (c.1 e)) *
      ∑ r : ∀ f, Fin ((B c.1 c.2).dim f), ∏ t,
        (H.labelling c.1 ε t (π t)).modifiedSixJ k (RelativeModular.IsGenericSimple k 𝒞 X) d
          fun τ =>
          (B c.1 c.2).vec (H.tri.side.symm (t, π t (τ.1 0))).1
            (H.tri.side.symm (t, π t (τ.1 0))).2 (r _) t τ (H.tri.side.apply_symm_apply _)

end TuraevViro
