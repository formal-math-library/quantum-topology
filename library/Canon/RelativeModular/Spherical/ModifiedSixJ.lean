/-
Cutting coloured graphs on the sphere, and modified 6j-symbols.
-/
import Canon.CategoryTheory.Monoidal.Spherical.GraphEvaluation
import Canon.RelativeModular.Spherical
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Cut graphs and modified 6j-symbols

A coloured graph on the sphere is cut open at a point of one of its edges. The point at which it
is cut is given on a drawing of the graph: a row of the drawing and one strand of that row. The
part of the drawing on the left of the strand is pulled round to the left and the part on the
right to the right, which leaves an endomorphism of the object of the strand. With a modified
dimension `d` its scalar gives the number `d(V)⟨T⟩`.

The modified 6j-symbol is this number for the tetrahedral graph cut at an edge with colour in the
set `I₀` on which `d` is a modified dimension. The vertices of the tetrahedron
are `0, 1, 2, 3`, in this order positively oriented. An even permutation `τ` names a vertex
`τ 0` together with a first edge at it, the one to `τ 1`; the other two follow in the cyclic
order, to `τ 3` and to `τ 2`. So a symmetrised vector at the vertices is a family indexed by
the even permutations, and the twelve rotations of the tetrahedron act by multiplication.

## Main definitions

* `CategoryTheory.PivotalCategoryB.MarkedDrawing`: a drawing with a point on one of its strands.
* `CategoryTheory.PivotalCategoryB.MarkedDrawing.IsColouredBy`: all colours lie in a class.
* `CategoryTheory.PivotalCategoryB.MarkedDrawing.cutValue`: the number `d(V)⟨T⟩` of the cut.
* `CategoryTheory.PivotalCategoryB.TetrahedralLabelling`: oriented coloured edges of a
  tetrahedron.
* `CategoryTheory.PivotalCategoryB.TetrahedralLabelling.modifiedSixJ`: the modified 6j-symbol.
-/

namespace CategoryTheory.PivotalCategoryB

open MonoidalCategory StringDiagram

universe w v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A coloured ribbon graph `T` in the sphere with a point of one of its edges at which it is to
be cut. The graph is given as it lies in the plane, the sphere without a point off it, split into
layers by the row through the point: this row has the ends `before` to the left of the point,
the end `edge` at it and the ends `after` to its right, `lower` is what lies below the row and
`upper` what lies above. Cutting at the point opens the drawing to the endomorphism `cutEnd` of
the object at `edge`, the cutting presentation of `T`.

See more: gpt-modified-6j-symbols p.6, geer-patureau-virelizier-traces-ideals p.12
Convention: `T_V` as closure `T` and cut point (equivalent), a representative, opened by `cutEnd`; isotopy: `SameGraph`; point off turning points; read up: source's down edge is up (`true`), either allowed; coupon ends all on top, others bent by duality; any valence; colours any objects, `V` simple where used. -/
structure MarkedDrawing where
  /-- The ends on the left of the point. -/
  before : List (C × Bool)
  /-- The strand at the point: its colour, and true when it runs up. -/
  edge : C × Bool
  /-- The ends on the right of the point. -/
  after : List (C × Bool)
  /-- The part of the drawing below the row. -/
  lower : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) (before ++ edge :: after)
  /-- The part of the drawing above the row. -/
  upper : drawingRow (graphCoupons C) (before ++ edge :: after) ⟶ drawingRow (graphCoupons C) []

/-- The edges of a tetrahedron with the vertices `0, 1, 2, 3`, each oriented and coloured by an
object of `C`: for two distinct vertices `a, b` the colour of the edge between them and true
when the edge, oriented as in the source, points from `b` to `a`, towards the first vertex.
A strand standing for its colour is drawn running up, against the arrow of the source, so true at
an end says both that the drawn strand starts there and that the source's arrow ends there.
The graph of six labels in the source is the labelling determined by the ends at its vertices:
`CategoryTheory.PivotalCategoryB.TetrahedralLabelling.existsUnique_ends_eq`.

See more: gpt-modified-6j-symbols p.8
Convention: colours are objects in place of indices of basic data; the vertices `0, 1, 2, 3` in this order are positively oriented; true at an end: the source's arrow points to that vertex (the strand standing for the colour is drawn from it, running up, against that arrow). -/
structure TetrahedralLabelling where
  /-- The colour of the edge between two vertices, and true when it points to the first, its
  strand being drawn from the first to the second. -/
  edgeEnd : ∀ a b : Fin 4, a ≠ b → C × Bool
  /-- Read from its other vertex an edge has the same colour and the other direction. -/
  edgeEnd_symm : ∀ (a b : Fin 4) (h : a ≠ b),
    edgeEnd b a h.symm = ((edgeEnd a b h).1, !(edgeEnd a b h).2)

variable {C} [PivotalCategoryB C]

/-- Two marked drawings are drawings of one graph on the sphere whose vertices are round coupons
with vectors in the cyclically symmetrised multiplicity spaces: moves of the drawings lead from
one to the other, the isotopies of the plane, another first edge at a vertex with the vector
transformed by the cyclic isomorphism, and the passage of a strand over the removed point. So
two thickenings of a graph with vectors are one graph; no other part of a drawing is evaluated.
The marked points need not correspond. Connected graphs are the same exactly when they are isotopic
in the sphere: `CategoryTheory.PivotalCategoryB.MarkedDrawing.sameGraph_iff_exists_isotopy`.

See more: gpt-modified-6j-symbols p.6, gpt-modified-6j-symbols p.5, kirillov-balsam-turaev-viro-extended-tqft p.5
Convention: the graphs are pairs `(Γ, h)`: vertices are round coupons with symmetrised vectors, every thickening to a box being one graph. Isotopy in the sphere is generated by: exchange of heights; zigzags; first edge bent round a vertex, its vector moved cyclically; strand over infinity. -/
def MarkedDrawing.SameGraph (P P' : MarkedDrawing C) : Prop :=
  Quot.mk (SphereMove (graphCoupons C)) (P.lower ≫ P.upper) =
    Quot.mk (SphereMove (graphCoupons C)) (P'.lower ≫ P'.upper)

/-- The marked drawing is a graph coloured by the objects of `A`: every edge carries such an
object, so every end in every row through which the drawing passes does, as each edge meets some
row.

See more: gpt-modified-6j-symbols p.4
See more: geer-patureau-virelizier-traces-ideals p.15; gpt-modified-6j-symbols p.7
Convention: the edge colours alone are restricted, to a class `A` of objects, as in Definition 1 to the set `{V_i}`; all C-coloured graphs are those for the class of all objects; a free loop counts as an edge; no condition on connectedness or valence. -/
def MarkedDrawing.IsColouredBy (P : MarkedDrawing C) (A : ObjectProperty C) : Prop :=
  ∀ (r : List (C × Bool)) (f : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) r)
    (g : drawingRow (graphCoupons C) r ⟶ drawingRow (graphCoupons C) []),
      f ≫ g = P.lower ≫ P.upper → ∀ e ∈ r, A e.1

/-- The row of a marked drawing, as the product of the three parts at the marked point. -/
def MarkedDrawing.rowIso (P : MarkedDrawing C) :
    (denote (graphCoupons C)).obj (drawingRow (graphCoupons C) (P.before ++ P.edge :: P.after)) ≅
      rowObj (endRow id P.before) ⊗ (signedEnd id P.edge ⊗ rowObj (endRow id P.after)) :=
  eqToIso (congrArg rowObj List.map_append) ≪≫
    rowAppend (endRow id P.before) (endRow id (P.edge :: P.after)) ≪≫
    whiskerLeftIso _ (rowAppend [signedEnd id P.edge] (endRow id P.after))

/-- The drawing cut open at the marked point: the endomorphism of the object of the marked
strand left when the strands before it are closed on the left and those after it on the
right. -/
def MarkedDrawing.cutEnd (P : MarkedDrawing C) : signedEnd id P.edge ⟶ signedEnd id P.edge :=
  TensorCat.partialTracePlus pivotalNatIso (TensorCat.partialTraceMinus pivotalNatIso
    (P.rowIso.inv ≫ ((denote (graphCoupons C)).map P.upper ≫
      (denote (graphCoupons C)).map P.lower) ≫ P.rowIso.hom))

/-- The number `d(V)⟨T⟩` of a graph cut open at a point of an edge coloured `V`, where the cut
graph `T` denotes `⟨T⟩` times the identity.

See more: gpt-modified-6j-symbols p.7, gpt-modified-6j-symbols p.6
Convention: the scalar is zero when the endomorphism is no multiple of the identity or is a multiple in more than one way, which does not happen for a simple colour; where the strand runs down it is the scalar of the dual of the endomorphism of `V`, the same number. -/
noncomputable def MarkedDrawing.cutValue (k : Type w) [Field k] [Preadditive C] [Linear k C]
    (d : C → k) (P : MarkedDrawing C) : k :=
  d P.edge.1 * TensorCat.endScalar k P.cutEnd

namespace TetrahedralLabelling

variable (L : TetrahedralLabelling C)

/-- The ends at the vertex `τ 0` in their cyclic order, the edge to `τ 1` first. -/
def ends (τ : alternatingGroup (Fin 4)) : List (C × Bool) :=
  [L.edgeEnd (τ.1 0) (τ.1 1) (τ.1.injective.ne (by decide)),
    L.edgeEnd (τ.1 0) (τ.1 3) (τ.1.injective.ne (by decide)),
    L.edgeEnd (τ.1 0) (τ.1 2) (τ.1.injective.ne (by decide))]

/-- The multiplicity module `H^{ijk} = Hom(𝟙, W₁ ⊗ W₂ ⊗ W₃)` of the three ends at the vertex
`τ 0` in one linear order compatible with their cyclic order, the one starting at the edge to
`τ 1`, before the identification along the cyclic isomorphisms: `W` is the colour of an edge
oriented towards the vertex and the dual of that of an edge oriented away from it, as in the
source. It is a vector space with the operations of the hom-sets.

See more: gpt-modified-6j-symbols p.5, gpt-modified-6j-symbols p.6
Convention: `H^{ijk}`, before identification into `H(i,j,k)`; an edge towards the vertex gives its colour, one away its dual, for `V_{i*}` (the first is drawn running up from the vertex); bracketed to the right; for even `τ` the counterclockwise order at `τ 0` seen from outside is `τ 1, τ 3, τ 2`. -/
abbrev multiplicitySpace (τ : alternatingGroup (Fin 4)) : Type v :=
  𝟙_ C ⟶ rowObj (endRow id (L.ends τ))

omit [PivotalCategoryB C] in
/-- The additive group of vectors at a vertex: the morphisms from the unit object. -/
instance [Preadditive C] (τ : alternatingGroup (Fin 4)) :
    AddCommGroup (L.multiplicitySpace τ) :=
  inferInstanceAs (AddCommGroup (𝟙_ C ⟶ rowObj (endRow id (L.ends τ))))

omit [PivotalCategoryB C] in
/-- The vectors at a vertex form a vector space, as morphisms of a linear category do. -/
instance (k : Type w) [Field k] [Preadditive C] [Linear k C] (τ : alternatingGroup (Fin 4)) :
    Module k (L.multiplicitySpace τ) :=
  inferInstanceAs (Module k (𝟙_ C ⟶ rowObj (endRow id (L.ends τ))))

/-- The turn about the vertex `0` by one step of the cyclic order. -/
def turn : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap 1 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

/-- The cyclic isomorphism of the multiplicity spaces at a vertex: the first factor of
`𝟙 ⟶ W₁ ⊗ W₂ ⊗ W₃` is carried round below to the last place.  Written out, `x` becomes
`(ε ⊗ 𝟙 ⊗ 𝟙 ⊗ 𝟙) ∘ (𝟙 ⊗ x ⊗ 𝟙) ∘ η` with the cup `η` and the cap `ε` of the dual of `W₁`
(`TetrahedralLabelling.cyclicMap_eq`).

See more: gpt-modified-6j-symbols p.5
Convention: the dual is the right dual, and the cup and the cap on the other side are those of the pivotal structure. -/
def cyclicMap (τ : alternatingGroup (Fin 4)) (φ : L.multiplicitySpace τ) :
    L.multiplicitySpace (τ * turn) :=
  (denote (graphCoupons C)).map (bendVertex (graphCoupons C)
    ((L.ends τ).head (List.cons_ne_nil _ _)).1 ((L.ends τ).head (List.cons_ne_nil _ _)).2
    (L.ends τ).tail φ)

/-- A family of vectors at the vertices, one for each choice of a first edge, is symmetrised
when the vectors at each vertex correspond under the cyclic isomorphisms: it is then one vector
in the symmetrised multiplicity space of each vertex, determined by any one of its three
representatives, which is arbitrary (`TetrahedralLabelling.bijective_symmetrized`).

See more: gpt-modified-6j-symbols p.5
Convention: an element of the tuple of symmetrised spaces is given by all twelve representatives, indexed by the even permutations. -/
def IsSymmetrized (x : ∀ τ, L.multiplicitySpace τ) : Prop :=
  ∀ τ, x (τ * turn) = L.cyclicMap τ (x τ)

/-- The representatives used in the drawing of the tetrahedron: at each vertex the first edge is
the one on the left. -/
def frame : Fin 4 → alternatingGroup (Fin 4) :=
  ![1, ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨Equiv.swap 0 2 * Equiv.swap 2 1, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨Equiv.swap 0 3 * Equiv.swap 3 1, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩]

omit [PivotalCategoryB C] in
/-- The vertex `τ 0` drawn between the strands `p` and `q`. -/
def vertexAmong (x : ∀ τ, L.multiplicitySpace τ) (p : List (C × Bool))
    (τ : alternatingGroup (Fin 4)) (q : List (C × Bool)) :
    drawingRow (graphCoupons C) (p ++ q) ⟶ drawingRow (graphCoupons C) (p ++ (L.ends τ ++ q)) :=
  drawingLayer (graphCoupons C) p (.inl ⟨L.ends τ, x τ⟩) q _ _ rfl rfl

omit [PivotalCategoryB C] in
/-- The edge between `a` and `b` closed by a highest point between the strands `p` and `q`. -/
def capAmong (p : List (C × Bool)) (a b : Fin 4) (h : a ≠ b) (q : List (C × Bool)) :
    drawingRow (graphCoupons C) (p ++ L.edgeEnd a b h :: L.edgeEnd b a h.symm :: q) ⟶
      drawingRow (graphCoupons C) (p ++ q) :=
  drawingLayer (graphCoupons C) p (.inr (.inl ((L.edgeEnd a b h).1, (L.edgeEnd a b h).2, true))) q
    _ _ (by rw [L.edgeEnd_symm a b h]; rfl) rfl

/-- The tetrahedral graph with the vectors `x` on its four vertices, in the plane: the vertices
`2, 1, 0` from left to right on a line and the vertex `3` inside the triangle. The marked point
is on the edge from `2` to `0`, the last one to be closed.

See more: gpt-modified-6j-symbols p.8
Convention: the plane is the boundary of the tetrahedron seen from inside, so that the order from left to right above a vertex is counterclockwise seen from outside. -/
def tetrahedralGraph (x : ∀ τ, L.multiplicitySpace τ) : MarkedDrawing C where
  before := []
  edge := L.edgeEnd 2 0 (by decide)
  after := [L.edgeEnd 0 2 (by decide)]
  lower :=
    L.vertexAmong x [] (frame 2) [] ≫
    L.vertexAmong x (L.ends (frame 2)) (frame 1) [] ≫
    L.vertexAmong x (L.ends (frame 2) ++ L.ends (frame 1)) (frame 0) [] ≫
    L.capAmong [L.edgeEnd 2 0 (by decide), L.edgeEnd 2 3 (by decide)] 2 1 (by decide)
      [L.edgeEnd 1 3 (by decide), L.edgeEnd 1 0 (by decide), L.edgeEnd 0 1 (by decide),
        L.edgeEnd 0 3 (by decide), L.edgeEnd 0 2 (by decide)] ≫
    L.capAmong [L.edgeEnd 2 0 (by decide), L.edgeEnd 2 3 (by decide), L.edgeEnd 1 3 (by decide)]
      1 0 (by decide) [L.edgeEnd 0 3 (by decide), L.edgeEnd 0 2 (by decide)] ≫
    L.vertexAmong x [L.edgeEnd 2 0 (by decide), L.edgeEnd 2 3 (by decide),
      L.edgeEnd 1 3 (by decide), L.edgeEnd 0 3 (by decide)] (frame 3)
      [L.edgeEnd 0 2 (by decide)] ≫
    L.capAmong [L.edgeEnd 2 0 (by decide), L.edgeEnd 2 3 (by decide), L.edgeEnd 1 3 (by decide)]
      0 3 (by decide)
      [L.edgeEnd 3 1 (by decide), L.edgeEnd 3 2 (by decide), L.edgeEnd 0 2 (by decide)] ≫
    L.capAmong [L.edgeEnd 2 0 (by decide), L.edgeEnd 2 3 (by decide)] 1 3 (by decide)
      [L.edgeEnd 3 2 (by decide), L.edgeEnd 0 2 (by decide)] ≫
    L.capAmong [L.edgeEnd 2 0 (by decide)] 2 3 (by decide) [L.edgeEnd 0 2 (by decide)]
  upper := L.capAmong [] 2 0 (by decide) []

/-- The labelling transported by an orientation-preserving symmetry `σ` of the tetrahedron: the
edge from `a` to `b` carries what the edge from `σ a` to `σ b` carried. The vectors at
`τ 0` become those at `σ (τ 0)`.

See more: gpt-modified-6j-symbols p.9 -/
def relabel (σ : alternatingGroup (Fin 4)) : TetrahedralLabelling C where
  edgeEnd a b h := L.edgeEnd (σ.1 a) (σ.1 b) (σ.1.injective.ne h)
  edgeEnd_symm a b h := L.edgeEnd_symm (σ.1 a) (σ.1 b) (σ.1.injective.ne h)

/-- Six rotations that carry the edge from `2` to `0` to the six edges, that edge first. -/
def cutRotations : List (alternatingGroup (Fin 4)) :=
  [1, ⟨Equiv.swap 0 3 * Equiv.swap 3 2, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨Equiv.swap 1 2 * Equiv.swap 2 0, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨Equiv.swap 2 3 * Equiv.swap 0 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩]

open Classical in
/-- The rotation carrying the edge from `2` to `0` to the edge that is cut: to the first edge in
the order of `cutRotations` with its colour in `I₀`, and the identity when there is none. -/
noncomputable def cutRotation (I₀ : ObjectProperty C) : alternatingGroup (Fin 4) :=
  (cutRotations.find? fun σ =>
    decide (I₀ (L.edgeEnd (σ.1 2) (σ.1 0) (σ.1.injective.ne (by decide))).1)).getD 1

/-- The modified 6j-symbol at the vectors `x` of a labelled oriented tetrahedron with at least
one colour in `I₀`: the number `d(V)⟨T⟩` of its tetrahedral graph cut open at an edge whose
colour `V` is in `I₀`, that edge being rotated to the marked one of `tetrahedralGraph`.  For a
t-ambi pair `(I₀, d)` every cut of the graph at a colour in `I₀` gives this number
(`IsSymmetrized.cutValue_eq_modifiedSixJ`).

See more: gpt-modified-6j-symbols p.9, gpt-modified-6j-symbols p.8
Convention: cut at the first edge in `I₀` of a fixed order, any other giving the same for a t-ambi pair `(I₀, d)`; with none, outside the source's domain, at the edge from `2` to `0`; given on vectors in the vertex modules `multiplicitySpace`, being the form on `H(Γ)` where these correspond cyclically. -/
noncomputable def modifiedSixJ (k : Type w) [Field k] [Preadditive C] [Linear k C]
    (I₀ : ObjectProperty C) (d : C → k) (x : ∀ τ, L.multiplicitySpace τ) : k :=
  ((L.relabel (L.cutRotation I₀)).tetrahedralGraph fun τ =>
    x (L.cutRotation I₀ * τ)).cutValue k d

/-- An end with its edge reversed and the colour dualised, or the same end. -/
def reverseIf (r : Bool) (e : C × Bool) : C × Bool :=
  bif r then ((e.1ᘁ : C), !e.2) else e

/-- The object of an end and that of its reversal: the pivotal isomorphism where the strand ran
up, that is where the edge pointed to the vertex, the identity otherwise. -/
def reverseIfIso : ∀ (r : Bool) (e : C × Bool), signedEnd id e ≅ signedEnd id (reverseIf r e)
  | false, _ => Iso.refl _
  | true, (V, true) => pivotalIso V
  | true, (_, false) => Iso.refl _

/-- The labelling with the edge `s` reversed and its colour replaced by the dual.

See more: gpt-modified-6j-symbols p.8
Convention: the dual is the right dual; a diagonal `s` changes nothing. -/
def reverse (s : Sym2 (Fin 4)) : TetrahedralLabelling C where
  edgeEnd a b h := reverseIf (decide (s(a, b) = s)) (L.edgeEnd a b h)
  edgeEnd_symm a b h := by
    simp only [Sym2.eq_swap (a := b) (b := a), L.edgeEnd_symm a b h]
    cases decide (s(a, b) = s) <;> rfl

/-- The vectors at the vertices transported to the labelling with the edge `s` reversed, by the
pivotal isomorphism `V ≅ Vᘁᘁ` at the vertex towards which that edge is oriented, where the colour
itself stands.

See more: gpt-modified-6j-symbols p.8
Convention: at the vertex away from which the edge is oriented the object `Vᘁ` stays, with the identity. -/
def reverseVectors (s : Sym2 (Fin 4)) (x : ∀ τ, L.multiplicitySpace τ)
    (τ : alternatingGroup (Fin 4)) : (L.reverse s).multiplicitySpace τ :=
  x τ ≫ ((reverseIfIso _ _).hom ⊗ₘ ((reverseIfIso _ _).hom ⊗ₘ (reverseIfIso _ _).hom))

end TetrahedralLabelling

end CategoryTheory.PivotalCategoryB
