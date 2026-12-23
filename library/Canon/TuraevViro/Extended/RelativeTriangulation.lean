/-
State sums of triangulated cobordisms with tubes.
-/
import Canon.Lemmas.Supplements.TuraevViro.ImageFaces
import Canon.Topology.PiecewiseLinear.PolytopeDecomposition
import Canon.TuraevViro.Extended.LabelledCylinder
import Canon.TuraevViro.Extended.RelativeTriangulation.Tubes

/-!
# State sums of triangulated cobordisms with tubes

Let `W` be a cobordism with corners between two surfaces whose boundary circles are closed by
coloured discs.  Along the side of `W` over every circle runs a tube, which joins the two discs of
the circle.  A triangulation of `W` that restricts to given triangulations of the two surfaces,
with a collar over the second one, is a decomposition into tetrahedra, prisms and tubes.  Its state
sum is a linear map between the state spaces of the two surfaces.

## Main definitions

* `TuraevViro.RelativeTriangulation W T T' L Q`: a triangulation of `W` by the complex `L` that
  restricts to `T` and `T'`, and the decomposition of the cobordism with tubes that it gives.
* `TuraevViro.RelativeTriangulation.contraction`: the contraction of the tetrahedra for one
  labelling of the edges.
* `TuraevViro.RelativeTriangulation.labelledValue`: the contraction of all 3-cells.
* `TuraevViro.RelativeTriangulation.value`: the state sum.
-/

noncomputable section

namespace TuraevViro

open BordismB Supplements.Tubes TriangulationB PreAbstractSimplicialComplex

variable {N : ClosedOrientedManifold 1} {reversed : Bool}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} {ι : Type} {p : ι → N.carrier}

/-- A combinatorial extended 3-manifold, given by a triangulation outside a collar that holds its
tubes: the cobordism `W` from `S` to `S'` with an open tube along each of its sides.

The complex `L` triangulates `W` and restricts to the triangulations `T` and `T'` of the two
surfaces.  The side of `W` over the circles is collapsed along its segments, so that the two
surfaces meet in their circles, and the triangulation of the collapsed space is compatible with the
smooth structure on open tetrahedra, whose positive orderings are those in `Q`.  Increasing maps of
vertices give the collars of the source and of the target at `0` in barycentric coordinates, and the
two discs that close a circle have the same sides, read from the marked point.  The orientation is
that of `W`, or the opposite one when `reversed` is true.

The tubes stand in a collar of the target.  With them the cobordism is decomposed into the simplices
of `L`, the products of those of `T'` with the interval, and the tubes: the inside of a tube is one
3-cell, those of its bottom and top discs are 2-cells, and the marked points on their rims are
vertices.  The edge between these two vertices is the longitude.

See more: kirillov-balsam-turaev-viro-extended-tqft p.27
See more: kirillov-balsam-turaev-viro-extended-tqft p.28
See more: kirillov-balsam-turaev-viro-extended-tqft p.24
Convention: open tubes only, each from a disc of the source to one of the target; usual 3-cells are tetrahedra and, in a collar of the target, prisms; the sides of the cobordism are collapsed onto the circles, and the vertices of the two surfaces are numbered in the order of those of the triangulation. -/
structure RelativeTriangulation (W : TwoBordism S S') (T : SurfaceTriangulation reversed S p)
    (T' : SurfaceTriangulation reversed S' p) {m : ℕ} (L : AbstractSimplicialComplex (Fin m))
    (Q : Set (Fin 4 → Fin m)) where
  /-- The homeomorphism onto the cobordism with its sides collapsed. -/
  toHomeomorph : L.stdRealization ≃ₜ W.Collapsed
  /-- The set `Q` consists of the positive orderings of the tetrahedra, and each has one. -/
  isOriented : (TriangulationB.ofHomeomorph L toHomeomorph).IsSmoothlyOrientable
      (orientBy reversed W.orientation) (Quot.mk _) 3 ∧
    Q = {v | (TriangulationB.ofHomeomorph L toHomeomorph).IsPositiveOrderingOver
      (orientBy reversed W.orientation) (Quot.mk _) v}
  /-- The vertices of the source. -/
  source : Fin T.triangulation.numVertices → Fin m
  /-- The vertices of the target. -/
  target : Fin T'.triangulation.numVertices → Fin m
  source_strictMono : StrictMono source
  target_strictMono : StrictMono target
  source_point : ∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
    (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization),
    ∃ hy : (stdSimplex.map source x : Fin m → ℝ) ∈ L.stdRealization,
      toHomeomorph ⟨_, hy⟩ =
        Quot.mk _ (W.sourceCollar (⟨0, le_rfl⟩, T.triangulation.toHomeomorph ⟨_, hx⟩))
  target_point : ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
    (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization),
    ∃ hy : (stdSimplex.map target x : Fin m → ℝ) ∈ L.stdRealization,
      toHomeomorph ⟨_, hy⟩ =
        Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, T'.triangulation.toHomeomorph ⟨_, hx⟩))
  /-- The circles of one index coincide, marked points included. -/
  disc_sides : ∀ j : ι,
    (StringNet.walk T.closure.toMap (T.closure.base.1 (Sum.inr j))).map
        (fun d => (source d.1.1, source d.1.2)) =
      (StringNet.walk T'.closure.toMap (T'.closure.base.1 (Sum.inr j))).map
        fun d => (target d.1.1, target d.1.2)
  /-- The cobordism with tubes is decomposed into the simplices of the triangulation, the products
  of those of the target with the interval, the tubes and their end discs, and the marked points on
  the rims of these discs are vertices. -/
  exists_decomposition : ∃ D : Topology.CellDecomposition (TubedCobordism W),
    D.cells = (⋃ s ∈ L.faces, {(s.card - 1, layer (openSimplex toHomeomorph s) {0})}) ∪
      (⋃ s ∈ T'.triangulation.complex.faces,
        {(s.card, layer (openSimplex toHomeomorph (s.image target)) (Set.Ioo 0 1)),
          (s.card - 1, layer (openSimplex toHomeomorph (s.image target)) {1})}) ∪
      (⋃ j : ι, {(3, layer (openDisc (p j)) (Set.Ioo 0 1)), (2, layer (openDisc (p j)) {0}),
        (2, layer (openDisc (p j)) {1})}) ∧
    ∀ j : ι, ∀ t ∈ ({0, 1} : Set unitInterval),
      (0, layer {Sum.inl (circlePoint W (p j))} {t}) ∈ D.cells

namespace RelativeTriangulation

universe w v u

open CategoryTheory MonoidalCategory Autonomous TensorCat
open RelativeComplex (mapEdge mapTriangle pairColour leg_eq_pairColour listObj_map)
open StringNet (boundaryWord discWord)
open scoped TensorProduct

variable {W : TwoBordism S S'} {T : SurfaceTriangulation reversed S p}
  {T' : SurfaceTriangulation reversed S' p} {m : ℕ} {L : AbstractSimplicialComplex (Fin m)}
  {Q : Set (Fin 4 → Fin m)} (K : RelativeTriangulation W T T' L Q)

include K in
/-- A simplex of the source is one of the triangulation. -/
theorem image_source_mem (s) (hs : s ∈ T.triangulation.complex.faces) :
    s.image K.source ∈ L.faces :=
  image_mem_of_map_mem_stdRealization K.source (fun x hx => (K.source_point x hx).1) hs

include K in
/-- A simplex of the target is one of the triangulation. -/
theorem image_target_mem (s) (hs : s ∈ T'.triangulation.complex.faces) :
    s.image K.target ∈ L.faces :=
  image_mem_of_map_mem_stdRealization K.target (fun x hx => (K.target_point x hx).1) hs

/-- An edge of the source, as an edge of the triangulation. -/
def sourceEdge : T.triangulation.complex.OrdEdge → L.OrdEdge :=
  mapEdge K.source K.source_strictMono K.image_source_mem

/-- An edge of the target, as an edge of the triangulation. -/
def targetEdge : T'.triangulation.complex.OrdEdge → L.OrdEdge :=
  mapEdge K.target K.target_strictMono K.image_target_mem

/-- The disc of a circle has the same word in the source and in the target. -/
theorem boundaryWord_disc {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (X : L.OrdEdge → C) (j : ι) :
    boundaryWord T.closure.toMap T.closure.orientation T.closure.base.1 (X ∘ K.sourceEdge)
        (Sum.inr j) =
      boundaryWord T'.closure.toMap T'.closure.orientation T'.closure.base.1 (X ∘ K.targetEdge)
        (Sum.inr j) := by
  show listObj _ (StringNet.walk T.closure.toMap _) = listObj _ (StringNet.walk T'.closure.toMap _)
  have h := leg_eq_pairColour T.closure K.source K.source_strictMono K.image_source_mem X
  have h' := leg_eq_pairColour T'.closure K.target K.target_strictMono K.image_target_mem X
  refine (congrArg (listObj · _) (funext h)).trans (Eq.trans ?_
    (congrArg (listObj · _) (funext h')).symm)
  exact (listObj_map (pairColour X)
      (fun d : T.triangulation.complex.Dart => (K.source d.1.1, K.source d.1.2)) _).trans
    ((congrArg _ (K.disc_sides j)).trans (listObj_map (pairColour X)
      (fun d : T'.triangulation.complex.Dart => (K.target d.1.1, K.target d.1.2)) _).symm)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

open Classical in
/-- The vector of the triangulation for the labelling `ℓ` of its edges, read as a linear map.  The
complex `L` is a combinatorial 3-manifold without tubes, and its boundary has triangles only: the
tubes and their discs come in with `labelledValue`.  Every tetrahedron has a vector in the product
of the spaces of its triangles.  These are contracted along the triangles inside to a vector in the
product of the spaces of the triangles on the boundary, that is a map from the triangles of the
source to those of the target.  In bases of the spaces of the triangles it is the sum, over the
states, of the product of the partition functions of the tetrahedra, times the map that takes the
coordinate of the state at the source to its vector at the target.

See more: kirillov-balsam-turaev-viro-extended-tqft p.17
Convention: triangulations; simple labels, each on its edge from the larger to the smaller vertex, so that `Z(F, l)` of a negatively ordered tetrahedron is the positive 6j-symbol of Barrett and Westbury; the vector in `H(∂M, l)` is read as a map between the two parts of `∂M`. -/
def contraction (ℓ : L.OrdEdge → SimpleClass C) :
    (⨂[k] t : T.triangulation.complex.OrdTriangle, (𝟙_ C ⟶ boundaryWord T.closure.toMap
        T.closure.orientation T.closure.base.1 (fun e => (ℓ (K.sourceEdge e)).out)
        (Sum.inl t))) →ₗ[k]
      ⨂[k] t : T'.triangulation.complex.OrdTriangle, (𝟙_ C ⟶ boundaryWord T'.closure.toMap
        T'.closure.orientation T'.closure.base.1 (fun e => (ℓ (K.targetEdge e)).out)
        (Sum.inl t)) :=
  haveI : Fintype T.triangulation.complex.OrdTriangle := @Fintype.ofFinite _ Subtype.finite
  ∑ᶠ s : ∀ t : L.OrdTriangle, DiscClosure.State k ℓ t,
    (∏ᶠ σ : L.OrdTetrahedron, (StateSum.categoryModel k C).tetrahedronWeight
        (fun a b c => modelBasis k a b c) Qᶜ (fun e => label k (ℓ e)) s σ) •
      (LinearMap.toSpanSingleton k _ (PiTensorProduct.tprod k fun t =>
          T'.closure.triangleStateVector k (ℓ ∘ K.targetEdge) t
            (s (mapTriangle K.target K.target_strictMono K.image_target_mem t))) ∘ₗ
        PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k _ k).compLinearMap fun t =>
          LinearMap.proj (s (mapTriangle K.source K.source_strictMono K.image_source_mem t)) ∘ₗ
            T.closure.triangleCoordinates k (ℓ ∘ K.sourceEdge) t))

/-! ### The decomposition with a collar over the target -/

/-- The vertices of the decomposition: those of the triangulation and those at the top of the
collar. -/
abbrev Vertex (_K : RelativeTriangulation W T T' L Q) : Type :=
  Fin m ⊕ Fin T'.triangulation.numVertices

/-- The edges of the decomposition: those of the triangulation, those at the top of the collar and
the vertical ones over the vertices of the target. -/
abbrev Edge (_K : RelativeTriangulation W T T' L Q) : Type :=
  L.OrdEdge ⊕ T'.triangulation.complex.OrdEdge ⊕ Fin T'.triangulation.numVertices

/-- A vertex on the boundary, which consists of the source and of the top of the collar. -/
def IsBoundaryVertex : K.Vertex → Prop
  | .inl x => x ∈ Set.range K.source
  | .inr _ => True

/-- An edge on the boundary. -/
def IsBoundaryEdge : K.Edge → Prop
  | .inl e => e ∈ Set.range K.sourceEdge
  | .inr (.inl _) => True
  | .inr (.inr _) => False

/-- The vector of the cobordism with tubes for one labelling `ℓ` of the edges, read as a map from
the space of the source to that of the target: the vectors of all 3-cells, contracted along the
2-cells inside.  The 3-cells are the tetrahedra and, in the collar over the target, a prism over
every triangle and a tube over every disc.  The tube of a circle joins the disc of the source to
that of the target.  The tetrahedra take the vectors of the triangles of the source to the bottom of
the collar, the discs keep theirs, and the collar takes all to the top. -/
def labelledValue (Y : ι → Center C) (ℓ : K.Edge → SimpleClass C) :
    StringNet.extendedLabelledStateSpace k T.closure.toMap T.closure.orientation T.closure.base
        (T.closure.colours Y) (fun e => (ℓ (Sum.inl (K.sourceEdge e))).out) →ₗ[k]
      StringNet.extendedLabelledStateSpace k T'.closure.toMap T'.closure.orientation
        T'.closure.base (T'.closure.colours Y) (fun e => (ℓ (Sum.inr (Sum.inl e))).out) :=
  labelledCylinder k T'.closure.toMap T'.closure.orientation T'.closure.base (T'.closure.colours Y)
      (fun e => (ℓ (Sum.inl (K.targetEdge e))).out) (fun x => (ℓ (Sum.inr (Sum.inr x))).out)
      (fun e => (ℓ (Sum.inr (Sum.inl e))).out) ∘ₗ
    (PiTensorProduct.tmulEquivDep k fun f : T'.triangulation.complex.OrdTriangle ⊕ ι =>
      (𝟙_ C ⟶ discWord (T'.closure.colours Y f) (boundaryWord T'.closure.toMap
        T'.closure.orientation T'.closure.base.1 (fun e => (ℓ (Sum.inl (K.targetEdge e))).out)
        f))).toLinearMap ∘ₗ
    TensorProduct.map (K.contraction k (ℓ ∘ Sum.inl))
      (PiTensorProduct.map fun j : ι => Linear.rightComp k (𝟙_ C)
        ((Y j).1 ◁ eqToHom (K.boundaryWord_disc (fun e => (ℓ (Sum.inl e)).out) j))) ∘ₗ
    (PiTensorProduct.tmulEquivDep k fun f : T.triangulation.complex.OrdTriangle ⊕ ι =>
      (𝟙_ C ⟶ discWord (T.closure.colours Y f) (boundaryWord T.closure.toMap
        T.closure.orientation T.closure.base.1 (fun e => (ℓ (Sum.inl (K.sourceEdge e))).out)
        f))).symm.toLinearMap

open Classical in
/-- The factors of the vertices and edges of the decomposition with the labelling `ℓ`: a vertex has
`D⁻²` inside and `D⁻¹` on the boundary, an edge the dimension of its label inside and the root of
it on the boundary. -/
def weight (r : SimpleClass C → k) (D : k) (ℓ : K.Edge → SimpleClass C) : k :=
  (∏ x : K.Vertex, if K.IsBoundaryVertex x then D⁻¹ else D⁻¹ ^ 2) *
    ∏ᶠ e : K.Edge, if K.IsBoundaryEdge e then r (ℓ e) else PivotalCategoryB.scalarDim k (ℓ e).out

open Classical in
/-- The state sum of the cobordism with tubes, as a map between the state spaces of its two
surfaces with the colours `Y` of the discs: the sum over the simple labellings of all edges of the
vectors `labelledValue` of the labelled cobordism, times the factors of its vertices and edges.  The
boundary is the source and the top of the collar over the target, which are disjoint; the edges and
vertices of a tube are inside unless they lie on it.

See more: kirillov-balsam-turaev-viro-extended-tqft p.29
See more: kirillov-balsam-turaev-viro-extended-tqft p.30
Convention: the decomposition is a triangulation, sides collapsed onto the circles, with a collar over the target that holds one tube for each circle; `Z(M)` in `H(∂M)` is read as a map; the roots `r` and `D` are arguments; `dim C ≠ 0` as in the source's characteristic zero, elsewhere `0⁻¹ = 0`. -/
def value (Y : ι → Center C)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) :
    T.closure.space k Y →ₗ[k] T'.closure.space k Y :=
  ∑ᶠ ℓ : K.Edge → SimpleClass C, K.weight k r.1 D.1 ℓ •
    (T'.closure.include_ k Y (ℓ ∘ Sum.inr ∘ Sum.inl) ∘ₗ K.labelledValue k Y ℓ ∘ₗ
      DirectSum.component k (T.triangulation.complex.OrdEdge → SimpleClass C)
        (fun l => StringNet.extendedLabelledStateSpace k T.closure.toMap T.closure.orientation
          T.closure.base (T.closure.colours Y) fun e => (l e).out) (ℓ ∘ Sum.inl ∘ K.sourceEdge))

end RelativeTriangulation

end TuraevViro
