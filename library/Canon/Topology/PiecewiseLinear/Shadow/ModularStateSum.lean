/-
The state sum of a shadowed polyhedron in a modular category.
-/
import Canon.TensorCat.DualityPairing
import Canon.TensorCat.TwistPivotal
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary
import Canon.Topology.PiecewiseLinear.Shadow.StateSum

/-!
# State sums of shadowed polyhedra

A shadowed polyhedron is a simple polyhedron with a gleam, an integer or half an odd one, for each
of its regions.  Its boundary is a link, which is empty for a closed polyhedron.  The state sum in a
modular category runs over the colourings of the regions by simple objects that extend a colouring
of the components of the link.

The polyhedron is given by a triangulation.  The colour of a triangle is that of the region round
its barycentre, and the Euler characteristic of a region is counted in the faces that it contains.
At a true vertex the four germs of singular edges carry the normalised 6j-symbol, at a singular
vertex of valence two the two germs are paired, and along each singular edge of the triangulation
the two ends are contracted by dual bases, all for the duality pairing of the category.

## Main definitions

* `FurtherTheory.regionEuler`: the Euler characteristic of a region.
* `FurtherTheory.contraction`: the contraction of the symbols at the vertices.
* `FurtherTheory.linkStates`: the colourings that extend the colours of the link.
* `FurtherTheory.shadowStateSum`: the state sum.
-/

noncomputable section

namespace FurtherTheory

open CategoryTheory MonoidalCategory TensorCat Geometry Geometry.SimplicialComplex

universe w v u

section Contraction

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}
  {ι : Type*} {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] (k : Type w) [Field k] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (V : ι → C) (r : ι → k)

/-- The duality pairing of the spaces of two opposite germs in a ribbon category. -/
def germPairing {x y z : ι × Bool} (f : multiplicitySpace V x y z)
    (g : multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) : k :=
  letI := twistPivotal θ hθ.1
  dualityPairing k V [x, y, z] f g

open Classical in
/-- The member `i` of the basis dual to `b`, in the space of the opposite germ. -/
def dualVector {x y z : ι × Bool} {κ : Type*}
    (b : Module.Basis κ k (multiplicitySpace V x y z)) (i : κ) :
    multiplicitySpace V (negLeg z) (negLeg y) (negLeg x) :=
  if h : ∃! g, ∀ j, germPairing k hθ V (b j) g = if j = i then 1 else 0 then h.choose else 0

variable (ε : T.RegionOrientation) (F : T.GermFrame) (col : Finset E → ι)

open Classical in
/-- The vector at the germ `w x` in a state: the basis vector at the first end of an edge and the
dual one at the other end, listed as the frame lists that germ. -/
def edgeVector (s : EdgeStates k V ε F col) (w x : E) : germSpace V ε F col w x :=
  if h : T.IsSingularEdge w x ∧ F.isFirst w x then
    Module.Free.chooseBasis k (germSpace V ε F col w x) (s ⟨(w, x), h⟩)
  else if h : T.IsSingularEdge x w ∧ F.isFirst x w then
    relist k V r (germLeg ε col w x) ![F.side x w 2, F.side x w 1, F.side x w 0] (F.side w x)
      (recast V (dualVector k hθ V (Module.Free.chooseBasis k (germSpace V ε F col x w))
        (s ⟨(x, w), h⟩)))
  else 0

/-- The number at a singular vertex of valence two: the pairing of the vectors of its germs. -/
def arcValue (s : EdgeStates k V ε F col) (w : E) : k :=
  germPairing k hθ V (edgeVector k hθ V r ε F col s w (F.pairNumbering w 0))
    (recast V (edgeVector k hθ V r ε F col s w (F.pairNumbering w 1)))

/-- The number at a true vertex: the normalised 6j-symbol on the vectors of its four germs. -/
def vertexValue (s : EdgeStates k V ε F col) (w : E) : k :=
  let leg := fun p i =>
    germLeg ε col w (F.quadNumbering w p) (F.side w (F.quadNumbering w p) i)
  let vec := fun p => edgeVector k hθ V r ε F col s w (F.quadNumbering w p)
  normalisedSixJ k θ V (a := leg 0 0) (b := leg 0 1) (c := leg 0 2) (d := leg 1 1)
    (e := leg 1 2) (f := leg 2 1) (vec 0) (recast V (vec 1)) (recast V (vec 2))
    (recast V (vec 3))

/-- The contraction of the symbols of a colouring `col` of the triangles: the normalised 6j-symbols
at the true vertices and the pairings at the other singular vertices, contracted along all singular
edges by dual bases. -/
def contraction : k :=
  ∑ᶠ s : EdgeStates k V ε F col,
    (∏ᶠ w : {w : E // (T.branches w).ncard = 2}, arcValue k hθ V r ε F col s w) *
      ∏ᶠ w : {w : E // (T.branches w).ncard = 4}, vertexValue k hθ V r ε F col s w

end Contraction

section StateSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : SimplicialComplex ℝ E}

/-- The Euler characteristic of a region `Y` of a triangulated polyhedron: the alternating count of
the faces that lie in `Y`, which their barycentres tell. -/
def regionEuler (T : SimplicialComplex ℝ E) (Y : Set E) : ℤ :=
  ∑ᶠ s : {s : Finset E // s ∈ T.faces ∧ s.centroid ℝ id ∈ Y}, (-1) ^ ((s : Finset E).card + 1)

open Classical in
/-- The colour of a triangle: that of the region round its barycentre, and `a` if there is none. -/
def faceColour {ι : Type*} (φ : Regions T.space → ι) (a : ι) (t : Finset E) : ι :=
  if h : t.centroid ℝ id ∈ discPoints T.space then φ ⟨regionAt T.space (t.centroid ℝ id), _, h, rfl⟩
  else a

/-- The states of a polyhedron whose boundary is a link with the colours `b` of its components: the
colourings of the regions in which a region has the colour of each component at which it ends. -/
def linkStates {ι : Type*} (T : SimplicialComplex ℝ E)
    (b : ConnectedComponents (T.boundary 2).space → ι) : Set (Regions T.space → ι) :=
  {φ | ∀ (x : (T.boundary 2).space) (Y : Regions T.space), (x : E) ∈ closure Y.1 → φ Y = b x}

variable [DecidableEq E] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The state sum** `|X, gl|` of a shadowed polyhedron in a modular category: the sum over the
states `φ` of `∏ Y, dim (φ Y) ^ χ Y * v ^ gl Y`, with `v` the twist of `φ Y`, times the contraction
of the symbols at the vertices.  The states are the colourings of the regions `Y` by simple objects
that extend the colours `b` of the components of the link `L = ∂X`.  Each component runs as the
boundary of the region at it.

The polyhedron `X` is the space of the finite complex `T`, `ε` orients its regions and `F` numbers
the germs of its singular edges.  The regions are to be orientable, since a colour in a general
modular category need not be its own dual.  The integer `g Y` is twice the gleam of `Y`, and `r`
gives square roots of the twists, the same for dual objects, so that `v ^ gl Y` is `r (φ Y) ^ g Y`.
As usual for modular categories, the simple objects are to have no endomorphisms but the scalars.
That makes their twists scalars, and it always holds over an algebraically closed field.

Convention: special setting: orientable regions, `End S = k` for simple `S`; bare sum: powers of D, Δ left to theorems; colours b of L: unit unless given; g is twice the gleam, any integer; reversed region: dual of the chosen object; for larger `End S`, T infinite or not simple the formula is the default. In full: bare sum, any modular category: powers of D and Δ left to theorems; reversed region: dual of the object chosen in its class; r: a root; for T infinite or not simple the formula is the default.

See more: standard textbooks -/
def shadowStateSum (hC : IsModular k θ) (r : TensorCat.SimpleClass C → k)
    (ε : T.RegionOrientation) (F : T.GermFrame) (g : Regions T.space → ℤ)
    (b : ConnectedComponents (T.boundary 2).space → TensorCat.SimpleClass C :=
      haveI := hC.1.1; fun _ => TensorCat.SimpleClass.unit k C)
    (_hr : ∀ a, r a ^ 2 = twistScalar k θ a.out := by assumption)
    (_hr' : haveI := hC.1.1; ∀ a, r (TensorCat.SimpleClass.dual k a) = r a := by assumption) : k :=
  have := hC.1.1
  ∑ᶠ φ ∈ linkStates T b,
    (∏ᶠ Y, ribbonScalarDim k θ (φ Y).out ^ regionEuler T Y.1 * r (φ Y) ^ g Y) *
      contraction k hC.1.2 TensorCat.SimpleClass.out r ε F
        (faceColour φ (TensorCat.SimpleClass.unit k C))

end StateSum

end FurtherTheory
