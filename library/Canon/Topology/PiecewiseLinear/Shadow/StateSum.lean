/-
Shadow state sums of a ribbon category.
-/
import Canon.TensorCat.Modular
import Canon.TensorCat.Ribbon
import Canon.TensorCat.Shadow.TetrahedralSymbol
import Canon.Topology.PiecewiseLinear.Shadow.Gleam
import Canon.Topology.PiecewiseLinear.Shadow.GermFrame
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Turaev's shadow state sum

The state sum is that of a closed shadowed polyhedron: no link is marked on it, so no colour is
prescribed and every colouring of the regions is summed over.  A colouring gives each oriented
region a colour, the dual one for the opposite orientation; with all regions oriented it is a
colour for each region.  Colourings that are not admissible along some edge contribute `0`, their
multiplicity space being zero.  At a true vertex the four germs carry the normalised 6j-symbol,
and along every singular edge of the triangulation the two germs are contracted by dual bases of
the pairing.  A singular vertex of valence two carries the pairing itself, so that the edges of
the triangulation along one arc act as one arc, and a circle gives the trace of the permutation
of its three legs, the dimension of the multiplicity space when that is trivial.

## Main definitions

* `Geometry.SimplicialComplex.eulerChar`: the Euler characteristic.
* `Geometry.SimplicialComplex.vertexEdgeFactor`: the contraction of the symbols of a colouring.
* `Geometry.SimplicialComplex.shadowStateSum`: the sum over colourings.
* `Geometry.SimplicialComplex.IsShadowStateSum`: the values `|X, gl|` for a closed simple
  polyhedron flatly embedded in an oriented 4-manifold, in a ribbon category.
-/

noncomputable section

namespace Geometry.SimplicialComplex

open CategoryTheory MonoidalCategory TensorCat Set

universe w v u

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The Euler characteristic of a finite complex, the alternating count of its faces.

Convention: `0` when the faces are infinitely many in the sense of `finsum`.

See more: standard textbooks -/
def eulerChar (K : SimplicialComplex ℝ E) : ℤ :=
  ∑ᶠ s : K.faces, (-1) ^ ((s : Finset E).card + 1)

/-- The regions of a simple polyhedron, by their point sets. -/
abbrev Regions {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Set E) : Type _ :=
  {D : Set E // ∃ x ∈ discPoints X, D = regionAt X x}

variable [DecidableEq E] {T : SimplicialComplex ℝ E} {ι : Type*}

/-- The leg at a germ `w x` that lies in the triangle `w x y`: its colour, pointing forwards when
the orientation of the region is that of `w, x, y`. -/
def germLeg (ε : T.RegionOrientation) (col : Finset E → ι) (w x y : E) : ι × Bool :=
  (col {w, x, y}, decide (ε.toFun ![w, x, y] = 1))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

open Classical in
/-- A vector moved to equal legs, and `0` if they differ. -/
def recast [Preadditive C] (V : ι → C) {x y z x' y' z' : ι × Bool}
    (f : multiplicitySpace V x y z) : multiplicitySpace V x' y' z' :=
  if h : x = x' ∧ y = y' ∧ z = z' then f ≫ eqToHom (by rw [h.1, h.2.1, h.2.2]) else 0

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

open Classical in
/-- A vector listed along the third vertices `p` moved to the listing `q` of the same three
points by the normalised permutation of its legs. -/
def relist (V : ι → C) (r : ι → k) (leg : E → ι × Bool) (p q : Fin 3 → E)
    (f : multiplicitySpace V (leg (p 0)) (leg (p 1)) (leg (p 2))) :
    multiplicitySpace V (leg (q 0)) (leg (q 1)) (leg (q 2)) :=
  if q = p then recast V f
  else if q = ![p 1, p 0, p 2] then recast V (swapFirst k V r f)
  else if q = ![p 0, p 2, p 1] then recast V (swapLast k V r f)
  else if q = ![p 1, p 2, p 0] then recast V (swapLast k V r (swapFirst k V r f))
  else if q = ![p 2, p 0, p 1] then recast V (swapFirst k V r (swapLast k V r f))
  else recast V (swapFirst k V r (swapLast k V r (swapFirst k V r f)))

/-- The multiplicity space of the germ `w x` in a frame. -/
abbrev germSpace (V : ι → C) (ε : T.RegionOrientation) (F : T.GermFrame) (col : Finset E → ι)
    (w x : E) : Type v :=
  multiplicitySpace V (germLeg ε col w x (F.side w x 0)) (germLeg ε col w x (F.side w x 1))
    (germLeg ε col w x (F.side w x 2))

open Classical in
/-- The vector dual to the member `i` of a basis of the space of a germ, for the pairing with the
opposite germ. -/
def dualGermVector (θ : 𝟭 C ≅ 𝟭 C) (V : ι → C) {x y z : ι × Bool} {κ : Type*}
    (b : Module.Basis κ k (multiplicitySpace V x y z)) (i : κ) :
    multiplicitySpace V (negLeg z) (negLeg y) (negLeg x) :=
  if h : ∃! g, ∀ j, multiplicityPairing k θ V (b j) g = if j = i then 1 else 0 then h.choose
  else 0

/-- The singular edges of a frame, each by its first and second end. -/
abbrev FirstEnds (F : T.GermFrame) : Type _ :=
  {e : E × E // T.IsSingularEdge e.1 e.2 ∧ F.isFirst e.1 e.2}

/-- A choice, for each singular edge, of a member of a basis of the space of its first germ. -/
abbrev EdgeStates (V : ι → C) (ε : T.RegionOrientation) (F : T.GermFrame)
    (col : Finset E → ι) : Type _ :=
  ∀ e : FirstEnds F, Module.Free.ChooseBasisIndex k (germSpace V ε F col e.1.1 e.1.2)

open Classical in
/-- The vector at the germ `w x` in a state: the basis vector at the first end of an edge, and at
the second end the dual vector of it, listed as the frame lists that germ. -/
def germVector (θ : 𝟭 C ≅ 𝟭 C) (V : ι → C) (r : ι → k) (ε : T.RegionOrientation)
    (F : T.GermFrame) (col : Finset E → ι) (s : EdgeStates k V ε F col) (w x : E) :
    germSpace V ε F col w x :=
  if h : T.IsSingularEdge w x ∧ F.isFirst w x then
    Module.Free.chooseBasis k (germSpace V ε F col w x) (s ⟨(w, x), h⟩)
  else if h : T.IsSingularEdge x w ∧ F.isFirst x w then
    relist k V r (germLeg ε col w x) ![F.side x w 2, F.side x w 1, F.side x w 0] (F.side w x)
      (recast V (dualGermVector k θ V (Module.Free.chooseBasis k (germSpace V ε F col x w))
        (s ⟨(x, w), h⟩)))
  else 0

/-- The number at a singular vertex of valence two: the pairing of its two germs. -/
def pairValue (θ : 𝟭 C ≅ 𝟭 C) (V : ι → C) (r : ι → k) (ε : T.RegionOrientation)
    (F : T.GermFrame) (col : Finset E → ι) (s : EdgeStates k V ε F col) (w : E) : k :=
  multiplicityPairing k θ V (germVector k θ V r ε F col s w (F.pairNumbering w 0))
    (recast V (germVector k θ V r ε F col s w (F.pairNumbering w 1)))

/-- The number at a true vertex: the normalised 6j-symbol on its four germs. -/
def quadValue (θ : 𝟭 C ≅ 𝟭 C) (V : ι → C) (r : ι → k) (ε : T.RegionOrientation)
    (F : T.GermFrame) (col : Finset E → ι) (s : EdgeStates k V ε F col) (w : E) : k :=
  let leg := fun p i =>
    germLeg ε col w (F.quadNumbering w p) (F.side w (F.quadNumbering w p) i)
  let vec := fun p => germVector k θ V r ε F col s w (F.quadNumbering w p)
  normalisedSixJ k θ V (a := leg 0 0) (b := leg 0 1) (c := leg 0 2) (d := leg 1 1)
    (e := leg 1 2) (f := leg 2 1) (vec 0) (recast V (vec 1)) (recast V (vec 2))
    (recast V (vec 3))

/-- The vertex-and-edge factor of a colouring: the normalised 6j-symbols at the true vertices and
the pairings at the other singular vertices, contracted along all singular edges.

Convention: `r` gives the square roots of the twists used to relist germs; bases are chosen, the contraction does not depend on them when the pairings are perfect, as in a ribbon fusion category. -/
def vertexEdgeFactor (θ : 𝟭 C ≅ 𝟭 C) (V : ι → C) (r : ι → k) (ε : T.RegionOrientation)
    (F : T.GermFrame) (col : Finset E → ι) : k :=
  ∑ᶠ s : EdgeStates k V ε F col,
    (∏ᶠ w : {w : E // (T.branches w).ncard = 2}, pairValue k θ V r ε F col s w) *
      ∏ᶠ w : {w : E // (T.branches w).ncard = 4}, quadValue k θ V r ε F col s w

/-- The state sum of a closed shadowed polyhedron, `∑_φ ∏_Y dim (V φY) ^ χ Y * r φY ^ g Y`
times the vertex-and-edge factor, over the colourings `φ` of the regions `Y`, for their chosen
orientations; `region` gives the region of a triangle and `g Y` is twice the gleam of `Y`, so that
`r ^ g` is the twist to the gleam.  There is no link on the polyhedron, so no colour is fixed.

Convention: bare sum, powers of D, Δ left to theorems; the case L = ∅ of links in ∂W: X closed, no boundary colours; meant for ribbon fusion, twist `θ`, `V` simples, `r ^ 2` twists, `R` regions, `χ` Euler numbers, `g` twice gleams, as `IsShadowStateSum` asks; else formula is default.

See more: standard textbooks -/
def shadowStateSum (θ : 𝟭 C ≅ 𝟭 C) (V : ι → C) (r : ι → k) (ε : T.RegionOrientation)
    (F : T.GermFrame) {R : Type*} (region : Finset E → R) (χ g : R → ℤ) : k :=
  ∑ᶠ φ : R → ι,
    (∏ᶠ Y : R, ribbonScalarDim k θ (V (φ Y)) ^ χ Y * r (φ Y) ^ g Y) *
      vertexEdgeFactor k θ V r ε F (φ ∘ region)

/-- The integer `g` is twice the gleam `gl`: it counts half turns, so that `r ^ g` is the power
`v ^ gl` of the twist `v = r ^ 2`. -/
def IsHalfTurnCount (gl : ℝ) (g : ℤ) : Prop :=
  (g : ℝ) = 2 * gl

section Shadow

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]

/-- The family `V` is a set of representatives of the simple objects: finitely many simple
objects such that every simple object is isomorphic to exactly one of them. -/
def IsColourFamily (V : ι → C) : Prop :=
  Finite ι ∧ (∀ i, Simple (V i)) ∧ ∀ S : C, Simple S → ∃! i, Nonempty (S ≅ V i)

/-- The scalar `z` is the sum over colourings for some finite triangulation of `X`, orientations
of its regions and frame of its germs, for the gleams that line fields normal to the regions give,
and for a map that sends each triangle to the region of its barycentre; the exponent `χ Y` of a
region is the Euler characteristic of the region cut open and `v ^ gl` is read as `r ^ (2 gl)`.
No condition is put here on `X` and the category. -/
def HasRegionSum (θ : 𝟭 C ≅ 𝟭 C) (V : ι → C) (r : ι → k) {W : SimplicialComplex ℝ F}
    (ω : W.Orientation 4) (X : Set F) (z : k) : Prop :=
  ∃ (T : SimplicialComplex ℝ F) (ε : T.RegionOrientation) (G : T.GermFrame)
    (L : ∀ Y : Regions X, RegionLineField ω X Y.1) (g : Regions X → ℤ)
    (region : Finset F → Regions X),
    T.faces.Finite ∧ T.space = X ∧
      (∀ t ∈ T.faces, t.card = 3 →
        ((region t).1 = regionAt X ((3 : ℝ)⁻¹ • ∑ y ∈ t, y))) ∧
      (∀ Y, IsHalfTurnCount (L Y).gleam (g Y)) ∧
      z = shadowStateSum k θ V r ε G region (fun Y => (L Y).surface.eulerChar) g

/-- The scalar `z` is a state sum `|X, gl|`: the colours `V` are representatives of the finitely
many simple objects, each class once, `θ` is a ribbon structure, `r` picks square roots of
the twists of the colours, the same for dual colours, `X` is a simple polyhedron without boundary
flatly embedded in the oriented 4-manifold `W`, so that its regions have gleams, and `z` is the
sum over colourings that a triangulation, orientations of the regions and line fields give.  This
is the sum for a shadow of a manifold whose boundary carries no link.

Convention: bare sum, powers of D, Δ left to theorems; case L = ∅: no link colours; shadow = closed simple polyhedron flat in W, collapse not needed; ribbon, modular not needed; none unless regions orientable, 2 gl integers; choice independence left to theorems; other X none; unit r: ±1.

See more: standard textbooks -/
def IsShadowStateSum (θ : 𝟭 C ≅ 𝟭 C) (V : ι → C) (r : ι → k) {W : SimplicialComplex ℝ F}
    (ω : W.Orientation 4) (X : Set F) (z : k) : Prop :=
  IsColourFamily V ∧ IsRibbon θ ∧ (∀ i, r i ^ 2 = twistScalar k θ (V i)) ∧
    (∀ i j, Nonempty (V j ≅ ((V i)ᘁ : C)) → r j = r i) ∧
      IsFlatSimpleSubpolyhedron X W.space ∧ HasRegionSum k θ V r ω X z

end Shadow

end Geometry.SimplicialComplex
