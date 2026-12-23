/-
The splitting homomorphism of stated skein algebras and the decomposition into triangles.
-/
import Canon.Skein.StatedAlgebra
import Canon.Skein.TangleGluing
import Canon.Skein.TangleLift
import Canon.Surface.EdgeGluing
import Canon.Surface.IdealTriangulation.FaceMapFamily
import Canon.Surface.IdealTriangulation.Smooth
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Splitting stated skein algebras along cuts of the surface

When a surface `S` is cut open along an ideal arc into a surface `S₀`, the stated skein algebra
of `S` maps to that of `S₀`: the class of a stated tangle that crosses the arc vertically
transversely goes to the sum of the classes of its lifts, one for each choice of states at the
crossing points.  Cutting along all the edges of an ideal triangulation at once gives a map into
the tensor product of the stated skein algebras of the faces.

## Main definitions

* `Skein.IsSplittingHom.lifts pr T`: the lifts of the stated tangle `T` of `S` to the surface
  `S₀` that `pr : S₀ → S` glues to `S`.
* `Skein.IsTriangularDecomposition.lifts χ T`: the lifts of the stated tangle `T` of `S` to the
  pieces of the cut of `S` by the maps `χ f : S₀ → S`.
* `Skein.IsSplittingHom a b pr θ`: the surface `S` is `S₀` with its boundary edges `a` and `b`
  glued by `pr : S₀ → S`, and the algebra homomorphism `θ` from the stated skein algebra of `S`
  to that of `S₀` sends every vertically transverse stated tangle to the sum of its lifts.
* `Skein.IsCutFamily I χ`: the maps `χ f : S₀ → S` cut `S` into copies of `S₀`.
* `Skein.IsTriangularDecomposition.StateSum χ ρ`: the maps `χ f` cut `S` into copies of `S₀`,
  and the algebra homomorphism `ρ` from the stated skein algebra of `S` to the tensor power,
  indexed by `F`, of the stated skein algebra of `S₀` sends every stated tangle vertically
  transverse to all the cuts at once to the sum of the tensor products of its lifts.
* `Skein.IsTriangularDecomposition Δ τ ρ`: the algebra homomorphism `ρ` is the triangular
  decomposition for the smooth ideal triangulation `Δ` of the oriented surface `S`, with values
  in the tensor product, over the faces of `Δ`, of the stated skein algebra of the ideal
  triangle: the state sum for the cut of `S` into the faces of `Δ`.
-/

open scoped Manifold ContDiff TensorProduct

universe u

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S S₀ : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [TopologicalSpace S₀] [ChartedSpace H S₀] [IsManifold I ∞ S₀]
  {o : Manifold.Orientation I S} {o₀ : Manifold.Orientation I S₀}
  {R : Type*} [CommRing R] {r : Rˣ}

/-- The *lifts* of a stated tangle `T` of the surface `S` to the surface `S₀`, for the projection
`pr : S₀ → S` that glues two boundary edges of `S₀`: the stated tangles `T₀` of `S₀` whose band
set is the preimage of that of `T` under `(z, h) ↦ (pr z, h)`, whose ends over the boundary of
`S` keep their states, and in which two ends glued by `pr` have the same state.  These are the
lifts along the single map `pr` (`Skein.StatedTangle.IsFaceLift`).  When `T` is vertically
transverse to the arc along which `S₀` is glued, its lifts correspond to the choices of a state
at each point where `T` crosses the arc. -/
def IsSplittingHom.lifts (pr : S₀ → S) (T : StatedSurfaceTangle I S) :
    Set (StatedSurfaceTangle I S₀) :=
  {T₀ | StatedTangle.IsFaceLift (fun _ : Unit => pr) T fun _ => T₀}

/-- The homomorphism of algebras `θ` from the stated skein algebra of `S` to the stated skein
algebra of `S₀` is the *splitting homomorphism* of the cut of `S` into `S₀`.  That is:

* the oriented surface `S` is obtained from the oriented surface `S₀` by gluing its boundary
  edges `a` and `b` to each other, with the projection `pr : S₀ → S` (`Surface.IsEdgeGluing`);
  so `S₀` is `S` cut open along the arc `c = pr '' a = pr '' b`;
* for every stated tangle `T` of `S` that is vertically transverse to `c`
  (`Skein.StatedTangle.IsVerticallyTransverse`), the image under `θ` of the class of `T` is
  the sum of the classes of the lifts of `T` (`Skein.IsSplittingHom.lifts`).

A lift of `T` is a stated tangle `T₀` of `S₀` whose band set is the preimage of that of `T` under
`(z, h) ↦ (pr z, h)`, whose ends over the boundary of `S` keep their states, and in which two
ends glued by `pr`, one over `a` and one over `b`, have the same state; the lifts of `T`
correspond to the choices of a state at each point where `T` crosses `c × ℝ`.

See more: le-triangular p.13
See more: costantino-le-stated-skein p.17
See more: le-triangular p.2
Convention: the cut surface and the surface with the arc are both given, related by the projection; the sum is finite, a tangle having finitely many lifts, and is written as a sum over all stated tangles of the cut surface restricted to the lifts, which would be zero for infinitely many lifts. -/
def IsSplittingHom (a b : Set S₀) (pr : S₀ → S)
    (θ : StatedSkein o R r →ₐ[R] StatedSkein o₀ R r) : Prop :=
  Surface.IsEdgeGluing o₀ o a b pr ∧
  ∀ T : StatedSurfaceTangle I S, T.IsVerticallyTransverse (pr '' a) →
    θ (StatedSkein.mk o R r T) =
      ∑ᶠ T₀ ∈ IsSplittingHom.lifts pr T, StatedSkein.mk o₀ R r T₀

variable (I) in
/-- The maps `χ f : S₀ → S` *cut the surface `S` into copies of `S₀`*, one for each `f`: taken
together they form a quotient map from the disjoint union of the copies onto `S`, and two
different points of the copies have the same image only if both are boundary points.  So `S` is
obtained from the copies of `S₀` by gluing them along their boundaries. -/
def IsCutFamily {F : Type*} (χ : F → S₀ → S) : Prop :=
  Topology.IsQuotientMap (Sigma.uncurry χ) ∧
  ∀ f g x y, χ f x = χ g y → (f = g ∧ x = y) ∨ (x ∈ I.boundary S₀ ∧ y ∈ I.boundary S₀)

/-- The *lifts* of a stated tangle `T` of the surface `S` to the pieces of a cut of `S` into
copies of `S₀` by the maps `χ f : S₀ → S`: the families of stated tangles `T₀ f` of `S₀`, one for
each piece, such that the band set of each `T₀ f` is the preimage of that of `T` under
`(z, h) ↦ (χ f z, h)`, the ends over the boundary of `S` keep their states, and two ends of the
pieces that are glued to each other in `S` have the same state
(`Skein.StatedTangle.IsFaceLift`).  When `T` is vertically transverse to all the cuts at once,
its lifts correspond to the choices of a state at each point where `T` crosses a cut. -/
def IsTriangularDecomposition.lifts {F : Type*} (χ : F → S₀ → S) (T : StatedSurfaceTangle I S) :
    Set (F → StatedSurfaceTangle I S₀) :=
  {T₀ | StatedTangle.IsFaceLift (j := χ) T T₀}

/-- The *state sum* of a homomorphism of algebras `ρ` from the stated skein algebra of `S` to
the tensor product over `R`, indexed by `f : F`, of copies of the stated skein algebra of `S₀`,
for the cut of `S` into copies of `S₀` by the maps `χ f : S₀ → S`.  That is:

* the maps `χ f` cut `S` into copies of `S₀`, only boundary points being identified
  (`Skein.IsCutFamily`);
* for every stated tangle `T` of `S` that is vertically transverse to all the cuts at once
  (`Skein.StatedTangle.IsJointlyVerticallyTransverse`), the cuts being the images under `χ f` of
  the boundary edges of `S₀` that do not go to the boundary of `S`, the image under `ρ` of the
  class of `T` is the sum, over all lifts `T₀` of `T` to the pieces
  (`Skein.IsTriangularDecomposition.lifts`), of the tensor product of the classes of the pieces
  `T₀ f`.

Transversality to all the cuts at once asks for one parametrisation of `T` by bands which is
vertical, and run through upwards, at all the cuts, the heights being distinct cut by cut: the
framing of the tangle is vertical at every cut.  The lifts of `T` correspond to the choices of a
state at each point where `T` crosses a cut.  The sum over the lifts is a `finsum` over all
families of tangles, and is zero if infinitely many of them are lifts. -/
def IsTriangularDecomposition.StateSum {F : Type*} (χ : F → S₀ → S)
    (ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o₀ R r) : Prop :=
  IsCutFamily I χ ∧
  ∀ T : StatedSurfaceTangle I S,
    T.IsJointlyVerticallyTransverse
      (fun e : {e : F × S₀ // e.2 ∈ I.boundary S₀ ∧ χ e.1 e.2 ∉ I.boundary S} =>
        χ e.1.1 '' connectedComponentIn (I.boundary S₀) e.1.2) →
    ρ (StatedSkein.mk o R r T) =
      ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ T,
        PiTensorProduct.tprod R fun f => StatedSkein.mk o₀ R r (T₀ f)

/-- The homomorphism of algebras `ρ` is the *triangular decomposition* of the stated skein
algebra of `S` for the ideal triangulation `Δ` of `S`.  Here `S₀` is an ideal triangle, a
surface with an ideal triangulation `τ` that has one face and three edges, and `ρ` goes from the
stated skein algebra of `S` to the tensor product over `R`, indexed by the faces of `Δ`, of
copies of the stated skein algebra of `S₀`.  The conditions are:

* the triangulations `Δ` of `S` and `τ` of `S₀` are smooth and compatible with the orientations
  of the two surfaces: their faces are smoothly immersed triangles whose sides follow each other
  counterclockwise (`Surface.IdealTriangulation.IsSmooth`);
* for the characteristic maps `χ f : S₀ → S` of the faces of `Δ`, read on the triangle
  (`Surface.IdealTriangulation.IsFaceMapFamily`), which cut `S` along the edges of `Δ`, and for
  every stated tangle `T` of `S` that is vertically transverse to all the edges along which the
  faces are glued at once, with one parametrisation by bands
  (`Skein.StatedTangle.IsJointlyVerticallyTransverse`), the image under `ρ` of the class of `T`
  is the sum, over all lifts `T₀` of `T` to the faces, of the tensor product over the faces of
  the classes of the pieces `T₀ f` (`Skein.IsTriangularDecomposition.StateSum`).

The lifts of `T` correspond to the choices of a state at each point where `T` crosses an edge.

See more: le-triangular p.16
See more: le-triangular p.13
See more: korinman-stated-skein-survey p.20
Convention: every face is read on one copy of the ideal triangle, so the tensor product over the faces is a tensor power; the map is fixed by its state sum on the tangles transverse to the edges; the sum over the lifts is a `finsum` over all families of tangles, zero if infinitely many. -/
def IsTriangularDecomposition {F E' : Type*} (Δ : Surface.IdealTriangulation S F E')
    (τ : Surface.IdealTriangulation S₀ Unit (Fin 3))
    (ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o₀ R r) : Prop :=
  Δ.IsSmooth I o ∧ τ.IsSmooth I o₀ ∧
    ∃ χ : F → S₀ → S, Δ.IsFaceMapFamily τ χ ∧ IsTriangularDecomposition.StateSum χ ρ

end Skein
