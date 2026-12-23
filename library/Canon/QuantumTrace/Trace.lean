/-
The quantum trace of Bonahon and Wong, characterised by its state sum property and by its values
on the arcs of an ideal triangle.
-/
import Canon.Skein.TangleAlgebra
import Canon.Skein.VerticalArc
import Canon.Skein.TangleGluing
import Canon.QuantumTrace.GluingHom
import Canon.Surface.IdealTriangulation.Smooth

/-!
# The quantum trace of Bonahon and Wong

For a unit `w` of the ground ring (the `ω` of Bonahon and Wong) and `A = w⁻²`, the quantum trace
attaches to every oriented punctured surface `S` with an ideal triangulation `lam` an algebra
homomorphism from the skein algebra of stated tangles of `S` at `A` to the balanced
Chekhov–Fock algebra of `lam` at `w`.  Bonahon and Wong characterise the family of all these
homomorphisms by two properties:

* the *State Sum Property*: when a triangulated surface is cut along an edge, the trace of a
  skein is the sum of the traces of the pieces, over all the states of the pieces that are
  compatible with each other and with the state of the skein;
* the *Elementary Cases*: the values on a vertical arc in an ideal triangle, which either turns
  around a corner of the triangle or comes back to the side from which it started.

This file states the two properties for an arbitrary family of homomorphisms.

## Main definitions

* `Skein.IsQuantumTrace.returnValue w ε₁ ε₂` and
  `Skein.IsQuantumTrace.cornerValue w side f k ε₁ ε₂`: the values of the Elementary Cases.
* `Skein.IsQuantumTrace.IsElementaryValue w lam f K x`: the Elementary Cases prescribe the value
  `x` for the stated tangle `K` of the ideal triangle.
* `Skein.IsQuantumTrace.stateSum j₁ j₂ f₁ f₂ K` and `Skein.IsQuantumTrace.selfStateSum j f K`:
  the sums of the State Sum Property, over the stated tangles of the pieces that glue to `K`.
* `Skein.IsQuantumTrace w Tr`: the family `Tr` has the State Sum Property and takes the
  prescribed values in the Elementary Cases.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite

noncomputable section

universe u v t

namespace Skein

namespace IsQuantumTrace

/-- The scalar that the Elementary Cases attach to a vertical arc of an ideal triangle with both
end points on the same side, when the end point with state `ε₁` is the higher one and comes
first along the boundary orientation of the side, and the other end point has state `ε₂`:
`0` if `ε₁ = ε₂`, `-w⁻⁵` if `(ε₁, ε₂) = (+, -)` and `w⁻¹` if `(ε₁, ε₂) = (-, +)`. -/
def returnValue {R : Type*} [CommRing R] (w : Rˣ) (ε₁ ε₂ : ℤˣ) : R :=
  if ε₁ = ε₂ then 0 else if ε₁ = 1 then -((w⁻¹ ^ 5 : Rˣ) : R) else ((w⁻¹ : Rˣ) : R)

open Classical in
/-- The element of the Chekhov–Fock algebra that the Elementary Cases attach to a vertical arc
of an ideal triangle going from the side `k + 1` of the face `f`, where its state is `ε₁`, to
the side `k`, where its state is `ε₂`: it is `0` if `(ε₁, ε₂) = (-, +)`, and otherwise the Weyl
ordered monomial whose exponent is `ε₁` at the edge of the side `k + 1` and `ε₂` at the edge of
the side `k`.  The states are used as the exponents `1` and `-1`. -/
def cornerValue {F : Type*} {E : Type*} [Fintype F] {R : Type*} [CommRing R] (w : Rˣ)
    (side : F → Fin 3 → E) (f : F) (k : Fin 3) (ε₁ ε₂ : ℤˣ) : ChekhovFock R w side :=
  if ε₁ = -1 ∧ ε₂ = 1 then 0
  else ChekhovFock.monomial w side
    (Pi.single (side f (k + 1)) (ε₁ : ℤ) + Pi.single (side f k) (ε₂ : ℤ))

/-- The Elementary Cases prescribe the value `x` for the stated tangle `K` in the ideal triangle
with face `f`: the tangle `K` is a vertical arc, running from an end point `p₁` with state `ε₁`
to an end point `p₂` with state `ε₂`, and for some `k`

* either `p₁` lies over the side `k + 1` of the face and `p₂` over the side `k`, and `x` is
  `cornerValue w lam.side f k ε₁ ε₂`;
* or both end points lie over the side `k`, the end point `p₁` is higher than `p₂` and comes
  before it when the side is run through in the counterclockwise direction, which is its
  direction as a part of the oriented boundary, and `x` is the scalar `returnValue w ε₁ ε₂`.

The sides `0, 1, 2` of the face follow each other counterclockwise, so in the first case the
arc turns around the vertex `k + 1` and one meets its two sides clockwise in the order
`k + 1`, `k`. -/
def IsElementaryValue {F : Type*} {E : Type*} [Fintype F] {R : Type*} [CommRing R]
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (w : Rˣ) (lam : Surface.IdealTriangulation S F E) (f : F)
    (K : StatedSurfaceTangle (𝓡∂ 2) S) (x : ChekhovFock R w lam.side) : Prop :=
  ∃ (p₁ p₂ : S × ℝ) (ε₁ ε₂ : ℤˣ) (k : Fin 3), K.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧
    ((p₁.1 ∈ lam.edgeSet (lam.side f (k + 1)) ∧ p₂.1 ∈ lam.edgeSet (lam.side f k) ∧
        x = cornerValue w lam.side f k ε₁ ε₂) ∨
      (p₂.2 < p₁.2 ∧
        (∃ t₁ t₂ : ℝ, lam.IsSidePoint f k t₁ p₁.1 ∧ lam.IsSidePoint f k t₂ p₂.1 ∧ t₁ < t₂) ∧
        x = algebraMap R (ChekhovFock R w lam.side) (returnValue w ε₁ ε₂)))

section StateSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S₁ S₂ S : Type u} [TopologicalSpace S₁] [ChartedSpace H S₁]
  [IsManifold I ∞ S₁] [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂]
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] (j₁ : S₁ → S) (j₂ : S₂ → S)

/-- The state sum of the State Sum Property for two surfaces glued by the maps `j₁` and `j₂`:
the sum of the tensors `f₁ K₁ ⊗ f₂ K₂` over all pairs `(K₁, K₂)` of stated tangles of the two
surfaces that glue to the stated tangle `K` of the glued surface.  These pairs are the two
pieces of `K` with all the states that are compatible with each other and with the state of
`K`; they are finitely many when the labels are. -/
def stateSum {R : Type*} [CommRing R] {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] (f₁ : StatedSurfaceTangle I S₁ → M₁)
    (f₂ : StatedSurfaceTangle I S₂ → M₂) (K : StatedSurfaceTangle I S) : M₁ ⊗[R] M₂ :=
  ∑ᶠ (q : StatedSurfaceTangle I S₁ × StatedSurfaceTangle I S₂)
    (_ : StatedTangle.IsGluing j₁ j₂ K q.1 q.2), f₁ q.1 ⊗ₜ[R] f₂ q.2

/-- The state sum of the State Sum Property for a surface glued to itself by the map `j₁`: the
sum of the `f K₁` over all stated tangles `K₁` of the surface that glue to the stated tangle `K`
of the glued surface.  These are the tangle above `K` with all the states that are compatible
with the state of `K` and agree at the ends that are glued to each other. -/
def selfStateSum {M : Type*} [AddCommMonoid M] (f : StatedSurfaceTangle I S₁ → M)
    (K : StatedSurfaceTangle I S) : M :=
  ∑ᶠ (q : StatedSurfaceTangle I S₁) (_ : StatedTangle.IsSelfGluing j₁ K q), f q

end StateSum

end IsQuantumTrace

/-- The family `Tr` of algebra homomorphisms, one from the skein algebra at `A = w⁻²` of the stated
tangles of each smooth oriented surface with a smooth ideal triangulation `lam` to the balanced
Chekhov–Fock algebra of `lam` at the unit `w`, is a *quantum trace* in the sense of Bonahon and
Wong.  The surfaces of the family need not be connected.

**State Sum Property.**  If `(S, lam)` is glued from `(S₁, lam₁)` and `(S₂, lam₂)` along a
boundary edge of each, and the stated tangle `K` of `S` from stated tangles of the pieces, then
`G.chekhovFockHom w` sends `Tr [K]` to the sum of the `Tr [K₁'] ⊗ Tr [K₂']` over the pairs
`(K₁', K₂')` that glue to `K`, in the tensor product of the Chekhov–Fock algebras of `lam₁`
and `lam₂`.  Likewise, through `G.balancedHom w`, when two boundary edges of a surface are
glued.

**Elementary Cases.**  In a triangle, an arc from a side (state `ε₁`) to the side that follows
it clockwise (state `ε₂`) has value `0` if `(ε₁, ε₂) = (-, +)`, else the Weyl ordered monomial
`[Z₁ ^ ε₁ Z₂ ^ ε₂]`; an arc with both ends on one side, the end of state `ε₁` higher and first
along the boundary orientation, has value `0` if `ε₁ = ε₂`, `-w⁻⁵` if `(+, -)`, `w⁻¹` if
`(-, +)`.

See more: bonahon-wong-quantum-traces p.14
See more: bonahon-wong-representations-I p.16
See more: bonahon-wong-representations-I p.17
Convention: maps on the opposite algebra: the first factor of a product is below for Bonahon–Wong, above in `Skein.CoarseStatedSkein`; surfaces need not be connected (the sources' are); gluing maps smooth, orientation preserving; a state sum is a `finsum` over finitely many tangles, default `0` never reached. -/
def IsQuantumTrace {R : Type*} [CommRing R] (w : Rˣ)
    (Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
      (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
      lam.IsSmooth (𝓡∂ 2) o →
        ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R]
          ↥(ChekhovFock.balanced w lam.side))) : Prop :=
  (∀ (S₁ S₂ S : Type u) [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
      [IsManifold (𝓡∂ 2) ∞ S₁]
      [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
      [IsManifold (𝓡∂ 2) ∞ S₂]
      [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S]
      (o₁ : Manifold.Orientation (𝓡∂ 2) S₁) (o₂ : Manifold.Orientation (𝓡∂ 2) S₂)
      (o : Manifold.Orientation (𝓡∂ 2) S) (F₁ F₂ F : Type v) (E₁ E₂ E : Type t)
      [Fintype F₁] [Fintype F₂] [Fintype F]
      (lam₁ : Surface.IdealTriangulation S₁ F₁ E₁) (lam₂ : Surface.IdealTriangulation S₂ F₂ E₂)
      (lam : Surface.IdealTriangulation S F E) (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁)
      (h₂ : lam₂.IsSmooth (𝓡∂ 2) o₂) (h : lam.IsSmooth (𝓡∂ 2) o)
      (G : Surface.IdealTriangulation.Gluing lam₁ lam₂ lam),
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₁ → o₁.Preserves o G.map₁ →
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₂ → o₂.Preserves o G.map₂ →
      ∀ (K : StatedSurfaceTangle (𝓡∂ 2) S)
        (K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁)
        (K₂ : StatedSurfaceTangle (𝓡∂ 2) S₂),
        StatedTangle.IsGluing G.map₁ G.map₂ K K₁ K₂ →
        G.chekhovFockHom w
            (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) =
          IsQuantumTrace.stateSum G.map₁ G.map₂
            (fun L₁ => (Tr S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ R _ L₁)) :
              ChekhovFock R w lam₁.side))
            (fun L₂ => (Tr S₂ o₂ F₂ E₂ lam₂ h₂ (op (CoarseStatedSkein.mk o₂ R _ L₂)) :
              ChekhovFock R w lam₂.side)) K) ∧
  (∀ (S₁ S : Type u) [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
      [IsManifold (𝓡∂ 2) ∞ S₁]
      [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S]
      (o₁ : Manifold.Orientation (𝓡∂ 2) S₁) (o : Manifold.Orientation (𝓡∂ 2) S)
      (F₁ F : Type v) (E₁ E : Type t) [Fintype F₁] [Fintype F]
      (lam₁ : Surface.IdealTriangulation S₁ F₁ E₁) (lam : Surface.IdealTriangulation S F E)
      (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁) (h : lam.IsSmooth (𝓡∂ 2) o)
      (G : Surface.IdealTriangulation.SelfGluing lam₁ lam),
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map → o₁.Preserves o G.map →
      ∀ (K : StatedSurfaceTangle (𝓡∂ 2) S)
        (K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁),
        StatedTangle.IsSelfGluing G.map K K₁ →
        G.balancedHom w (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K))) =
          IsQuantumTrace.selfStateSum G.map
            (fun L₁ => Tr S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ R _ L₁))) K) ∧
  ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] [Subsingleton F]
    (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o) (f : F),
    Function.Injective (lam.side f) →
    ∀ (K : StatedSurfaceTangle (𝓡∂ 2) S) (x : ChekhovFock R w lam.side),
      IsQuantumTrace.IsElementaryValue w lam f K x →
      (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) = x

end Skein
