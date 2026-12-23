/-
The State Sum Property and the Elementary Cases of a family of homomorphisms from the skein
algebras of stated tangles of triangulated surfaces to their balanced Chekhov–Fock algebras.
-/
import Canon.QuantumTrace.Trace
import Mathlib.Analysis.Complex.Basic

/-!
# The State Sum Property and the Elementary Cases

Fix a nonzero complex number `w`, the `ω` of Bonahon and Wong, and put `A = w⁻²`.  A family of
traces attaches to every oriented surface `S` with an ideal triangulation `lam` a homomorphism
of algebras from the opposite of the skein algebra of stated tangles of `S` at `A` to the
balanced Chekhov–Fock algebra of `lam` at `w`.  Bonahon and Wong single out their quantum trace
among such families by two properties.

* The *State Sum Property* says how the family behaves when a triangulated surface is cut along
  an edge: the tangle is cut into pieces, the two new ends of each strand that was cut may carry
  either state, as long as it is the same on both, and the trace of the tangle is the sum of the
  traces of the pieces over all these states.
* The *Elementary Cases* give the trace of an arc without twists in a triangle: an arc around a
  corner, and an arc that comes back to the side from which it started.

`Skein.IsQuantumTrace` (`Canon.QuantumTrace.Trace`) states both over any commutative ring, in one
definition, with the values of the arcs around a corner as Weyl ordered monomials.  Here they
are two properties of a family over the complex numbers, with the values written in the
generators of the two sides of the corner, and the notion of a family with both.

## Main definitions

* `Skein.HasStateSumAndElementaryCases.returnArcValue w ε₁ ε₂` and
  `Skein.HasStateSumAndElementaryCases.cornerArcValue w side f k ε₁ ε₂`: the values of the
  Elementary Cases, a complex number and an element `w ^ (-ε₁ ε₂) Z₁ ^ ε₁ Z₂ ^ ε₂`.
* `Skein.HasStateSumAndElementaryCases.IsElementaryCase w lam f K x`: the stated tangle `K` of
  the triangle is one of the arcs of the Elementary Cases, and `x` is its value.
* `Skein.HasStateSumAndElementaryCases.StateSumProperty w Tr`: the family `Tr` has the State Sum
  Property, for surfaces glued along a boundary edge of each and for a surface with two of its
  boundary edges glued.
* `Skein.HasStateSumAndElementaryCases.ElementaryCases w Tr`: the family `Tr` takes the values
  of the Elementary Cases.
* `Skein.HasStateSumAndElementaryCases w Tr`: the family `Tr` has both properties.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite

noncomputable section

universe u v t

namespace Skein

namespace HasStateSumAndElementaryCases

/-- The complex number that the Elementary Cases attach to a vertical arc of a triangle with
both ends on one side, when the end with state `ε₁` is the higher one and comes first along the
boundary orientation of the side, and the other end has state `ε₂`: it is `0` if `ε₁ = ε₂`,
`-w⁻⁵` if `(ε₁, ε₂) = (+, -)` and `w⁻¹` if `(ε₁, ε₂) = (-, +)`. -/
def returnArcValue (w : ℂˣ) (ε₁ ε₂ : ℤˣ) : ℂ :=
  if ε₁ = ε₂ then 0 else if ε₁ = 1 then -(w : ℂ)⁻¹ ^ 5 else (w : ℂ)⁻¹

open Classical in
/-- The element of the Chekhov–Fock algebra that the Elementary Cases attach to a vertical arc
of a triangle going from the side `k + 1` of the face `f`, where its state is `ε₁`, to the side
`k`, where its state is `ε₂`.  With `Z₁` and `Z₂` the generators of the edges of these two
sides, it is `0` if `(ε₁, ε₂) = (-, +)`, and otherwise `w ^ (-ε₁ ε₂) Z₁ ^ ε₁ Z₂ ^ ε₂`, the
states being used as the exponents `1` and `-1`.  When the face is a triangle with three
different edges, `Z₁ Z₂ = w² Z₂ Z₁` and this is the Weyl ordered monomial `[Z₁ ^ ε₁ Z₂ ^ ε₂]`. -/
def cornerArcValue {F : Type*} {E : Type*} [Fintype F] (w : ℂˣ) (side : F → Fin 3 → E) (f : F)
    (k : Fin 3) (ε₁ ε₂ : ℤˣ) : ChekhovFock ℂ w side :=
  if ε₁ = -1 ∧ ε₂ = 1 then 0
  else ((w ^ (-((ε₁ : ℤ) * (ε₂ : ℤ))) : ℂˣ) : ℂ) •
    (((ChekhovFock.gen w side (side f (k + 1)) ^ (ε₁ : ℤ) : (ChekhovFock ℂ w side)ˣ) :
        ChekhovFock ℂ w side) *
      ((ChekhovFock.gen w side (side f k) ^ (ε₂ : ℤ) : (ChekhovFock ℂ w side)ˣ) :
        ChekhovFock ℂ w side))

/-- The stated tangle `K` of the triangle with face `f` is one of the arcs of the Elementary
Cases, and `x` is the value that they give for it: `K` is a vertical arc, running from an end
`p₁` with state `ε₁` to an end `p₂` with state `ε₂`, and for some `k`

* either `p₁` lies over the side `k + 1` of the face and `p₂` over the side `k`, and `x` is
  `cornerArcValue w lam.side f k ε₁ ε₂`;
* or both ends lie over the side `k`, the end `p₁` is higher than `p₂` and comes before it when
  the side is run through in its direction as a part of the oriented boundary, and `x` is the
  complex number `returnArcValue w ε₁ ε₂`.

The sides `0, 1, 2` of the face follow each other counterclockwise, so the side `k` follows the
side `k + 1` clockwise. -/
def IsElementaryCase {F : Type*} {E : Type*} [Fintype F] {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] (w : ℂˣ)
    (lam : Surface.IdealTriangulation S F E) (f : F) (K : StatedSurfaceTangle (𝓡∂ 2) S)
    (x : ChekhovFock ℂ w lam.side) : Prop :=
  ∃ (p₁ p₂ : S × ℝ) (ε₁ ε₂ : ℤˣ) (k : Fin 3), K.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧
    ((p₁.1 ∈ lam.edgeSet (lam.side f (k + 1)) ∧ p₂.1 ∈ lam.edgeSet (lam.side f k) ∧
        x = cornerArcValue w lam.side f k ε₁ ε₂) ∨
      (p₂.2 < p₁.2 ∧
        (∃ t₁ t₂ : ℝ, lam.IsSidePoint f k t₁ p₁.1 ∧ lam.IsSidePoint f k t₂ p₂.1 ∧ t₁ < t₂) ∧
        x = algebraMap ℂ (ChekhovFock ℂ w lam.side) (returnArcValue w ε₁ ε₂)))

/-- The *State Sum Property* of a family `Tr` of algebra homomorphisms, one from the opposite of
the skein algebra at `A = w⁻²` of the stated tangles of each smooth oriented surface with a smooth
ideal triangulation `lam` to the balanced Chekhov–Fock algebra of `lam` at the nonzero complex
number `w`.

**Two surfaces.**  Let `(S, lam)` be glued from `(S₁, lam₁)` and `(S₂, lam₂)` along a boundary
edge of each, and let the stated tangle `K` of `S` be glued from stated tangles of the two
pieces.  Then the embedding `G.chekhovFockHom w` of the Chekhov–Fock algebra of `lam` into the
tensor product of those of `lam₁` and `lam₂` sends `Tr [K]` to the sum of the tensors
`Tr [L₁] ⊗ Tr [L₂]` over all pairs `(L₁, L₂)` of stated tangles of the pieces that glue to `K`:
the two pieces of `K`, with the states of `K` at the old ends and, at the two new ends above
each point of the cut, one common state.

**One surface.**  Let `(S, lam)` come from `(S₁, lam₁)` by gluing two different boundary edges
to each other, and let `K` be glued from a stated tangle of `S₁`.  Then the embedding
`G.balancedHom w` of the balanced algebra of `lam` into that of `lam₁` sends `Tr [K]` to the sum
of the `Tr [L₁]` over all stated tangles `L₁` of `S₁` that glue to `K`. -/
def StateSumProperty (w : ℂˣ)
    (Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
      (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
      lam.IsSmooth (𝓡∂ 2) o →
        ((CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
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
            (Tr S o F E lam h (op (CoarseStatedSkein.mk o ℂ _ K)) : ChekhovFock ℂ w lam.side) =
          ∑ᶠ (L : StatedSurfaceTangle (𝓡∂ 2) S₁ × StatedSurfaceTangle (𝓡∂ 2) S₂)
            (_ : StatedTangle.IsGluing G.map₁ G.map₂ K L.1 L.2),
            (Tr S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ ℂ _ L.1)) :
                ChekhovFock ℂ w lam₁.side) ⊗ₜ[ℂ]
              (Tr S₂ o₂ F₂ E₂ lam₂ h₂ (op (CoarseStatedSkein.mk o₂ ℂ _ L.2)) :
                ChekhovFock ℂ w lam₂.side)) ∧
  ∀ (S₁ S : Type u) [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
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
      G.balancedHom w (Tr S o F E lam h (op (CoarseStatedSkein.mk o ℂ _ K))) =
        ∑ᶠ (L : StatedSurfaceTangle (𝓡∂ 2) S₁) (_ : StatedTangle.IsSelfGluing G.map K L),
          Tr S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ ℂ _ L))

/-- The *Elementary Cases* for a family `Tr` of algebra homomorphisms as in
`Skein.HasStateSumAndElementaryCases.StateSumProperty`.  Let `lam` be a triangle: one face, whose
three sides are three different edges.  Then the member of `Tr` for `lam` sends every stated
tangle `K` that is one of the arcs of the Elementary Cases to the value that
`IsElementaryCase` gives for it.

* If `K` is a vertical arc from a side of the triangle, where its state is `ε₁`, to the side
  that follows it clockwise, where its state is `ε₂`, the value is `0` if `(ε₁, ε₂) = (-, +)`
  and otherwise `w ^ (-ε₁ ε₂) Z₁ ^ ε₁ Z₂ ^ ε₂`, the Weyl ordered monomial `[Z₁ ^ ε₁ Z₂ ^ ε₂]` in
  the generators `Z₁`, `Z₂` of these two sides, for which `Z₁ Z₂ = w² Z₂ Z₁`.
* If `K` is a vertical arc with both ends on one side, whose first end, with state `ε₁`, is
  higher than the second, with state `ε₂`, and comes before it in the direction of the boundary
  orientation, the value is the scalar `0` if `ε₁ = ε₂`, `-w⁻⁵` if `(ε₁, ε₂) = (+, -)` and `w⁻¹`
  if `(ε₁, ε₂) = (-, +)`. -/
def ElementaryCases (w : ℂˣ)
    (Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
      (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
      lam.IsSmooth (𝓡∂ 2) o →
        ((CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
          ↥(ChekhovFock.balanced w lam.side))) : Prop :=
  ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] [Subsingleton F]
    (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o) (f : F),
    Function.Injective (lam.side f) →
    ∀ (K : StatedSurfaceTangle (𝓡∂ 2) S) (x : ChekhovFock ℂ w lam.side),
      IsElementaryCase w lam f K x →
      (Tr S o F E lam h (op (CoarseStatedSkein.mk o ℂ _ K)) : ChekhovFock ℂ w lam.side) = x

end HasStateSumAndElementaryCases

/-- The family `Tr` of algebra homomorphisms, one from the opposite of the skein algebra at
`A = w⁻²` of the stated tangles of each smooth oriented surface with a smooth ideal triangulation
`lam` to the balanced Chekhov–Fock algebra of `lam` at the nonzero complex number `w`, has the
*State Sum Property* and the *Elementary Cases*, the two properties by which Bonahon and Wong
characterise their quantum trace.

The State Sum Property, `HasStateSumAndElementaryCases.StateSumProperty`: when a triangulated
surface is glued from two triangulated surfaces along a boundary edge of each, and a stated
tangle `K` of it from stated tangles of the two pieces, the trace of `K`, seen in the tensor
product of the Chekhov–Fock algebras of the pieces, is the sum of the tensors of the traces of
the two pieces of `K` over all their states that are compatible with the state of `K` and with
each other; and when the surface comes from one triangulated surface by gluing two of its
boundary edges, the trace of `K` is, in the balanced algebra of that surface, the sum of the
traces of the tangle above `K` over its compatible states.

The Elementary Cases, `HasStateSumAndElementaryCases.ElementaryCases`: in a triangle, a vertical
arc from a side, with state `ε₁`, to the side that follows it clockwise, with state `ε₂`, has
trace `0` if `(ε₁, ε₂) = (-, +)` and otherwise `w ^ (-ε₁ ε₂) Z₁ ^ ε₁ Z₂ ^ ε₂`, the Weyl ordered
monomial `[Z₁ ^ ε₁ Z₂ ^ ε₂]` in the generators of the two sides, for which
`Z₁ Z₂ = w² Z₂ Z₁`; a vertical arc with both ends on one side, the end with state `ε₁` higher
and first along the boundary orientation, has trace `0` if `ε₁ = ε₂`, `-w⁻⁵` if
`(ε₁, ε₂) = (+, -)` and `w⁻¹` if `(ε₁, ε₂) = (-, +)`.

See more: bonahon-wong-quantum-traces p.13
See more: bonahon-wong-quantum-traces p.14
Convention: the product of `Skein.CoarseStatedSkein` has its first factor above, as on the page, hence the opposite algebra; surfaces are smooth, need not be connected, and are glued along one boundary edge of each by smooth maps preserving orientations; each sum is a `finsum` over a finite set. -/
def HasStateSumAndElementaryCases (w : ℂˣ)
    (Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
      (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
      lam.IsSmooth (𝓡∂ 2) o →
        ((CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
          ↥(ChekhovFock.balanced w lam.side))) : Prop :=
  HasStateSumAndElementaryCases.StateSumProperty w Tr ∧
    HasStateSumAndElementaryCases.ElementaryCases w Tr

end Skein
