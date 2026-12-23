import Canon.QuantumTrace.Trace

/-!
# The properties that characterise the quantum trace

Bonahon and Wong characterise their quantum trace by its behaviour when triangulated surfaces are
glued and by its values on the simplest tangles of an ideal triangle. This file has the two
properties one by one. The values on a triangle are split once more: there are arcs around a corner
of the triangle, and arcs that return to the side where they start.

## Main definitions

* `Published2.QuantumTrace.HasStateSumProperty w Tr`: the state sum property of a family of traces.
* `Published2.QuantumTrace.HasCornerValues w lam f t`: the values on the arcs around the corners.
* `Published2.QuantumTrace.HasTriangleValues w lam f t`: the values on all vertical arcs of a
  triangle.
* `Published2.QuantumTrace.HasElementaryValues w Tr`: these values for a family of traces.
-/

open scoped Manifold ContDiff TensorProduct

universe u v t

namespace Published2.QuantumTrace

open Skein MulOpposite

variable {R : Type*} [CommRing R] (w : Rˣ)

section Triangle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} [Fintype F] (lam : Surface.IdealTriangulation S F E) (f : F)
  (t : StatedSurfaceTangle (𝓡∂ 2) S → ChekhovFock R w lam.side)

/-- The function `t` on the stated tangles has the values of the quantum trace on the vertical arcs
around the corners of the triangle `f`. If such an arc goes from a side, with the state `ε₁`, to the
next side in the clockwise direction, with the state `ε₂`, then its value is the Weyl ordered
monomial in the generators of the two sides with the exponents `ε₁` and `ε₂`, except that it is `0`
for the states `-` and `+`.

See more: bonahon-wong-quantum-traces p.14
Convention: the sides `0`, `1`, `2` of a face follow each other counterclockwise, so the side `k` is the next one after `k + 1`. -/
def HasCornerValues : Prop :=
  ∀ (K : StatedSurfaceTangle (𝓡∂ 2) S) (p₁ p₂ : S × ℝ) (ε₁ ε₂ : ℤˣ) (k : Fin 3),
    K.IsVerticalArc p₁ p₂ ε₁ ε₂ → p₁.1 ∈ lam.edgeSet (lam.side f (k + 1)) →
      p₂.1 ∈ lam.edgeSet (lam.side f k) → t K = IsQuantumTrace.cornerValue w lam.side f k ε₁ ε₂

/-- The function `t` on the stated tangles has the values of the quantum trace on all vertical arcs
of the triangle `f`: on the arcs around its corners, and on the arcs with both ends on one side. Let
the end with the state `ε₁` be the higher one of these, and the first one along the oriented
boundary, and let `ε₂` be the state of the other end. Then the value is `0` if `ε₁ = ε₂`, `-w⁻⁵` for
the states `+` and `-`, and `w⁻¹` for the states `-` and `+`.

See more: bonahon-wong-quantum-traces p.14 -/
def HasTriangleValues : Prop :=
  HasCornerValues w lam f t ∧
    ∀ (K : StatedSurfaceTangle (𝓡∂ 2) S) (p₁ p₂ : S × ℝ) (ε₁ ε₂ : ℤˣ) (k : Fin 3) (s₁ s₂ : ℝ),
      K.IsVerticalArc p₁ p₂ ε₁ ε₂ → lam.IsSidePoint f k s₁ p₁.1 → lam.IsSidePoint f k s₂ p₂.1 →
        s₁ < s₂ → p₂.2 < p₁.2 →
          t K = algebraMap R (ChekhovFock R w lam.side) (IsQuantumTrace.returnValue w ε₁ ε₂)

end Triangle

variable (Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type t) [Fintype F]
    (lam : Surface.IdealTriangulation S F E), lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side)))

/-- The family `Tr` of traces has the prescribed values in the elementary cases: for every surface
that is a single ideal triangle, the trace has the values of the quantum trace on the vertical arcs.

See more: bonahon-wong-quantum-traces p.14 -/
def HasElementaryValues : Prop :=
  ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type t) [Fintype F] [Subsingleton F]
    (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o) (f : F),
    Function.Injective (lam.side f) →
      HasTriangleValues w lam f fun K => Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K))

/-- The family `Tr` of traces has the state sum property. Let a triangulated surface be glued from
two triangulated surfaces along a boundary edge of each, and let a stated tangle `K` of it be glued
from tangles of the two pieces. Then the trace of `K` is the sum of the tensors of the traces of the
two tangles, over all states of theirs that are compatible with the state of `K` and with each
other. If two boundary edges of one surface are glued to each other instead, the trace of `K` is the
sum of the traces of the tangle before gluing, over its compatible states.

See more: bonahon-wong-quantum-traces p.14
Convention: the surfaces are smooth and need not be connected, and the gluing maps are smooth and preserve the orientations; a trace is a homomorphism on the opposite algebra, since the first factor of a product lies above the second one here and below it in the source. -/
def HasStateSumProperty : Prop :=
  (∀ (S₁ S₂ S : Type u) [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
      [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
      [IsManifold (𝓡∂ 2) ∞ S₂] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o₁ : Manifold.Orientation (𝓡∂ 2) S₁)
      (o₂ : Manifold.Orientation (𝓡∂ 2) S₂) (o : Manifold.Orientation (𝓡∂ 2) S) (F₁ F₂ F : Type v)
      (E₁ E₂ E : Type t) [Fintype F₁] [Fintype F₂] [Fintype F]
      (lam₁ : Surface.IdealTriangulation S₁ F₁ E₁) (lam₂ : Surface.IdealTriangulation S₂ F₂ E₂)
      (lam : Surface.IdealTriangulation S F E) (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁)
      (h₂ : lam₂.IsSmooth (𝓡∂ 2) o₂) (h : lam.IsSmooth (𝓡∂ 2) o)
      (G : Surface.IdealTriangulation.Gluing lam₁ lam₂ lam),
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₁ → o₁.Preserves o G.map₁ →
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₂ → o₂.Preserves o G.map₂ →
      ∀ (K : StatedSurfaceTangle (𝓡∂ 2) S) (K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁)
        (K₂ : StatedSurfaceTangle (𝓡∂ 2) S₂), StatedTangle.IsGluing G.map₁ G.map₂ K K₁ K₂ →
        G.chekhovFockHom w (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K))) =
          IsQuantumTrace.stateSum G.map₁ G.map₂
            (fun L₁ => (Tr S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ R _ L₁)) :
              ChekhovFock R w lam₁.side))
            (fun L₂ => (Tr S₂ o₂ F₂ E₂ lam₂ h₂ (op (CoarseStatedSkein.mk o₂ R _ L₂)) :
              ChekhovFock R w lam₂.side)) K) ∧
  ∀ (S₁ S : Type u) [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
    [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o₁ : Manifold.Orientation (𝓡∂ 2) S₁) (o : Manifold.Orientation (𝓡∂ 2) S)
    (F₁ F : Type v) (E₁ E : Type t) [Fintype F₁] [Fintype F]
    (lam₁ : Surface.IdealTriangulation S₁ F₁ E₁) (lam : Surface.IdealTriangulation S F E)
    (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁) (h : lam.IsSmooth (𝓡∂ 2) o)
    (G : Surface.IdealTriangulation.SelfGluing lam₁ lam),
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map → o₁.Preserves o G.map →
    ∀ (K : StatedSurfaceTangle (𝓡∂ 2) S) (K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁),
      StatedTangle.IsSelfGluing G.map K K₁ →
      G.balancedHom w (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K))) =
        IsQuantumTrace.selfStateSum G.map
          (fun L₁ => Tr S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ R _ L₁))) K

end Published2.QuantumTrace
