/-
Statement: Müller's basis of the reduced stated skein algebra.
-/
import Canon.Skein.MullerBasis
import Canon.Surface.PuncturedBordered
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Müller's basis of the reduced stated skein algebra: statement

The classes of the positively ordered stated simple diagrams in which every arc other than a
corner arc has the state `+` at both ends, and the corner arcs at each boundary puncture have one
common state, form a basis of the reduced stated skein algebra of a punctured bordered surface
or of a closed surface.
-/

open scoped Manifold ContDiff

universe u

namespace Skein

/-- **Müller's basis theorem** for reduced stated skein algebras.  Let `S` be a punctured
bordered surface or a closed surface, that is, a compact Hausdorff surface without boundary,
smooth and oriented; let `R` be a commutative ring and `r` a unit of `R`, in the role of the
square root of the quantum parameter.  Then Müller's basis is a basis of the reduced stated skein
algebra of `S` as an `R`-module: its elements are linearly independent over `R`, and they span
the reduced stated skein algebra.

Catalogue: qt-prop-m-ller-s-basis-theorem-for-reduced-stated-skein-algebras

Convention: the source's marked surfaces are the punctured bordered surfaces together with the closed surfaces, which have no puncture; on a closed surface there are no arcs and no bad arcs, and the basis consists of the classes of the simple closed diagrams.
First proved or stated (we believe): Muller (2016), Skein and cluster algebras of marked surfaces; Lê, Yu (2022), Quantum traces and embeddings of stated skein algebras into quantum tori; Karuo, Korinman (2023), Classification of semi-weight representations of reduced stated skein algebras [this form]. -/
theorem mullerBasis_linearIndependent_and_span {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S)
    (hS : Surface.IsPuncturedBordered o ∨
      (CompactSpace S ∧ T2Space S ∧ (𝓡∂ 2).boundary S = ∅))
    (R : Type*) [CommRing R] (r : Rˣ) :
    LinearIndependent R
        (fun x : ReducedStatedSkein.mullerBasis o R r => (x : ReducedStatedSkein o R r)) ∧
      Submodule.span R (ReducedStatedSkein.mullerBasis o R r) = ⊤ := sorry

end Skein
