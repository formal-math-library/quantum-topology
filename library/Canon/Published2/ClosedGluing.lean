/-
Closed surfaces made from a compact surface with boundary by crosscaps and tubes.
-/
import Canon.Surface.Basic
import Canon.TopManifold.Boundary
import Mathlib.Analysis.Complex.Circle
import Mathlib.Data.Sym.Sym2

/-!
# Crosscaps and tubes

The boundary circles of a compact surface can be closed up in two ways: a crosscap closes one
circle by identifying its antipodal points, and a tube joins two circles by identifying them. All
closed surfaces arise in this way from spheres with holes.

## Main definitions

* `Published2.ClosedGluing.IsGluing X g a b`: the space `X` is made from a compact orientable
  surface of genus `g` with `a + 2 b` boundary circles by `a` crosscaps and `b` tubes.
-/

open Topology

namespace Published2.ClosedGluing

/-- The space `X` is the closed surface made from a compact connected orientable surface `F` of
genus `g` with `a + 2 b` boundary circles by **crosscaps** on `a` of the circles and `b` **tubes**
between the others. It is the quotient of `F` in which antipodal points of the first `a` circles
are identified, and the other circles are identified with each other in `b` pairs.

Original citation: Gallier, Xu, A guide to the classification theorem for compact surfaces.
See more: standard notion (Ranicki, Algebraic and Geometric Surgery, Definition 4.31)
Convention: `ψ` parametrises the boundary by copies of the unit circle, each in any of the two directions, so a tube can be attached in both ways: without crosscaps `X` need not be orientable. -/
def IsGluing (X : Type*) [TopologicalSpace X] (g a b : ℕ) : Prop :=
  ∃ (F : Type) (_ : TopologicalSpace F) (ψ : (Fin a ⊕ Fin b ⊕ Fin b) × Circle → F) (q : F → X),
    Surface.IsOfType F g (a + 2 * b) 0 ∧ IsEmbedding ψ ∧ Set.range ψ = TopManifold.boundary 2 F ∧
    IsQuotientMap q ∧ ∀ x y, q x = q y ↔ x = y ∨
      (∃ i z, x = ψ (.inl i, z) ∧ y = ψ (.inl i, -z)) ∨
      ∃ j z, s(x, y) = s(ψ (.inr (.inl j), z), ψ (.inr (.inr j), z))

end Published2.ClosedGluing
