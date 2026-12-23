/-
Equivariant intersection numbers in the infinite cyclic covering of a knot complement.
-/
import Canon.Knot.BlanchfieldPairing

/-!
# Equivariant intersection numbers

Let `E` be the infinite cyclic covering of the complement of a knot in the 3-sphere, with the
covering transformation `t`.  The equivariant intersection number of a curve and a surface in `E` is
the Laurent polynomial whose coefficient at `Tᵏ` is the intersection number of the curve with the
translate of the surface by `tᵏ`.  The Blanchfield pairing is read off these polynomials.

## Main definitions

* `Published3.equivariantIntersectionNumber h α c`: the equivariant intersection number of a 1-chain
  and a 2-chain of an infinite cyclic covering.
-/

open AlgebraicTopology LaurentPolynomial Metric
open scoped Manifold

noncomputable section

namespace Published3

/-- The **equivariant intersection number** `∑ₖ ⟨α, tᵏ c⟩ Tᵏ` of a 1-chain `α` and a 2-chain `c` in
an infinite cyclic covering `p : E → S³ ∖ K` of the complement of a knot, with the generating
covering transformation `t`.  The number `⟨α, tᵏ c⟩` is the algebraic intersection number of `α` and
the translate of `c`: their common points are counted with signs and multiplicities.

See more: moussard-alexander-modules-blanchfield p.12
Convention: for knots in the 3-sphere and integral singular chains; it has a meaning for chains in general position (`Knot.InGeneralPosition`); a common point is positive when the 1-chain's direction and then a positive frame of the 2-chain are a positive frame of the sphere, oriented outward normal first. -/
def equivariantIntersectionNumber {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {E : Type} [TopologicalSpace E] {p : E → K.complement} {t : E ≃ₜ E}
    (_ : IsInfiniteCyclicCovering p t) (α : singularChain E 1) (c : singularChain E 2) :
    ℤ[T;T⁻¹] :=
  Knot.intersectionPolynomial (fun e => ((p e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    EuclideanSpace ℝ (Fin 4))) t α c

end Published3
