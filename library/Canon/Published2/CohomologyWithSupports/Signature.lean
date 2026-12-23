/-
The signature of an oriented manifold that need not be compact.
-/
import Canon.Published2.CohomologyWithSupports.IntersectionForm
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# The signature of an oriented manifold

The intersection form of an oriented manifold of dimension `4k` is a symmetric bilinear form on the
image of the cohomology with compact supports in the cohomology of degree `2k`.  If this image has
finite dimension, the signature of the form is the signature of the manifold.  So an open subset of a
closed manifold has a signature, and that of a closed manifold is the usual one.

## Main definition

* `Published2.CohomologyWithSupports.signature R hM μ`: the signature of `M` with the orientation `μ`.
-/

universe u w

noncomputable section

namespace Published2.CohomologyWithSupports

/-- The **signature** of an oriented manifold `M` of dimension `2k` without boundary, compact or not.
It is the signature of the intersection form of `M` on the image of `H_c^k(M; R)` in `H^k(M; R)`: the
largest dimension of a subspace of this image on which `x ↦ ⟨x ∪ x, [M]⟩` is positive definite, minus
the largest dimension of a subspace on which it is negative definite.

Original citation: Hirzebruch, Topological Methods in Algebraic Geometry.
See more: standard notion (Bei, Poincaré duality, Hilbert complexes and geometric applications,
arXiv:1209.3528, Section 2.3, pairing (69) and Proposition 18; Ranicki, Algebraic and Geometric
Surgery, Definition 6.38)
Convention: the coefficients are in an ordered field `R` such as `ℝ` or `ℚ`; the signature is `0` when `k` is odd, and also when the image has infinite dimension. -/
def signature (R : Type w) [Field R] [LinearOrder R] [IsStrictOrderedRing R] {k : ℕ} {M : Type u}
    [TopologicalSpace M] (hM : Topology.IsNManifold (k + k) M)
    (μ : TopManifold.ROrientation ℤ (k + k) M) : ℤ :=
  (sigPos (intersectionForm (R := R) hM μ).toQuadraticMap : ℤ) -
    sigNeg (intersectionForm (R := R) hM μ).toQuadraticMap

end Published2.CohomologyWithSupports
