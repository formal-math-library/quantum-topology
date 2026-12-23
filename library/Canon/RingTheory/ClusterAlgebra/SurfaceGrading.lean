import Canon.RingTheory.ClusterAlgebra.MatrixType
import Canon.RingTheory.Filtration.AssociatedGraded
import Mathlib.Analysis.Complex.Basic
import Canon.RingTheory.ClusterAlgebra.QuantumSeed
import Canon.RingTheory.ClusterAlgebra.SurfaceGrading.QuantumTori
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.GradedAlgebra.Basic

noncomputable section

universe u

open Matrix

namespace ClusterAlgebra.ExchangePattern

variable {P I : Type*} [CommGroup P] [IsDomain (MonoidAlgebra ℤ P)] [DecidableEq I]

variable [Fintype I]

/-- `d` is a denominator vector of `z` with respect to the cluster `x(t)`:
`z = N(x(t)) / ∏ x_i(t)^{d_i}` with `N ∈ ℤP[x_I]` divisible by no `x_i`.
See more: fomin-shapiro-thurston-triangulated-surfaces, Definition 8.2.
Catalogue: qt-def-denominator-vector-of-a-cluster-variable. -/
def IsDenominatorVector (M : ExchangePattern P I) (t : RegularTree I) (z : AmbientField P I)
    (d : I → ℤ) : Prop :=
  ∃ N : MvPolynomial I (MonoidAlgebra ℤ P), (∀ i, ¬ MvPolynomial.X i ∣ N) ∧
    z = MvPolynomial.aeval (M.cluster t) N / ∏ i, M.cluster t i ^ d i

open Classical in
/-- The denominator vector `d_{x(t)}(z)` of `z` with respect to the cluster `x(t)`; `0` when `z`
has no such expansion (e.g. `z = 0`).
See more: fomin-shapiro-thurston-triangulated-surfaces, Definition 8.2.
Catalogue: qt-def-denominator-vector-of-a-cluster-variable. -/
def denominatorVectorAt (M : ExchangePattern P I) (t : RegularTree I) (z : AmbientField P I) :
    I → ℤ :=
  if h : ∃ d, M.IsDenominatorVector t z d then h.choose else 0

end ClusterAlgebra.ExchangePattern

/-- The bilinear forms with matrices `Q`, `Q'` are equivalent over `R`: `Q' = A Q Aᵀ` for a
base change `A ∈ GL_n(R)`.
See more: bonahon-liu-quantum-teichmuller-representations, §2, unnumbered, just before
Proposition 5.
Catalogue: qt-def-equivalence-of-bilinear-forms-over-a-ring. -/
def Matrix.IsCongruent {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (Q Q' : Matrix n n R) : Prop :=
  ∃ A : GL n R, Q' = (A : Matrix n n R) * Q * (A : Matrix n n R)ᵀ

namespace FigureEightKnot

/-- The parameter region `R`: the shapes `w`, `Im w > 0`, of the geometric solutions
`(z, w)`, `Im z > 0`, of the gluing equation `z(z − 1) w(w − 1) = 1`.
See more: thurston-gt3m-notes, §4.6, unnumbered.
Catalogue: qt-con-the-involution-sigma-of-r-given-by-w-1-1-w. -/
def parameterRegion : Set ℂ :=
  {w | 0 < w.im ∧ ∃ z : ℂ, 0 < z.im ∧ z * (z - 1) * (w * (w - 1)) = 1}

open scoped ComplexConjugate in
/-- The involution `σ` of the parameter region `R`, other than the exchange of the two shapes: it
takes `w` to `1 - w̄`, the conjugate of `1 - w`, and in the same way the shape `z` of the other
tetrahedron to `1 - z̄`. The conjugation cannot be left out, since `w ↦ 1 - w` takes `R` into the
lower half-plane. The formula is written on the whole plane; the source has it on `R` only.
See more: thurston-gt3m-notes, §4.6, unnumbered.
Catalogue: qt-con-the-involution-sigma-of-r-given-by-w-1-1-w. -/
def sigma (w : ℂ) : ℂ := 1 - conj w

end FigureEightKnot
