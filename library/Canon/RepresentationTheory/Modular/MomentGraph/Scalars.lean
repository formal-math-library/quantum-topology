import Canon.RepresentationTheory.Modular.MomentGraph.BottSamelson
import Canon.RepresentationTheory.Soergel.PolynomialRing
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

noncomputable section

open CategoryTheory Polynomial

namespace SymmetricAlgebra

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {I : Type*}

/-- The algebra map `τ : S_K(V) → K[t]` sending every vector of the basis `b` (the simple affine
roots `Π̂`) to `t`: `τ(λ) = (Σ_i b.coord i λ) · t` for `λ ∈ V`. It makes `K[t]` an `S`-algebra
(`(collapse b).toRingHom.toAlgebra`).
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §4, unnumbered, p. 13.
Catalogue: rt-con-polynomial-ring-k-t-s-algebra. -/
def collapse (b : Module.Basis I K V) : SymmetricAlgebra K V →ₐ[K] K[X] :=
  lift (b.sumCoords.smulRight X)

/-- Extension of scalars along `τ = collapse b`: the functor sending an `S`-module `M` to the
`K[t]`-module `M̄ = K[t] ⊗_S M` (the source's `M ⊗_S K[t]`), and an `S`-linear map `g` to
`id ⊗ g`.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §4, unnumbered, p. 14.
Catalogue: rt-con-extension-scalars-m-m-s-k-t. -/
def extendScalarsCollapse (b : Module.Basis I K V) :
    ModuleCat (SymmetricAlgebra K V) ⥤ ModuleCat K[X] :=
  ModuleCat.extendScalars (collapse b).toRingHom

/-- `τ` on a vector `λ ∈ V`: `τ(λ) = (Σ_i b.coord i λ) · t`.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §4, unnumbered, p. 13.
Catalogue: rt-con-polynomial-ring-k-t-s-algebra. -/
@[simp]
theorem collapse_ι (b : Module.Basis I K V) (v : V) :
    collapse b (ι K V v) = b.sumCoords v • X :=
  lift_ι_apply _ v

end SymmetricAlgebra

namespace Polynomial

variable (K : Type*) [CommRing K]

/-- The `ℤ`-grading of the polynomial ring `K[t]` with `t` in degree `2`: degree `2n` (`n ≥ 0`)
is `K · tⁿ`; odd and negative degrees are `0`.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §4, unnumbered, p. 13.
Catalogue: rt-con-polynomial-ring-k-t-s-algebra. -/
def doubledIntGrading (n : ℤ) : Submodule K K[X] :=
  if 0 ≤ n ∧ Even n then K ∙ (X : K[X]) ^ (n / 2).toNat else ⊥

end Polynomial
