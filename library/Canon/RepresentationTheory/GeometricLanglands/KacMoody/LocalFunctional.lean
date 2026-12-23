import Canon.RepresentationTheory.GeometricLanglands.KacMoody.VectorField
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.LaurentSeries

noncomputable section

open scoped TensorProduct

namespace LieAlgebra.FormalLoopAlgebra

variable (k : Type*) [CommRing k] {L : Type*} [AddCommGroup L] [Module k L]

/-- The pairing `⟨φ(t), X⟩ ∈ k((t))` of a point `φ` of `𝔤*((t)) = k((t)) ⊗ 𝔤*` with `X ∈ 𝔤`; on
pure tensors `⟨f ⊗ ξ, X⟩ = ξ(X) f`. It is Mathlib's `dualTensorHom k L (LaurentSeries k)`,
`ξ ⊗ f ↦ (X ↦ ξ(X) • f)`, after swapping the tensor factors (`TensorProduct.comm`).
See more: Frenkel, *Langlands correspondence for loop groups*, §4.3.2, unnumbered, p. 122, in the
proof of Proposition 4.3.4.
Catalogue: rt-con-linear-functionals-j-n-g-generators-p-i-n. -/
def dualPairing : LaurentSeries k ⊗[k] Module.Dual k L →ₗ[k] L →ₗ[k] LaurentSeries k :=
  dualTensorHom k L (LaurentSeries k) ∘ₗ
    (TensorProduct.comm k (LaurentSeries k) (Module.Dual k L)).toLinearMap

/-- The linear functional `J^X_n` on `𝔤*((t))`, `J^X_n(φ) = Res_{t=0} ⟨φ(t), X⟩ tⁿ dt` (formula
(3.3-4), now on all of `𝔤*((t))`): the mode `X ⊗ tⁿ ∈ 𝔤((t))` read as a function on `𝔤*((t))`.
For `X = J^a` a basis vector it is the source's `J^a_n`.
See more: Frenkel, *Langlands correspondence for loop groups*, §4.3.2, unnumbered, p. 122, in the
proof of Proposition 4.3.4.
Catalogue: rt-con-linear-functionals-j-n-g-generators-p-i-n. -/
def modeFunctional (X : L) (n : ℤ) : Module.Dual k (LaurentSeries k ⊗[k] Module.Dual k L) :=
  LaurentSeries.residue k ∘ₗ LinearMap.mulLeft k (HahnSeries.single n (1 : k)) ∘ₗ
    (dualPairing k).flip X

/-- The generating series `J^X(z) = Σ_{n ∈ ℤ} J^X_n z^{-n-1}`, a series in two-sided powers of `z`
whose coefficients are the functionals `J^X_n` on `𝔤*((t))`: the coefficient of `z^m` is
`J^X_{-m-1}`.
See more: Frenkel, *Langlands correspondence for loop groups*, §4.3.2, unnumbered, p. 122, in the
proof of Proposition 4.3.4.
Catalogue: rt-con-linear-functionals-j-n-g-generators-p-i-n. -/
def currentFunctional (X : L) :
    MvFormalDistribution (Module.Dual k (LaurentSeries k ⊗[k] Module.Dual k L)) Unit :=
  fun m => modeFunctional k X (-m () - 1)

/-- The series `P(z) = P(J^a(z))` at a point: for `P ∈ Sym 𝔤` (a polynomial function on `𝔤*`) and
`φ ∈ 𝔤*((t))`, the Laurent series `P(φ(t))`, the image of `P` under the algebra map
`Sym 𝔤 → k((t))` extending `X ↦ ⟨φ(t), X⟩`; substituting `J^a(z)` into `P` and evaluating at `φ`
gives this series in `z`.
See more: Frenkel, *Langlands correspondence for loop groups*, §4.3.2, unnumbered, p. 122, in the
proof of Proposition 4.3.4.
Catalogue: rt-con-linear-functionals-j-n-g-generators-p-i-n. -/
def polynomialSeries (P : SymmetricAlgebra k L) (φ : LaurentSeries k ⊗[k] Module.Dual k L) :
    LaurentSeries k :=
  SymmetricAlgebra.lift (dualPairing k φ) P

/-- The generator `P_n`, the coefficient of `z^{-n-1}` in `P(J^a(z)) = Σ_{n ∈ ℤ} P_n z^{-n-1}`: the
function `φ ↦ Res_{t=0} P(φ(t)) tⁿ dt` on `𝔤*((t))`. For `P = P_i` an invariant generator it is
the source's `P_{i,n}`.
See more: Frenkel, *Langlands correspondence for loop groups*, §4.3.2, unnumbered, p. 122, in the
proof of Proposition 4.3.4.
Catalogue: rt-con-linear-functionals-j-n-g-generators-p-i-n. -/
def polynomialMode (P : SymmetricAlgebra k L) (n : ℤ) (φ : LaurentSeries k ⊗[k] Module.Dual k L) :
    k :=
  LaurentSeries.residue k (HahnSeries.single n (1 : k) * polynomialSeries k P φ)

end LieAlgebra.FormalLoopAlgebra
