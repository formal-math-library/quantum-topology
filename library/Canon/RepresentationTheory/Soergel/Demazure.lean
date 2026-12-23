import Canon.RepresentationTheory.Coxeter.ReflectionRepresentation
import Canon.RepresentationTheory.Soergel.Hodge
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.PiTensorProduct

open Module Polynomial
open scoped TensorProduct

namespace Polynomial

/-- `p ↦ (p - p(0)) / t`, Mathlib's `Polynomial.divX`, as an `A`-linear map on `A[t]`: the
division step of the Demazure operators.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.2, unnumbered.
See more: Lauda, *A categorification of quantum sl(2)*, §3.2, unnumbered (equation 3.10).
See more: Williamson, *Schubert calculus and torsion explosion*, §1.1, unnumbered.
Catalogue: rt-def-demazure-operator. -/
noncomputable def divXLinear (A : Type*) [CommRing A] : A[X] →ₗ[A] A[X] where
  toFun := divX
  map_add' _ _ := divX_add
  map_smul' a p := by simp only [smul_eq_C_mul, divX_C_mul, RingHom.id_apply]

end Polynomial

namespace CoxeterMatrix.Realization
variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

/-- The Demazure operator `∂_s : R → R`, `R = S(𝔥^*)`: `∂_s(f) = (f - s(f)) / α_s`. Defined as
`f ↦ divX (Ψ_s f)` evaluated at `t = -α_s`, for the algebra map `Ψ_s : R → R[t]`,
`ξ ↦ ξ + t ⟨α_s^∨, ξ⟩` (whose value at `t = -α_s` is `s`): the `s`-twisted derivation with
`∂_s(ξ) = ⟨α_s^∨, ξ⟩` on `𝔥^*`, over any commutative ring `k`. Lands in `R^s`, degree `-2`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.2, unnumbered.
See more: Lauda, *A categorification of quantum sl(2)*, §3.2, unnumbered (equation 3.10).
See more: Williamson, *Schubert calculus and torsion explosion*, §1.1, unnumbered.
See more: Elias–Williamson, *Soergel calculus*, §3.3, prose, following Claim 3.9.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.4, unnumbered.
Catalogue: rt-def-demazure-operator. -/
noncomputable def demazureOperator (s : B) : 𝓡 →ₗ[k] 𝓡 :=
  ((aeval (-SymmetricAlgebra.ι k _ (P.root s))).toLinearMap ∘ₗ divXLinear 𝓡).restrictScalars k ∘ₗ
    (SymmetricAlgebra.lift ((IsScalarTower.toAlgHom k 𝓡 𝓡[X]).toLinearMap ∘ₗ
      SymmetricAlgebra.ι k (Dual k h) + (Dual.eval k h (P.coroot s)).smulRight X)).toLinearMap

/-- Demazure surjectivity: for every `s ∈ S`, `α_s : 𝔥 → k` and `⟨α_s^∨, ·⟩ : 𝔥^* → k` are
surjective.
See more: Elias–Williamson, *Soergel calculus*, Assumption 3.7.
Catalogue: rt-def-demazure-surjectivity. -/
def IsDemazureSurjective : Prop :=
  ∀ s, Function.Surjective (P.root s) ∧ Function.Surjective (Dual.eval k h (P.coroot s))

/-- `c_top = c_{s₁} ⋯ c_{sₘ}` for `x = s₁ ⋯ sₘ`, `c_s = ½(α_s ⊗ 1 + 1 ⊗ α_s)` in the tensor
factors `i - 1, i`: written in `R^{⊗(m+1)}` (over `k`, `2` invertible), whose quotient is `BS(x)`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.4, unnumbered.
Catalogue: rt-def-c-top-trace-map-tr. -/
noncomputable def bottSamelsonCTop [Invertible (2 : k)] (x : List B) :
    ⨂[k] _ : Fin (x.length + 1), 𝓡 :=
  ∏ i : Fin x.length, (⅟2 : k) • (PiTensorProduct.singleAlgHom (A := fun _ ↦ 𝓡) i.castSucc
    (SymmetricAlgebra.ι k _ (P.root x[i])) + PiTensorProduct.singleAlgHom (A := fun _ ↦ 𝓡) i.succ
    (SymmetricAlgebra.ι k _ (P.root x[i])))

/-- The trace `Tr : BS(x) → R`, the coefficient of `c_top` in the basis `{c_ε}` of `BS(x)` as a
right `R`-module, as the map on `R^{⊗(m+1)}` (over `k`) it lifts to:
`Tr(f₀ ⊗ f₁ ⊗ ⋯ ⊗ fₘ) = ∂_{sₘ}(⋯ ∂_{s₂}(∂_{s₁}(f₀) f₁) ⋯ f_{m-1}) fₘ`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.4, unnumbered.
Catalogue: rt-def-c-top-trace-map-tr. -/
noncomputable def bottSamelsonTrace (x : List B) : (⨂[k] _ : Fin (x.length + 1), 𝓡) →ₗ[k] 𝓡 :=
  PiTensorProduct.lift <| (LinearMap.applyₗ (1 : 𝓡)).compMultilinearMap <|
    ((MultilinearMap.mkPiAlgebraFin k _ (Module.End k 𝓡)).domDomCongr Fin.revPerm).compLinearMap
      fun j ↦ Fin.cases (motive := fun _ ↦ 𝓡 →ₗ[k] Module.End k 𝓡) (LinearMap.mul k 𝓡)
        (fun i ↦ (LinearMap.mul k 𝓡).compl₂ (P.demazureOperator x[i])) j

variable {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- `c_top = c_{s₁} ⋯ c_{sₘ} ∈ BS(x)`, `c_s = ½(α_s ⊗ 1 + 1 ⊗ α_s)` (`2` invertible): the image of
`bottSamelsonCTop` in Canon's `BottSamelson`, the quotient of `R^{⊗(m+1)}` by `bottSamelsonIdeal`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.4, unnumbered.
Catalogue: rt-def-c-top-trace-map-tr. -/
noncomputable def bottSamelsonCTopQuot [Invertible (2 : k)] (x : List B) : P.BottSamelson cs x :=
  Ideal.Quotient.mk (P.bottSamelsonIdeal cs x) (P.bottSamelsonCTop x)

open Classical in
/-- See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.4, unnumbered.
Catalogue: rt-def-c-top-trace-map-tr. -/
noncomputable def bottSamelsonTraceQuot (x : List B) : P.BottSamelson cs x →+ 𝓡 :=
  QuotientAddGroup.lift (P.bottSamelsonIdeal cs x).toAddSubgroup
    (if ∀ y ∈ P.bottSamelsonIdeal cs x, P.bottSamelsonTrace x y = 0 then
      (P.bottSamelsonTrace x).toAddMonoidHom else 0)
    fun y hy ↦ by split_ifs with hx; exacts [hx y hy, rfl]

end CoxeterMatrix.Realization

namespace MvPolynomial
variable (k : Type*) [CommRing k] (n : ℕ)

local notation "𝓐" => MvPolynomial (Fin (n + 1)) k

/-- The Demazure (divided difference) operator `∂_i f = (f - s_i f) / (x_i - x_{i+1})` on
`k[x_0, …, x_n]`, `s_i` swapping `x_i, x_{i+1}` (zero-indexed): `f ↦ divX (Ψ_i f)` at
`t = -(x_i - x_{i+1})`, for `Ψ_i : x_j ↦ x_j + t (δ_{j,i} - δ_{j,i+1})`. Lands in `R_i`, degree
`-2`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.2, unnumbered.
See more: Lauda, *A categorification of quantum sl(2)*, §3.2, unnumbered (equation 3.10).
See more: Williamson, *Schubert calculus and torsion explosion*, §1.1, unnumbered.
Catalogue: rt-def-demazure-operator. -/
noncomputable def adjacentDemazure (i : Fin n) : 𝓐 →ₗ[k] 𝓐 :=
  ((Polynomial.aeval (-(X i.castSucc - X i.succ) : 𝓐)).toLinearMap ∘ₗ
      divXLinear 𝓐).restrictScalars k ∘ₗ
    (aeval fun j ↦ Polynomial.C (X j : 𝓐) + (if j = i.castSucc then Polynomial.X else 0) -
      (if j = i.succ then Polynomial.X else 0)).toLinearMap

/-- The complementary projection `P_i(f) = f - x_i ∂_i(f)`, so `f = P_i(f) + x_i ∂_i(f)` with
`P_i(f)` and `∂_i(f)` both `s_i`-invariant.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.2, unnumbered.
Catalogue: rt-def-complementary-projection-p-i. -/
noncomputable def adjacentProjection (i : Fin n) : 𝓐 →ₗ[k] 𝓐 :=
  LinearMap.id - LinearMap.mulLeft k (X i.castSucc) ∘ₗ adjacentDemazure k n i

end MvPolynomial
