import Canon.RepresentationTheory.QuantumGroup.Unrolled.WeightModule
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.Algebra.GroupWithZero.Units.Basic

universe u

open TensorProduct

namespace QuantumSl2.WeightModule

variable {r : ℕ}

/-- The operator `q^{H⊗H/2}` on `M ⊗ N`: multiplication by `q^{λλ'/2}` on the tensor product of
the `λ`-eigenspace of `H` on `M` with the `λ'`-eigenspace of `H` on `N` (the printed defining
clause: `q^{H⊗H/2}(v ⊗ v') = q^{λλ'/2} v ⊗ v'` for weight vectors `v`, `v'` of weights `λ`, `λ'`).
It is written through the internal direct sums of the weight spaces of `M` and of `N`, carried
through `TensorProduct.directSum`. An auxiliary operator of the passage.
See more: costantino-geer-patureau-surgery-non-semisimple, §6.1, equation (31).
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
noncomputable def qHH (M N : WeightModule.{u} r) : Module.End ℂ (M ⊗[ℂ] N) :=
  let eM := LinearEquiv.ofBijective
    (DirectSum.coeLinearMap fun μ : ℂ => (M.ρ (Restricted.gen .H)).eigenspace μ)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (Module.End.eigenspaces_iSupIndep _) M.iSup_eigenspace)
  let eN := LinearEquiv.ofBijective
    (DirectSum.coeLinearMap fun μ : ℂ => (N.ρ (Restricted.gen .H)).eigenspace μ)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (Module.End.eigenspaces_iSupIndep _) N.iSup_eigenspace)
  DirectSum.toModule ℂ (ℂ × ℂ) (M ⊗[ℂ] N) (fun i => qPow r (i.1 * i.2 / 2) •
      TensorProduct.map ((M.ρ (Restricted.gen .H)).eigenspace i.1).subtype
        ((N.ρ (Restricted.gen .H)).eigenspace i.2).subtype) ∘ₗ
    (TensorProduct.directSum ℂ ℂ _ _).toLinearMap ∘ₗ
      (TensorProduct.congr eM.symm eN.symm).toLinearMap

/-- The operator `q^{−H²/2}` on `M`: multiplication by `q^{−λ²/2}` on the `λ`-eigenspace of `H`,
written through the internal direct sum of the weight spaces. The print first names it
`q^{−H/2}`; it is read `q^{−H²/2}`, as in (32) and in its defining clause
`q^{−H²/2} v_λ = q^{−λ²/2} v_λ`. An auxiliary operator of the passage.
Its neighbours: the comultiplication `Δ`, the counit `ε` and the antipode `S` are the fields
`comul`, `counit` and `antipode` of `QuantumSl2.Restricted.HopfStructure`; the category `C` is
`QuantumSl2.WeightModule r`, with the morphisms `WeightModule.Hom` and the tensor product
`WeightModule.tensorObj`.
See more: costantino-geer-patureau-surgery-non-semisimple, §6.1, equation (32).
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
noncomputable def qH2 (M : WeightModule.{u} r) : Module.End ℂ M :=
  let eM := LinearEquiv.ofBijective
    (DirectSum.coeLinearMap fun μ : ℂ => (M.ρ (Restricted.gen .H)).eigenspace μ)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (Module.End.eigenspaces_iSupIndep _) M.iSup_eigenspace)
  DirectSum.toModule ℂ ℂ M (fun μ => qPow r (-μ ^ 2 / 2) •
      ((M.ρ (Restricted.gen .H)).eigenspace μ).subtype) ∘ₗ eM.symm.toLinearMap

/-- Ohtsuki's R-matrix operator on `M ⊗ N`,
`R = q^{H⊗H/2} ∑_{n=0}^{r−1} ({1}^{2n}/{n}!) q^{n(n−1)/2} E^n ⊗ F^n` (`E` acting on `M`, `F` on
`N`). The printed product is composition, the right-hand factor acting first: the sum acts first,
then `q^{H⊗H/2}`. `{n}!` is read `{1}{2}⋯{n}` with `{0}! = 1`. The source's domain is `r ≥ 2`; every `r : ℕ` is taken, and at `r = 0` the sum is
empty and `R = 0`, at `r = 1` only the term `n = 0` stands.
See more: costantino-geer-patureau-surgery-non-semisimple, §6.1, equation (31).
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
noncomputable def R (M N : WeightModule.{u} r) : Module.End ℂ (M ⊗[ℂ] N) :=
  qHH M N ∘ₗ (∑ n ∈ Finset.range r,
    (qBracket r 1 ^ (2 * n) / (∏ j ∈ Finset.Icc 1 n, qBracket r j) * qPow r (n * (n - 1) / 2)) •
      TensorProduct.map (M.ρ (Restricted.gen .E) ^ n) (N.ρ (Restricted.gen .F) ^ n))

/-- The braiding `c_{M,N} : M ⊗ N → N ⊗ M`, `v ⊗ w ↦ τ(R(v ⊗ w))`, `τ` the flip
`x ⊗ y ↦ y ⊗ x`.
See more: costantino-geer-patureau-surgery-non-semisimple, §6.1, equation (31).
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
noncomputable def braiding (M N : WeightModule.{u} r) : M ⊗[ℂ] N →ₗ[ℂ] N ⊗[ℂ] M :=
  (TensorProduct.comm ℂ M N).toLinearMap ∘ₗ R M N

/-- Ohtsuki's operator
`θ = K^{r−1} ∑_{n=0}^{r−1} ({1}^{2n}/{n}!) q^{n(n−1)/2} S(F^n) q^{−H²/2} E^n` on `M`. The printed
product is composition, the right-hand factor acting first: `E^n`, then `q^{−H²/2}`, then
`S(F^n)`, then `K^{r−1}`. `S(F^n) = (−KF)^n`, since the antipode is an anti-homomorphism and
`S(F) = −KF`. `{n}!` is read `{1}{2}⋯{n}` with `{0}! = 1`. `K^{r−1}` uses the subtraction of `ℕ` (`r − 1 = 0` at `r = 0`). The source's domain is
`r ≥ 2`; every `r : ℕ` is taken, and at `r = 0` the sum is empty and `θ = 0`.
See more: costantino-geer-patureau-surgery-non-semisimple, §6.1, equation (32).
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
noncomputable def theta (M : WeightModule.{u} r) : Module.End ℂ M :=
  (M.ρ (Restricted.gen .K) ^ (r - 1)) ∘ₗ (∑ n ∈ Finset.range r,
    (qBracket r 1 ^ (2 * n) / (∏ j ∈ Finset.Icc 1 n, qBracket r j) * qPow r (n * (n - 1) / 2)) •
      (((-(M.ρ (Restricted.gen .K) ∘ₗ M.ρ (Restricted.gen .F))) ^ n) ∘ₗ qH2 M ∘ₗ
        (M.ρ (Restricted.gen .E) ^ n)))

/-- The twist `θ_M : M → M`, `v ↦ θ^{−1} v`, the inverse of `theta M` among the linear
endomorphisms of `M`, taken by `Ring.inverse`: the sentinel value `0` stands wherever `theta M` is
not invertible.
See more: costantino-geer-patureau-surgery-non-semisimple, §6.1, equation (32).
Catalogue: qt-con-braiding-and-twist-operators-of-weight-modules. -/
noncomputable def twist (M : WeightModule.{u} r) : Module.End ℂ M :=
  Ring.inverse (theta M)

end QuantumSl2.WeightModule
