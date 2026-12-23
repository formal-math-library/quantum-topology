import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.SlTwoTrace
import Canon.RepresentationTheory.QuantumGroup.YangBaxter.RMatrixAction
import Canon.RepresentationTheory.QuantumGroup.QuasiRMatrix

noncomputable section

open TensorProduct
open scoped Matrix

namespace QuantumGroup.QuasiRAction

open DrinfeldJimbo

section Action

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] {D : _root_.CartanDatum ι}
  {V : Type*} [AddCommGroup V] [Module (RatFunc k) V]

/-- `(ρ ⊗ ρ)(x ⊗ y) = ρ(x) ⊗ ρ(y)` on `V ⊗ V`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem pair_tmul (ρ : UqRoot k (Matrix.of D.pairing) →ₐ[RatFunc k] Module.End (RatFunc k) V)
    (x y : UqRoot k (Matrix.of D.pairing)) :
    (Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map ρ ρ) :
        UqRoot k (Matrix.of D.pairing) ⊗[RatFunc k] UqRoot k (Matrix.of D.pairing) →ₐ[RatFunc k]
          Module.End (RatFunc k) (V ⊗[RatFunc k] V)) (x ⊗ₜ y) =
      TensorProduct.map (ρ x) (ρ y) := by
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply]
  rfl

/-- The action `Θ_V = Σ_ν (ρ ⊗ ρ)(Θ_ν)` of a family `Θ = (Θ_ν)_ν` in `U ⊗ U` (Lusztig's
quasi-R-matrix) on `V ⊗ V`, `ρ` a representation of `U_q(g)` of a Cartan
datum. The sum is `finsum`: when infinitely many `(ρ ⊗ ρ)(Θ_ν)` are nonzero its value is `0`, a
junk value; every statement below assumes the support finite (it is, for a finite-dimensional
weight representation, since `Θ_ν` moves weights by `(-ν, ν)`; that is not proved here).

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def thetaAction (ρ : UqRoot k (Matrix.of D.pairing) →ₐ[RatFunc k] Module.End (RatFunc k) V)
    (Θ : (ι → ℤ) → UqRoot k (Matrix.of D.pairing) ⊗[RatFunc k] UqRoot k (Matrix.of D.pairing)) :
    Module.End (RatFunc k) (V ⊗[RatFunc k] V) :=
  ∑ᶠ ν, (Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map ρ ρ) :
    UqRoot k (Matrix.of D.pairing) ⊗[RatFunc k] UqRoot k (Matrix.of D.pairing) →ₐ[RatFunc k]
      Module.End (RatFunc k) (V ⊗[RatFunc k] V)) (Θ ν)

/-- The braiding `Ř = Θ_V ∘ P ∘ Dm` of `V ⊗ V` built from a quasi-R-matrix `Θ` (acting by
`thetaAction`), the flip `P`, and an operator `Dm`, meant to be the Cartan part
`x ⊗ y ↦ v^{-(λ, λ')} x ⊗ y` on weight vectors of weights `λ`, `λ'` (the rules it is to satisfy, which
`Dm = 0` also meets, are those of `IsCartanPart`; `Dm` is not built from weights here). The
design is that `Dm` turns `Δ` into `Δ̄^{op}`, `P` turns that into `Δ̄`, and `Θ_V` turns `Δ̄`
into `Δ`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def braiding (ρ : UqRoot k (Matrix.of D.pairing) →ₐ[RatFunc k] Module.End (RatFunc k) V)
    (Θ : (ι → ℤ) → UqRoot k (Matrix.of D.pairing) ⊗[RatFunc k] UqRoot k (Matrix.of D.pairing))
    (Dm : Module.End (RatFunc k) (V ⊗[RatFunc k] V)) :
    Module.End (RatFunc k) (V ⊗[RatFunc k] V) :=
  thetaAction ρ Θ * (TensorProduct.comm (RatFunc k) V V).toLinearMap * Dm

/-- The rules of the Cartan part `Dm = v^{-(wt, wt)}` on `V ⊗ V` with the generators' halves of
`Δ`: `Dm (E_i ⊗ 1) = (E_i ⊗ K_{α_i}⁻¹) Dm`, `Dm (K_{α_i} ⊗ E_i) = (1 ⊗ E_i) Dm`,
`Dm (F_i ⊗ K_{α_i}⁻¹) = (F_i ⊗ 1) Dm`, `Dm (1 ⊗ F_i) = (K_{α_i} ⊗ F_i) Dm`, and `Dm` commutes with
`K_μ ⊗ K_μ`. A hypothesis on `Dm`: on a weight representation the operator
`v^{-(λ, λ')}` has them (not proved here).

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
structure IsCartanPart (ρ : UqRoot k (Matrix.of D.pairing) →ₐ[RatFunc k] Module.End (RatFunc k) V)
    (Dm : Module.End (RatFunc k) (V ⊗[RatFunc k] V)) : Prop where
  /-- `Dm (E_i ⊗ 1) = (E_i ⊗ K_{α_i}⁻¹) Dm`. -/
  E_one (i : ι) : Dm * TensorProduct.map (ρ (E i)) 1 =
    TensorProduct.map (ρ (E i)) (ρ (K (-(1 : Matrix ι ι ℤ) i))) * Dm
  /-- `Dm (K_{α_i} ⊗ E_i) = (1 ⊗ E_i) Dm`. -/
  K_E (i : ι) : Dm * TensorProduct.map (ρ (K ((1 : Matrix ι ι ℤ) i))) (ρ (E i)) =
    TensorProduct.map 1 (ρ (E i)) * Dm
  /-- `Dm (F_i ⊗ K_{α_i}⁻¹) = (F_i ⊗ 1) Dm`. -/
  F_K (i : ι) : Dm * TensorProduct.map (ρ (F i)) (ρ (K (-(1 : Matrix ι ι ℤ) i))) =
    TensorProduct.map (ρ (F i)) 1 * Dm
  /-- `Dm (1 ⊗ F_i) = (K_{α_i} ⊗ F_i) Dm`. -/
  one_F (i : ι) : Dm * TensorProduct.map 1 (ρ (F i)) =
    TensorProduct.map (ρ (K ((1 : Matrix ι ι ℤ) i))) (ρ (F i)) * Dm
  /-- `Dm` commutes with `K_μ ⊗ K_μ`. -/
  commute_K (μ : ι → ℤ) : Commute Dm (TensorProduct.map (ρ (K μ)) (ρ (K μ)))

end Action

end QuantumGroup.QuasiRAction
