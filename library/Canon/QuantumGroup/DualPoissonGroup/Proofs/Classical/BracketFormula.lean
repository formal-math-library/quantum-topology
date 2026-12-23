/-
The formula of the standard bracket in an arbitrary algebra.
-/
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.BracketValue
import Mathlib.RingTheory.Derivation.Basic

/-!
# The calculus of the bracket formula

The value of the standard bracket by a tensor `r` in `𝔫₋ ⊗ 𝔫₊`, with `-r₂₁` for the first factor
against the second, makes sense for any two families of elements of a commutative algebra indexed
like the coefficients of the two factors.  For the coefficients it gives back the value, which is
therefore a regular function, and a derivation acting on the families as a left invariant field
moves it by the action on the tensor.

## Main definitions

* `CartanMatrix.pairCoeff`, `CartanMatrix.movedCoeff`: the two halves of the formula.
* `CartanMatrix.bracketFormula`: the formula.
* `CartanMatrix.coefficientFamily`: the coefficients as a family in the regular functions.

## Main results

* `CartanMatrix.coe_bracketFormula_coefficientFamily`: the formula gives the standard value.
* `CartanMatrix.derivation_bracketFormula`: the derivative of the formula.
-/

noncomputable section

open TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace CartanMatrix

variable {k : Type*} [CommRing k] {L : Type*} [LieRing L] [LieAlgebra k L] {R : Type*} [CommRing R]
  [Algebra k R] (Cf : Fin 2 → Module.Dual k L →ₗ[k] L →ₗ[k] R)

/-- The half `a ⊗ b ↦ Cf s φ [a, x] * Cf s' ψ [b, y]` of the formula. -/
def pairCoeff (s : Fin 2) (φ : Module.Dual k L) (x : L) (s' : Fin 2) (ψ : Module.Dual k L)
    (y : L) : L ⊗[k] L →ₗ[k] R :=
  TensorProduct.lift ((LinearMap.mul k R).compl₁₂
    (Cf s φ ∘ₗ (LieAlgebra.ad k L).toLinearMap.flip x)
    (Cf s' ψ ∘ₗ (LieAlgebra.ad k L).toLinearMap.flip y))

/-- The half `a ⊗ b ↦ Cf s (φ ∘ ad a) x * Cf s' (ψ ∘ ad b) y` of the formula. -/
def movedCoeff (s : Fin 2) (φ : Module.Dual k L) (x : L) (s' : Fin 2) (ψ : Module.Dual k L)
    (y : L) : L ⊗[k] L →ₗ[k] R :=
  TensorProduct.lift ((LinearMap.mul k R).compl₁₂
    ((Cf s).flip x ∘ₗ LinearMap.llcomp k L L k φ ∘ₗ (LieAlgebra.ad k L).toLinearMap)
    ((Cf s').flip y ∘ₗ LinearMap.llcomp k L L k ψ ∘ₗ (LieAlgebra.ad k L).toLinearMap))

/-- The tensor of a pair of factors. -/
def factorTensor (r : L ⊗[k] L) (s s' : Fin 2) : L ⊗[k] L :=
  if s = 0 ∧ s' = 1 then -TensorProduct.comm k L L r else r

/-- The formula of the standard bracket in an algebra. -/
def bracketFormula (r : L ⊗[k] L) (s : Fin 2) (φ : Module.Dual k L) (x : L) (s' : Fin 2)
    (ψ : Module.Dual k L) (y : L) : R :=
  movedCoeff Cf s φ x s' ψ y (factorTensor r s s') -
    pairCoeff Cf s φ x s' ψ y (factorTensor r s s')

/-- The value of `pairCoeff` on a pure tensor. -/
@[simp]
theorem pairCoeff_tmul (s : Fin 2) (φ : Module.Dual k L) (x : L) (s' : Fin 2)
    (ψ : Module.Dual k L) (y a b : L) :
    pairCoeff Cf s φ x s' ψ y (a ⊗ₜ b) = Cf s φ ⁅a, x⁆ * Cf s' ψ ⁅b, y⁆ :=
  rfl

/-- The value of `movedCoeff` on a pure tensor. -/
@[simp]
theorem movedCoeff_tmul (s : Fin 2) (φ : Module.Dual k L) (x : L) (s' : Fin 2)
    (ψ : Module.Dual k L) (y a b : L) :
    movedCoeff Cf s φ x s' ψ y (a ⊗ₜ b) =
      Cf s (φ ∘ₗ LieAlgebra.ad k L a) x * Cf s' (ψ ∘ₗ LieAlgebra.ad k L b) y :=
  rfl

/-- A derivation acting as an invariant field commutes with the moved half. -/
theorem derivation_movedCoeff (D : Derivation k R R) (v : Fin 2 → L)
    (hD : ∀ s φ x, D (Cf s φ x) = Cf s φ ⁅v s, x⁆) (s : Fin 2) (φ : Module.Dual k L) (x : L)
    (s' : Fin 2) (ψ : Module.Dual k L) (y : L) (t : L ⊗[k] L) :
    D (movedCoeff Cf s φ x s' ψ y t) =
      movedCoeff Cf s φ ⁅v s, x⁆ s' ψ y t + movedCoeff Cf s φ x s' ψ ⁅v s', y⁆ t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu => simp only [map_add, ht, hu]; abel
  | tmul a b =>
    rw [movedCoeff_tmul, movedCoeff_tmul, movedCoeff_tmul, D.leibniz, hD, hD, smul_eq_mul,
      smul_eq_mul]
    ring

/-- A derivation acting as an invariant field moves the pairing half by the action on the
tensor. -/
theorem derivation_pairCoeff (D : Derivation k R R) (v : Fin 2 → L)
    (hD : ∀ s φ x, D (Cf s φ x) = Cf s φ ⁅v s, x⁆) (s : Fin 2) (φ : Module.Dual k L) (x : L)
    (s' : Fin 2) (ψ : Module.Dual k L) (y : L) (t : L ⊗[k] L) :
    D (pairCoeff Cf s φ x s' ψ y t) =
      pairCoeff Cf s φ ⁅v s, x⁆ s' ψ y t + pairCoeff Cf s φ x s' ψ ⁅v s', y⁆ t +
        pairCoeff Cf s φ x s' ψ y
          ((LieAlgebra.ad k L (v s)).rTensor L t + (LieAlgebra.ad k L (v s')).lTensor L t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu => simp only [map_add, ht, hu]; abel
  | tmul a b =>
    rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add, pairCoeff_tmul, pairCoeff_tmul,
      pairCoeff_tmul, pairCoeff_tmul, pairCoeff_tmul, D.leibniz, hD, hD, smul_eq_mul,
      smul_eq_mul, LieAlgebra.ad_apply, LieAlgebra.ad_apply, leibniz_lie (v s) a x,
      leibniz_lie (v s') b y, map_add, map_add]
    ring

/-- **The derivative of the formula.** -/
theorem derivation_bracketFormula (r : L ⊗[k] L) (D : Derivation k R R) (v : Fin 2 → L)
    (hD : ∀ s φ x, D (Cf s φ x) = Cf s φ ⁅v s, x⁆) (s : Fin 2) (φ : Module.Dual k L) (x : L)
    (s' : Fin 2) (ψ : Module.Dual k L) (y : L) :
    D (bracketFormula Cf r s φ x s' ψ y) - bracketFormula Cf r s φ ⁅v s, x⁆ s' ψ y -
        bracketFormula Cf r s φ x s' ψ ⁅v s', y⁆ =
      -pairCoeff Cf s φ x s' ψ y
        ((LieAlgebra.ad k L (v s)).rTensor L (factorTensor r s s') +
          (LieAlgebra.ad k L (v s')).lTensor L (factorTensor r s s')) := by
  simp only [bracketFormula, map_sub, derivation_movedCoeff Cf D v hD,
    derivation_pairCoeff Cf D v hD]
  ring

/-- A homomorphism carries the formula to the formula of the image family. -/
theorem map_bracketFormula {R' : Type*} [CommRing R'] [Algebra k R'] (e : R →ₐ[k] R')
    (r : L ⊗[k] L) (s : Fin 2) (φ : Module.Dual k L) (x : L) (s' : Fin 2)
    (ψ : Module.Dual k L) (y : L) :
    e (bracketFormula Cf r s φ x s' ψ y) =
      bracketFormula (fun i => (Cf i).compr₂ e.toLinearMap) r s φ x s' ψ y := by
  simp only [bracketFormula, map_sub]
  generalize factorTensor r s s' = t
  congr 1 <;>
  · induction t using TensorProduct.induction_on with
    | zero => simp
    | add t u ht hu => simp only [map_add, ht, hu]
    | tmul a b => simp

section Coefficients

variable {I : Type*} [DecidableEq I] (A : Matrix I I ℤ)

/-- The coefficients of the two factors as families of regular functions. -/
def coefficientFamily (s : Fin 2) :
    Module.Dual ℂ (Matrix.ToLieAlgebra ℂ A) →ₗ[ℂ] Matrix.ToLieAlgebra ℂ A →ₗ[ℂ]
      dualGroupFunctions A :=
  LinearMap.mk₂ ℂ (fun φ x => ⟨_, dualGroupCoefficient_mem A s φ x⟩)
    (fun φ φ' x => rfl) (fun c φ x => rfl)
    (fun φ x x' => Subtype.ext (funext fun p => by simp [dualGroupCoefficient]))
    (fun c φ x => Subtype.ext (funext fun p => by simp [dualGroupCoefficient]))

/-- The values of the family. -/
theorem coefficientFamily_apply (s : Fin 2) (φ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ A))
    (x : Matrix.ToLieAlgebra ℂ A) :
    coefficientFamily A s φ x = ⟨_, dualGroupCoefficient_mem A s φ x⟩ :=
  rfl

/-- **The formula of the coefficients is the value of the standard bracket.** -/
theorem coe_bracketFormula_coefficientFamily
    (r : Matrix.ToLieAlgebra ℂ A ⊗[ℂ] Matrix.ToLieAlgebra ℂ A) (s : Fin 2)
    (φ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ A)) (x : Matrix.ToLieAlgebra ℂ A) (s' : Fin 2)
    (ψ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ A)) (y : Matrix.ToLieAlgebra ℂ A)
    (p : dualGroup A) :
    ((bracketFormula (coefficientFamily A) r s φ x s' ψ y : dualGroupFunctions A) :
        dualGroup A → ℂ) p =
      TensorProduct.lift (invariantFieldPairing A (dualGroupComponent A p s)
        (dualGroupComponent A p s') φ ψ x y) (factorTensor r s s') := by
  rw [bracketFormula]
  generalize factorTensor r s s' = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu =>
    simp only [map_add, Subalgebra.coe_add, AddSubgroupClass.coe_sub, Pi.add_apply,
      Pi.sub_apply] at ht hu ⊢
    linear_combination ht + hu
  | tmul a b => rfl

end Coefficients

end CartanMatrix

end
