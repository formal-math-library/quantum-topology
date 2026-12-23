import Canon.RepresentationTheory.QuantumGroup.PBW
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RingTheory.PowerSeries.Exp


noncomputable section

namespace LieAlgebra

structure CartanBase (K L : Type*) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [IsKilling K L] [FiniteDimensional K L] where
  cartan : LieSubalgebra K L
  [isCartanSubalgebra : cartan.IsCartanSubalgebra]
  [isTriangularizable : LieModule.IsTriangularizable K cartan L]
  base : (IsKilling.rootSystem cartan).Base

attribute [instance] CartanBase.isCartanSubalgebra CartanBase.isTriangularizable

end LieAlgebra

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

def artinRelation (i i' : B) : FreeGroup B :=
  ((CoxeterSystem.braidWord M i i').map FreeGroup.of).prod *
    ((CoxeterSystem.braidWord M i' i).map FreeGroup.of).prod⁻¹

abbrev ArtinGroup : Type _ := PresentedGroup (Set.range (Function.uncurry M.artinRelation))

end CoxeterMatrix

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} (b : P.Base)

def fundamentalWeight [P.IsRootSystem] (i : b.support) : M :=
  P.toPerfPair.symm (b.toCoweightBasis.coord i)

def weylVector [CharZero R] [Fintype ι] [Invertible (2 : R)] : M :=
  open scoped Classical in ⅟(2 : R) • ∑ i ∈ Finset.univ.filter b.IsPos, P.root i

def rootLatticeHeight [CharZero R] : P.rootSpan ℤ →ₗ[ℤ] ℤ :=
  ∑ i, b.toWeightBasisInt.coord i

variable [DecidableEq ι] [P.IsCrystallographic]

def coxeterMatrix : CoxeterMatrix b.support where
  M i j := if i = j then 1 else
    let n := P.coxeterWeightIn ℤ i j
    if n = 0 then 2 else if n = 1 then 3 else if n = 2 then 4 else if n = 3 then 6 else 0
  isSymm := Matrix.IsSymm.ext fun i j => by
    by_cases h : i = j
    · subst h; rfl
    · have hc : P.coxeterWeightIn ℤ j i = P.coxeterWeightIn ℤ i j := mul_comm _ _
      simp only [if_neg h, if_neg (Ne.symm h), hc]
  diagonal i := if_pos rfl
  off_diagonal i j h := by simp only [if_neg h]; split_ifs <;> decide

abbrev BraidGroup : Type _ := b.coxeterMatrix.ArtinGroup

def braidGenerator (i : b.support) : b.BraidGroup := PresentedGroup.of i

end RootPairing.Base

namespace RootPairing.InvariantForm

variable {ι K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} (B : P.InvariantForm)

def cartanElement : M →ₗ[K] N :=
  P.toLinearMap.flip.toPerfPair.symm.toLinearMap ∘ₗ B.form

def cartanEquiv [FiniteDimensional K M] (hB : B.form.Nondegenerate) : M ≃ₗ[K] N :=
  (B.form.toDual hB).trans P.toLinearMap.flip.toPerfPair.symm

/-- The Cartan element of the fundamental weight at a simple root: the image of that weight under
`λ ↦ H_λ`. Divided by half the squared length of the simple root, these elements form the basis
dual to the Cartan elements of the simple roots. -/
def dualCartanElement [P.IsRootSystem] (b : P.Base) (i : b.support) : N :=
  B.cartanElement (b.fundamentalWeight i)

end RootPairing.InvariantForm

namespace QuantumGroup

open LaurentPolynomial PowerSeries

def q : ℤ[T;T⁻¹] := T 2

def expHalf : (PowerSeries ℂ)ˣ where
  val := rescale (1 / 2 : ℂ) (exp ℂ)
  inv := rescale (-1 / 2 : ℂ) (exp ℂ)
  val_inv := by rw [exp_mul_exp_eq_exp_add]; norm_num [rescale_zero, constantCoeff_exp]
  inv_val := by rw [exp_mul_exp_eq_exp_add]; norm_num [rescale_zero, constantCoeff_exp]

def baseRingToPowerSeries : ℤ[T;T⁻¹] →+* PowerSeries ℂ :=
  LaurentPolynomial.eval₂ (Int.castRingHom _) expHalf

end QuantumGroup
