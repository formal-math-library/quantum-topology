import Canon.RepresentationTheory.QuantumGroup.ModifiedSLn.SignedSequence
import Canon.RepresentationTheory.QuantumGroup.LusztigAlgebra.Basic

noncomputable section

open QuantumGroup (ratParam cartanOfGram SemilinearBijection SignedSequence)
open QuantumGroup.DrinfeldJimbo (E F K)

namespace Matrix.RootDatum

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X] [DecidableEq X]
  {A : Matrix ι ι ℤ} (D : (cartanOfGram A)ᵀ.RootDatum X (ι → ℤ)) (k : Type*) [Field k]

namespace SignedSequenceAlgebra

def ofFreeAlgebra (ε : ℤˣ) (l : X) :
    FreeAlgebra (RatFunc k) ι →ₗ[RatFunc k] D.SignedSequenceAlgebra k :=
  LinearMap.applyₗ (R := RatFunc k) (basis D k ([], l)) ∘ₗ (FreeAlgebra.lift (RatFunc k) fun i =>
    (basis D k).constr (RatFunc k) fun p => basis D k ((ε, i) :: p.1, p.2)).toLinearMap

variable (P : SignedSequence ι → SignedSequence ι → Type*) [∀ s t, Fintype (P s t)]
  (deg : ∀ s t, P s t → X → ℤ)

def geometricForm : LinearMap.BilinForm (RatFunc k) (D.SignedSequenceAlgebra k) :=
  (basis D k).constr (RatFunc k) fun a => (basis D k).constr (RatFunc k) fun b =>
    if a.2 = b.2 then (∑ p : P a.1 b.1, (RatFunc.X : RatFunc k) ^ deg a.1 b.1 p a.2) *
      ∏ i, (1 - (RatFunc.X : RatFunc k) ^ (2 * (A i i / 2)))⁻¹ ^
        (((a.1.map Prod.snd).count i + (b.1.map Prod.snd).count i) / 2)
    else 0

def geometricFormKernel : Submodule (RatFunc k) (D.SignedSequenceAlgebra k) :=
  LinearMap.ker (geometricForm D k P deg)

end SignedSequenceAlgebra

end Matrix.RootDatum

def LaurentSeries.CoeffLE (f h : LaurentSeries ℤ) : Prop := f.coeff ≤ h.coeff

namespace QuantumGroup

variable {I : Type*} [DecidableEq I] {K : Type*} [Field K]

def dividedPowerMonomial (q : Kˣ) (w : List (I × ℕ)) : FreeAlgebra K I :=
  (w.map fun p => dividedPower q (FreeAlgebra.ι K p.1) p.2).prod

end QuantumGroup
