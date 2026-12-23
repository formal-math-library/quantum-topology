import Canon.RepresentationTheory.QuantumGroup.HabiroLe.HAdicAlgebra
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.RMatrix


noncomputable section

open PowerSeries TensorProduct

namespace QuantumGroup

local notation "𝔥" => Ideal.span {(X : ℂ⟦X⟧)}

def IsHAdicSum {V : Type*} [Ring V] [Algebra ℂ⟦X⟧ V] (f : PowerSeries V)
    (y : AdicCompletion 𝔥 V) : Prop :=
  ∀ n : ℕ, ∃ N : ℕ, ∀ M : ℕ, N ≤ M →
    AdicCompletion.eval 𝔥 V n y = (𝔥 ^ n • ⊤ : Submodule ℂ⟦X⟧ V).mkQ
      (∑ m ∈ Finset.range M, coeff m f)

def qDividedPower {V : Type*} [Ring V] [Algebra ℂ⟦X⟧ V] (c : ℕ) (x : V) (m : ℕ) : V :=
  (balancedFactorial (qPow c) m)⁻¹ • x ^ m

namespace Uh

variable {I : Type} (A : Matrix I I ℤ) (d : I → ℕ)

def comulGen : Gen I → Uh A d ⊗[ℂ⟦X⟧] Uh A d
  | .H i => H A d i ⊗ₜ 1 + 1 ⊗ₜ H A d i
  | .E i => E A d i ⊗ₜ 1 + Ring.inverse (K A d i) ⊗ₜ E A d i
  | .F i => F A d i ⊗ₜ K A d i + 1 ⊗ₜ F A d i

def IsLyubashenkoHopf (𝓗 : TopologicalHopfAlgebra ℂ (Uh A d)) : Prop :=
  ∀ i : I, 𝓗.comul (H A d i) = AdicCompletion.of 𝔥 _ (comulGen A d (.H i)) ∧
    𝓗.comul (E A d i) = AdicCompletion.of 𝔥 _ (comulGen A d (.E i)) ∧
    𝓗.comul (F A d i) = AdicCompletion.of 𝔥 _ (comulGen A d (.F i))

def cartanCoefficient [Fintype I] [DecidableEq I] : Matrix I I ℂ :=
  Matrix.diagonal (fun i => (d i : ℂ)) * (A.map (Int.cast : ℤ → ℂ))⁻¹

def cartanSeries [Fintype I] [DecidableEq I] : PowerSeries (Uh A d ⊗[ℂ⟦X⟧] Uh A d) :=
  mk fun m => (C ((m.factorial : ℂ)⁻¹) * X ^ m) •
    (∑ i, ∑ j, C (cartanCoefficient A d i j) • (H A d i ⊗ₜ H A d j)) ^ m

end Uh

end QuantumGroup
