/-
Kashina's exponent conjecture in prime dimension.
-/
import Canon.Lemmas.Hopf.PrimeDimension
import Canon.RingTheory.HopfAlgebra.SweedlerPower.Proofs.SpecialCases

/-!
# Kashina's exponent conjecture in prime dimension

* `ConjectureProofs.Kashina.exponent_dvd_finrank_of_prime_finrank`: a Hopf algebra of prime
  dimension is cocommutative by Zhu's theorem, so its exponent divides its dimension.
-/

open Coalgebra TensorProduct

namespace ConjectureProofs.Kashina

/-- Kashina's conjecture in prime dimension. -/
theorem exponent_dvd_finrank_of_prime_finrank
    {H : Type*} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H]
    {p : ℕ} (hp : p.Prime) (hH : Module.finrank ℂ H = p) :
    (∃ n : ℕ, 1 ≤ n ∧ ∀ x : H, Hopf.sweedlerPower ℂ H n x = counit (R := ℂ) x • (1 : H)) ∧
      Hopf.exponent ℂ H ∣ Module.finrank ℂ H := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCocomm ℂ H := ⟨Hopf.comm_comul_of_finrank_eq_prime hH⟩
  exact exponent_dvd_finrank_of_isCocomm

end ConjectureProofs.Kashina
