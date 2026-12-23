import Canon.Anyon.Basic
import Canon.Published3.FusionCategory.PrimeFusionRules.Sanity
import Canon.Published3.FusionRules.PrimeModular
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests of the fusion rules of prime modular categories of small rank

The property does not depend on the names of the labels, and the rank is two, three, four or five.
The Ising anyons have it, and the product of two Fibonacci categories does not.
-/

namespace Published3.PrimeModularTests

variable {L L' : Type*} {N : L → L → L → ℕ} {N' : L' → L' → L' → ℕ}

/-- The names of the labels do not matter. -/
theorem isPrimeModularFusionRule_congr (e : FusionRuleIso N N') :
    IsPrimeModularFusionRule N ↔ IsPrimeModularFusionRule N' := by
  refine exists_congr fun R => and_congr_right fun _ => ⟨fun ⟨f⟩ => ?_, fun ⟨f⟩ => ?_⟩
  · exact ⟨⟨e.toEquiv.symm.trans f.toEquiv, fun i j l => (f.map_coeff _ _ _).trans
      ((e.map_coeff _ _ _).symm.trans (by simp))⟩⟩
  · exact ⟨⟨e.toEquiv.trans f.toEquiv, fun i j l => (f.map_coeff _ _ _).trans (e.map_coeff _ _ _)⟩⟩

/-- There are at least two and at most five labels. -/
theorem card_mem (h : IsPrimeModularFusionRule N) : Nat.card L ∈ Set.Icc 2 5 := by
  obtain ⟨R, hR, ⟨e⟩⟩ := h
  rw [Nat.card_congr e.toEquiv, Nat.card_fin]
  have h : ∀ R ∈ primeModularFusionRules, 2 ≤ R.1 ∧ R.1 ≤ 5 := by decide
  exact h R hR

/-- The fusion rules of the Ising anyons are those of a prime modular category. -/
theorem ising : IsPrimeModularFusionRule fun i j l => if Anyon.Ising.fusion i j l then 1 else 0 := by
  let e : Anyon.Ising ≃ Fin 3 :=
    ⟨fun | .one => 0 | .σ => 1 | .ε => 2, ![.one, .σ, .ε], by decide, by decide⟩
  exact ⟨⟨3, fun i j l => FusionTable.su2 2 i j l⟩, by simp [primeModularFusionRules],
    ⟨⟨e, by decide⟩⟩⟩

/-- The fusion rules of the product of two Fibonacci categories are not those of a prime modular
category. -/
theorem not_fibFib : ¬ IsPrimeModularFusionRule FusionRules.fibFib := fun ⟨R, hR, ⟨e⟩⟩ =>
  PrimeFusionRulesSanity.fibFib_not_equiv R hR ⟨e.toEquiv, fun i j l => (e.map_coeff i j l).symm⟩

end Published3.PrimeModularTests
