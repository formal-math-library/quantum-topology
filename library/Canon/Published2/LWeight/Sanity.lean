/-
Tests for the weights of ℓ-weights.
-/
import Canon.GarsideBaxter.CategoryO.Sanity
import Canon.Published2.LWeight

/-!
# Tests for the weights of ℓ-weights

Constant and prefundamental ℓ-weights, and the weight spaces of a module.
-/

namespace Published2.LWeight.Sanity

open QuantumGroup QuantumGroup.QuantumAffine GarsideBaxter

/-- Value. The weight has the constant terms of the series as its entries. -/
theorem coe_weight_apply {I : Type*} (Ψ : I → (PowerSeries ℂ)ˣ) (i : I) :
    (weight Ψ i : ℂ) = PowerSeries.constantCoeff (Ψ i : PowerSeries ℂ) :=
  rfl

/-- Example. The highest ℓ-weight of the one-dimensional module `[ω]` has the weight `ω`.  So every
weight occurs. -/
theorem weight_constantLWeight {I : Type} (ω : I → ℂˣ) (Ψ : I → (PowerSeries ℂ)ˣ)
    (h : ∀ i, (Ψ i : PowerSeries ℂ) = Borel.constantLWeight ω i) : weight Ψ = ω :=
  funext fun i => Units.ext <| by
    rw [coe_weight_apply, h, Borel.constantLWeight, PowerSeries.constantCoeff_C]

/-- Example. The highest ℓ-weights of the prefundamental representations have the trivial weight. -/
theorem weight_prefundamentalLWeight {I : Type} [DecidableEq I] (j : I) (a : ℂˣ) (s : ℤˣ)
    (Ψ : I → (PowerSeries ℂ)ˣ)
    (h : ∀ i, (Ψ i : PowerSeries ℂ) = Borel.prefundamentalLWeight j a s i) : weight Ψ = 1 :=
  funext fun i => Units.ext <| by
    rw [coe_weight_apply, h, Borel.prefundamentalLWeight]
    rcases eq_or_ne i j with rfl | hi
    · rw [Function.update_self]
      split_ifs
      · simp
      · simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    · simp [Function.update_of_ne hi]

/-- Property. If a module over the Borel algebra is the sum of its weight spaces, the space of an
ℓ-weight lies in the space of its weight. -/
theorem lWeightSpace_le_weightSpace {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
    [IsScalarTower ℂ (borel C q) V]
    (hV : (⨆ ω : I → ℂˣ, QuantumAffine.Borel.weightSpace C q V ω) = ⊤)
    (Ψ : I → (PowerSeries ℂ)ˣ) :
    GarsideBaxter.Borel.lWeightSpace C q V (fun i => (Ψ i : PowerSeries ℂ)) ≤
      QuantumAffine.Borel.weightSpace C q V (weight Ψ) :=
  CategoryOSanity.lWeightSpace_le_weightSpace hV _ _ fun _ => rfl

end Published2.LWeight.Sanity
