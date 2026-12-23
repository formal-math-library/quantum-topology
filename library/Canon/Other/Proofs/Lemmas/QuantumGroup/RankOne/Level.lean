import Canon.Other.Proofs.Lemmas.Category.PropertyF.WeaklyIntegralLevel
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.FPDim
import Mathlib.NumberTheory.Real.Irrational

/-!
# Dimensions in the quotient of tilting modules of quantum `sl₂` at a root of unity

When `ζ²` is a primitive `ℓ`th root of unity, the class of the Weyl module of weight `j ≤ ℓ - 2`
has Frobenius–Perron dimension `sin ((j + 1) π / ℓ) / sin (π / ℓ)`, and the quotient is weakly
integral exactly for `ℓ` equal to `2`, `3`, `4` or `6`.

## Main results

* `Canon.LusztigSpecialisation.fpDim_weylClass`
* `Canon.LusztigSpecialisation.rankOneQuotient_isWeaklyIntegralFusion_iff`
* `Canon.LusztigSpecialisation.rankOneQuotient_four_six`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Real

namespace Canon.LusztigSpecialisation

variable {k : Type} [Field k] [CharZero k] {ζ : kˣ} {ℓ : ℕ}

variable [IsAlgClosed k]

attribute [local instance] rankOneRightRigid rankOnePivotal

variable [IsAdditiveSpherical k (RankOneTilting ζ)]
  [IsNormalMonoCategory (NegligibleQuotient (RankOneTilting ζ))]
  [IsNormalEpiCategory (NegligibleQuotient (RankOneTilting ζ))]
  [HasFiniteProducts (NegligibleQuotient (RankOneTilting ζ))]
  [HasKernels (NegligibleQuotient (RankOneTilting ζ))]
  [HasCokernels (NegligibleQuotient (RankOneTilting ζ))]
  [L : LeftRigidCategory (NegligibleQuotient (RankOneTilting ζ))]

attribute [local instance] rankOneQuotientAbelian rankOneQuotientRigid

variable [IsFusionCategory k (NegligibleQuotient (RankOneTilting ζ))]
  (hne : ∀ m, m + 1 < ℓ → qNat ζ (m + 1) ≠ 0)

/-- The dimension of the class of the Weyl module of weight `a` is the quantum integer `[a + 1]`
at `exp (π i / ℓ)`. -/
theorem fpDim_weylClass (hℓ : 2 ≤ ℓ) (hzero : qNat ζ ℓ = 0) (a : Fin (ℓ - 1)) :
    fpDim k (weylClass hne a) = sin ((a + 1) * π / ℓ) / sin (π / ℓ) := by
  obtain ⟨d, hd, h0, hrec, hpos, hend⟩ := rankOneQuotient_fpDim_recursion hne hℓ hzero
  rw [hd a, eq_quantumInteger_of_recursion hℓ h0 hrec (fun j hj => hpos j (by omega)) hend a
    (by omega)]

/-- The quotient is weakly integral exactly for `ℓ` equal to `2`, `3`, `4` or `6`. -/
theorem rankOneQuotient_isWeaklyIntegralFusion_iff (hℓ : 2 ≤ ℓ) (hzero : qNat ζ ℓ = 0)
    (hgen : ∀ X, RankOneSplits hne X) :
    (ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 4 ∨ ℓ = 6) ↔
      IsWeaklyIntegralFusion k (NegligibleQuotient (RankOneTilting ζ)) := by
  rw [← exists_int_sum_sq_quantumInteger_iff hℓ, IsWeaklyIntegralFusion,
    fpDimCategory_rankOneQuotient hne hgen]
  simp only [fpDim_weylClass hne hℓ hzero]
  rw [Fin.sum_univ_eq_sum_range fun j : ℕ => (sin ((j + 1) * π / ℓ) / sin (π / ℓ)) ^ 2]

include hne in
/-- At `ℓ = 4` and `ℓ = 6` the quotient is not integral, having a simple object of dimension `√2`
or `√3`. -/
theorem rankOneQuotient_four_six (hzero : qNat ζ ℓ = 0) :
    (ℓ = 4 → ¬ IsIntegralFusion k (NegligibleQuotient (RankOneTilting ζ)) ∧
      ∃ X : NegligibleQuotient (RankOneTilting ζ), Simple X ∧ fpDim k X = √2) ∧
    (ℓ = 6 → ¬ IsIntegralFusion k (NegligibleQuotient (RankOneTilting ζ)) ∧
      ∃ X : NegligibleQuotient (RankOneTilting ζ), Simple X ∧ fpDim k X = √3) := by
  have main : ∀ (h : 2 < ℓ) (n : ℕ), ¬ IsSquare n →
      fpDim k (weylClass hne ⟨1, by omega⟩) = √n →
      ¬ IsIntegralFusion k (NegligibleQuotient (RankOneTilting ζ)) ∧
        ∃ X : NegligibleQuotient (RankOneTilting ζ), Simple X ∧ fpDim k X = √n := fun h n hn hd =>
    ⟨fun hI => by
      obtain ⟨m, hm⟩ := hI (weylClass hne ⟨1, by omega⟩)
      exact (irrational_sqrt_natCast_iff.2 hn).ne_int m (hd.symm.trans hm),
    _, GrothendieckRing.simple_of_finrank_end_eq_one k (finrank_eq_one _
      (id_weylClass_ne_zero hne _) fun f => (hom_weylClass_eq_smul hne f).imp fun _ hc => hc.symm),
    hd⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · subst h
    refine main (by omega) 2 Nat.prime_two.prime.not_isSquare ?_
    rw [fpDim_weylClass hne (by omega) hzero]
    push_cast
    rw [one_add_one_eq_two]
    exact quantumInteger_two_at_four_six.1
  · subst h
    refine main (by omega) 3 Nat.prime_three.prime.not_isSquare ?_
    rw [fpDim_weylClass hne (by omega) hzero]
    push_cast
    rw [one_add_one_eq_two]
    exact quantumInteger_two_at_four_six.2

end Canon.LusztigSpecialisation

end
