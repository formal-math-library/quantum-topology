import Canon.Other.Proofs.Lemmas.HopfAlgebra.IndecomposableNegligible
import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.Bounds
import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.Geometry
import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.WeylModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Classification
import Canon.Other.Proofs.QuantumGroup.SimpleDatum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Quantum dimensions of tilting modules on the alcove

A tilting module isomorphic to a Weyl module has the quantum dimension given by Weyl's formula,
and this is not zero on the fundamental alcove.

## Main statements

* `Canon.LusztigSpecialisation.quantumDim_ne_zero_of_weylProduct_ne_zero`
* `Canon.LusztigSpecialisation.quantumDim_ne_zero_of_mem_fundamentalAlcove`
-/

noncomputable section

open Module

namespace Canon

namespace LusztigSpecialisation

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ : kˣ}
  {V : Type u} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V] [FiniteDimensional k V]

/-- If the Weyl module of highest weight `n` is tilting, an indecomposable tilting module of
highest weight `n` has non-zero quantum dimension once the Weyl product at `n + ρ` is non-zero. -/
theorem quantumDim_ne_zero_of_weylProduct_ne_zero (hD : D.IsFiniteType) {n : I → ℕ}
    (hV : IsTypeOne D ζ V) (hVn : IsHighestWeightTilting D ζ V n)
    (hW : IsHighestWeightTilting D ζ (WeylModule D ζ n) n)
    (hne : D.weylProduct ζ ((fun i => (n i : ℤ)) + D.weylVector) ≠ 0) :
    quantumDim V (g := pivotalElement D ζ) (isPivotalElement_pivotalElement hD) ≠ 0 := by
  have := hD.1
  have : FiniteDimensional k (WeylModule D ζ n) := finiteDimensional_weylModule hD
  obtain ⟨e⟩ := hVn.nonempty_linearEquiv hD hV (isTypeOne_weylModule D ζ n) hW
  intro h0
  rw [quantumDim_congr _ e] at h0
  exact hne (by rw [← quantumDim_weylModule_mul_weylProduct ζ hD n, h0, zero_mul])

end LusztigSpecialisation

namespace CartanDatum

variable {I : Type*} [Fintype I] {D : CartanDatum I}

/-- With short roots of squared length two the symmetrisers have no common factor. -/
lemma IsNormalisedSimple.symmetriserGcd_eq_one (hD : D.IsNormalisedSimple) :
    D.symmetriserGcd = 1 := by
  obtain ⟨φ, hφ⟩ := hD.1.exists_isHighestShortRoot
  have := hD.1.form_highestShortRoot hφ
  rw [hD.2 φ hφ.1] at this
  omega

/-- When all roots have one length the dual Coxeter number is the Coxeter number. -/
lemma IsSimple.dualCoxeterNumber_eq_coxeterNumber (h : D.IsSimple) (hd : D.lacingNumber = 1) :
    D.dualCoxeterNumber = D.coxeterNumber := by
  obtain ⟨θ, hθ⟩ := h.exists_isHighestRoot
  obtain ⟨φ, hφ⟩ := h.exists_isHighestShortRoot
  have hlen : D.form θ θ = D.form φ φ := by
    rw [h.form_highestRoot hθ hφ, hd, Nat.cast_one, one_mul]
  have hshort : D.IsHighestShortRoot θ := by
    refine ⟨⟨Or.inl hθ.1, fun γ hγ => hlen.trans_le (hφ.1.2 γ hγ)⟩, fun γ hγ => ?_⟩
    rcases hγ.1 with hp | hp
    · exact hθ.2 γ hp
    · exact (neg_nonneg.1 hp.2).trans hθ.1.2
  have e := h.two_mul_weightPairing_weylVector_highestShortRoot hshort
  rw [hθ.two_mul_weightPairing_weylVector] at e
  have := mul_right_cancel₀ (h.1.form_self_pos hθ.1).ne' e
  omega

/-- The weight zero lies in the fundamental alcove at a level prime to the lacing number that is at
least the Coxeter number. -/
lemma IsSimple.zero_mem_fundamentalAlcove_of_coprime (h : D.IsSimple) {ℓ : ℕ}
    (hc : ℓ.Coprime D.lacingNumber) (hle : D.coxeterNumber ≤ ℓ) :
    (0 : I → ℤ) ∈ D.fundamentalAlcove ℓ := by
  by_cases hd : D.lacingNumber ∣ ℓ
  · have hone : D.lacingNumber = 1 := Nat.eq_one_of_dvd_coprimes hc hd dvd_rfl
    refine h.zero_mem_fundamentalAlcove hd ?_
    rwa [hone, one_mul, h.dualCoxeterNumber_eq_coxeterNumber hone]
  · exact h.zero_mem_fundamentalAlcove_of_not_dvd hd hle

end CartanDatum

namespace LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {ζ : ℂˣ} {V : Type} [AddCommGroup V]
  [Module ℂ V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower ℂ (LusztigSpecialisation D ζ) V] [FiniteDimensional ℂ V]

/-- The indecomposable tilting modules of highest weight in the fundamental alcove have non-zero
quantum dimension. -/
theorem quantumDim_ne_zero_of_mem_fundamentalAlcove (hD : D.IsNormalisedSimple) {n : I → ℕ}
    (hn : (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove (orderOf (ζ ^ 2)))
    (hV : IsTypeOne D ζ V) (hVn : IsHighestWeightTilting D ζ V n) :
    quantumDim V (g := pivotalElement D ζ) (isPivotalElement_pivotalElement hD.1.1) ≠ 0 := by
  obtain ⟨word, hword⟩ := hD.1.1.exists_isLongestWord
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (ζ : ℂ) D.weightDenominator_pos
  have hs0 : s ≠ 0 := fun h => ζ.ne_zero (by
    rw [← hs, h, zero_pow D.weightDenominator_pos.ne'])
  refine quantumDim_ne_zero_of_weylProduct_ne_zero hD.1.1 hV hVn ?_
    (hD.1.weylProduct_ne_zero_of_mem_fundamentalAlcove hD.symmetriserGcd_eq_one hn)
  refine isHighestWeightTilting_weylModule_of_mem_fundamentalAlcove hD.1 (s := Units.mk0 s hs0)
    (Units.ext (by simpa using hs)) hword ?_
  rw [hD.symmetriserGcd_eq_one, pow_one]
  rwa [orderOf_pow' ζ two_ne_zero] at hn

end LusztigSpecialisation

end Canon

end
