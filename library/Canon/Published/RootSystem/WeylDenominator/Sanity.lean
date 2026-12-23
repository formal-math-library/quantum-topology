/-
Tests for the Weyl denominator.
-/
import Canon.Published.RootSystem.WeylDenominator
import Canon.Lemmas.QuantumGroup.HighestWeight.WeylFiniteType
import Canon.Lemmas.RootSystem.LongestLength
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.RootSystem.SmallRank
import Canon.Lemmas.RootSystem.WeylDenominator
import Mathlib

/-!
# Tests for the Weyl denominator

* Weyl's denominator formula: in finite type the denominator is the alternating sum
  `∑ w, sgn(w) e^(w ρ)`, so that its product with the character of highest weight `x` is the
  alternant of `x + ρ`.  It is skew under the simple reflections.
* The values in the types `A₁`, with two terms, and `A₂`, with six terms.
* A datum that is not of finite type has the default value `e^ρ`.
-/

namespace Published.RootSystem

namespace WeylDenominatorSanity

open QuantumGroup QuantumGroup.CartanDatum AddMonoidAlgebra

section General

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- The denominator as the library's lemmas on the Weyl group write it. -/
theorem weylDenominator_eq (C : CartanDatum I) : weylDenominator C = C.weylDenominator :=
  rfl

/-- Property. Weyl's denominator formula: in finite type the denominator is the alternating sum of
the `e^(w ρ)` over the Weyl group. -/
theorem weylDenominator_eq_weylAlternant (hC : C.IsFiniteType) :
    weylDenominator C = C.weylAlternant C.rho := by
  classical exact hC.weylAlternant_rho_eq_weylDenominator.symm

/-- Property. In finite type it is the denominator of Weyl's character formula. -/
theorem weylDenominator_mul_weylCharacter (hC : C.IsFiniteType) (x : I → ℤ) :
    weylDenominator C * C.weylCharacter x = C.weylAlternant (x + C.rho) := by
  rw [weylDenominator_eq_weylAlternant hC, hC.weylAlternant_rho_mul_weylCharacter]

/-- Property. In finite type the denominator changes its sign under a simple reflection. -/
theorem mapDomain_simpleReflection_weylDenominator (hC : C.IsFiniteType) (i : I) :
    mapDomain (C.simpleReflection i) (weylDenominator C) = -weylDenominator C := by
  classical exact hC.mapDomain_simpleReflection_weylDenominator i

/-- Degenerate case. A datum that is not of finite type has infinitely many positive roots, and the
value `e^ρ`. -/
theorem weylDenominator_of_not_isFiniteType (hC : ¬ C.IsFiniteType) :
    weylDenominator C = single C.rho 1 := by
  classical
  have hinf : C.positiveRoots.Infinite := by
    intro hfin
    have hbound (j : List I) (hj : C.IsReducedWord j) : j.length ≤ hfin.toFinset.card := by
      have h := IsReducedWord.length_le_encard_positiveRoots C hj
      rw [hfin.encard_eq_coe_toFinset_card] at h
      exact_mod_cast h
    obtain ⟨n, ⟨j, hj, rfl⟩, hmax⟩ :=
      ((Set.finite_Iic hfin.toFinset.card).subset
        (t := {n | ∃ j : List I, C.IsReducedWord j ∧ j.length = n}) (by
          rintro _ ⟨j, hj, rfl⟩
          exact hbound j hj)).exists_maximal ⟨0, [], C.isReducedWord_nil, rfl⟩
    exact hC (C.exists_isLongestWord_iff.1
      ⟨j, hj, fun j' hj' => not_lt.1 fun h => h.not_ge (hmax ⟨j', hj', rfl⟩ h.le)⟩)
  rw [weylDenominator, finprod_mem_eq_one_of_infinite, mul_one]
  convert hinf
  ext β
  simp

end General

/-- Value. In type `A₁` the denominator is `e^ρ - e^(-ρ)`. -/
theorem weylDenominator_typeA1 :
    weylDenominator (typeA 1) = single ![1] 1 - single ![-1] 1 := by
  have hρ : (typeA 1).rho = ![1] := by decide
  have h1 : -(typeA 1).toWeight ![1] = ![-2] := by decide
  rw [weylDenominator, positiveRoots_typeA1, finprod_mem_coe_finset, Finset.prod_singleton, hρ, h1]
  simp [mul_sub, single_mul_single]

/-- Value. In type `A₂` the denominator has six terms, one for each element of the Weyl group. -/
theorem weylDenominator_typeA2 :
    weylDenominator (typeA 2) =
      single ![1, 1] 1 - single ![-1, 2] 1 - single ![2, -1] 1 + single ![-2, 1] 1 +
        single ![1, -2] 1 - single ![-1, -1] 1 := by
  have hρ : (typeA 2).rho = ![1, 1] := by decide
  have h1 : -(typeA 2).toWeight ![1, 1] = ![-1, -1] := by decide
  have h2 : -(typeA 2).toWeight ![0, 1] = ![1, -2] := by decide
  have h3 : -(typeA 2).toWeight ![1, 0] = ![-2, 1] := by decide
  rw [weylDenominator, positiveRoots_typeA2, finprod_mem_coe_finset, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton, hρ, h1, h2, h3]
  simp only [mul_sub, sub_mul, mul_one, one_mul, single_mul_single, Matrix.cons_add_cons,
    Matrix.empty_add_empty]
  norm_num
  abel

end WeylDenominatorSanity

end Published.RootSystem
