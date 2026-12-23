import Canon.Lemmas.Links3.FusionCategory.BraidingExt
import Canon.Published3.FusionCategory.BraidedCategory
import Canon.Published3.FusionCategory.FSymbolBraiding.Sanity
import Canon.Published3.FusionCategory.StandardBases.Sanity

/-!
# Tests for the braiding of the fusion category of F-symbols

* The R-symbols of the category in its standard bases are the given ones, for the exchange as for
  the clockwise exchange.
* Every braiding of the category has exactly one system of R-symbols.
* The Fibonacci category is an example. Its braiding is not symmetric.
-/

namespace Published3.BraidedCategorySanity

universe v u

open CategoryTheory MonoidalCategory

section General

variable {k : Type v} [CommRing k] {S : Type u} [Fintype S] [DecidableEq S] {T : FSymbolSystem k S}

/-- In the standard bases the category has the given R-symbols. -/
theorem hasRSymbols (β : T.Braiding) :
    letI := β.braidedCategory
    T.standardBases.HasRSymbols β.R :=
  FusionMat.vec_braidHom β.N_comm β.R

/-- The clockwise exchange multiplies the basis vectors by the scalars `RInv`. -/
theorem v_braiding_inv (β : T.Braiding) (a b c : S) :
    letI := β.braidedCategory
    T.standardBases.v a b c ≫ (β_ (T.standardBases.X b) (T.standardBases.X a)).inv =
      β.RInv a b c • T.standardBases.v b a c :=
  FusionMat.vec_braidHom β.N_comm β.RInv a b c

/-- A braiding of a system of F-symbols is determined by its R-symbols. -/
theorem eq_of_R_eq {β β' : T.Braiding} (h : β.R = β'.R) : β = β' := by
  have h' : β.RInv = β'.RInv := by
    funext a b c
    by_cases hN : T.N a b c
    · have h1 := β.R_mul_RInv b a c (β.N_comm a b c hN)
      have h2 := β'.R_mul_RInv b a c (β.N_comm a b c hN)
      rw [← h] at h2
      calc β.RInv a b c = β.RInv a b c * (β.R b a c * β'.RInv a b c) := by rw [h2, mul_one]
        _ = β.R b a c * β.RInv a b c * β'.RInv a b c := by ring
        _ = β'.RInv a b c := by rw [h1, one_mul]
    · rw [not_not.1 (mt (β.RInv_support a b c) hN), not_not.1 (mt (β'.RInv_support a b c) hN)]
  cases β
  cases β'
  cases h
  cases h'
  rfl

/-- Every braiding of the category is given by exactly one system of R-symbols. -/
theorem existsUnique_braiding [Nontrivial k] (b : BraidedCategory T.MatrixCat) :
    ∃! β : T.Braiding, β.braidedCategory = b := by
  obtain ⟨β, hβ⟩ : ∃ β : T.Braiding, T.standardBases.HasRSymbols β.R := by
    have h := FSymbolBraidingSanity.exists_braiding T.standardBases T.exists_exactPairing
    rwa [StandardBasesSanity.fSymbolSystem_standardBases] at h
  refine ⟨β, ?_, fun β' hβ' => eq_of_R_eq ?_⟩
  · refine FSymbol.Realization.Generates.braidedCategory_ext (R := T.standardBases.toRealization)
      (FusionMat.realization_generates T.coherent) fun a b c => ?_
    exact (hasRSymbols β a b c).trans (hβ a b c).symm
  · subst hβ'
    let _ := β'.braidedCategory
    funext a b c
    by_cases hN : T.N a b c
    · exact RSymbolsSanity.eq_of_hasRSymbols (hasRSymbols β') hβ hN
    · rw [not_not.1 (mt (β.R_support a b c) hN), not_not.1 (mt (β'.R_support a b c) hN)]

end General

/-! ### The Fibonacci category -/

section Fibonacci

open FSymbol.Fibonacci FSymbolSystemSanity

/-- The Fibonacci category has a braiding in which the exchange of two particles multiplies by `ζ⁶`
for `ζ = e^{πi/5}` when their total charge is the vacuum, and by `ζ³` when it is a particle. -/
theorem exists_fibonacci : ∃ β : (fibonacci complexDatum).Braiding,
    β.R 1 1 0 = zeta ^ 6 ∧ β.R 1 1 1 = zeta ^ 3 := by
  have h : ∃ β : ((fibonacci complexDatum).standardBases.fSymbolSystem
      (fibonacci complexDatum).exists_exactPairing).Braiding,
      β.R 1 1 0 = zeta ^ 6 ∧ β.R 1 1 1 = zeta ^ 3 :=
    FSymbolBraidingSanity.fibonacci (fibonacci complexDatum).standardBases rfl
      (fibonacci complexDatum).exists_exactPairing
  rwa [StandardBasesSanity.fSymbolSystem_standardBases] at h

/-- The scalar `ζ⁶` is not its own inverse. -/
theorem zeta_pow_six_mul_self_ne_one : zeta ^ 6 * zeta ^ 6 ≠ 1 := by
  intro h4
  have h5 : zeta ^ 2 = 1 := by
    linear_combination h4 - zeta ^ 2 * (zeta ^ 5 - 1) * zeta_pow_five
  have h6 : (5 : ℂ) = 0 := by
    linear_combination (3 + 2 * zeta) * zeta_cyclotomic -
      ((3 + 2 * zeta) * (zeta ^ 2 - zeta + 2) - 4) * h5
  norm_num at h6

/-- This braiding is not symmetric. -/
theorem not_symmetric_fibonacci (β : (fibonacci complexDatum).Braiding)
    (h : β.R 1 1 0 = zeta ^ 6) :
    letI := β.braidedCategory
    ¬ ∀ X Y : (fibonacci complexDatum).MatrixCat, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  let _ := β.braidedCategory
  intro hs
  have h1 := RSymbolsSanity.v_comp_braiding_comp_braiding (hasRSymbols β) 1 1 0
  rw [hs, Category.comp_id, h] at h1
  have h2 := congrArg (fun f => (fibonacci complexDatum).standardBases.coeff 0
    (f ≫ (fibonacci complexDatum).standardBases.w 1 1 0)) h1
  have h3 := (fibonacci complexDatum).standardBases.v_w 1 1 0 (show fusion 1 1 0 by decide)
  refine zeta_pow_six_mul_self_ne_one ?_
  simpa only [Linear.smul_comp, h3, FSymbol.Realization.coeff_smul_id,
    FSymbol.Realization.coeff_id] using h2.symm

end Fibonacci

end Published3.BraidedCategorySanity
