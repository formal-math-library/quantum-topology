/-
Proof of the polynomiality of the eigenvalues of Baxter's Q-operators.
-/
import Canon.Lemmas.FurtherNotions.DualCategoryO.CategoryOCase
import Canon.Lemmas.FurtherNotions.DualCategoryO.InverseParameter
import Canon.Lemmas.FurtherNotions.DualCategoryO.InverseTransfer
import Canon.Lemmas.FurtherNotions.DualCategoryO.Prefundamental
import Canon.Lemmas.QuantumAffine.Borel.RMatrixFamily
import Canon.QuantumGroup.TransferMatrixSpectra.Statements

/-!
# Polynomiality of the Baxter Q-operators

The eigenvalues of the transfer matrices of the positive prefundamental representations of the dual
category `O*` on a tensor product of simple modules are one series times polynomials.

## Main results

* `QuantumGroup.QuantumAffine.baxterPolynomiality_proved`.
-/

namespace QuantumGroup

open scoped ModuleCat

namespace QuantumAffine

-- the instances on `ℂ` that the statement uses, which further imports would replace
attribute [local instance 2000] NormedCommRing.toNormedRing NormedField.toNormedCommRing

open FurtherNotions in
/-- **Baxter polynomiality (Frenkel–Hernandez).**

Route: Frenkel–Hernandez's statement by another proof of its key step.  The R-matrix exists and is
unique by Lusztig's characterisation rather than by the factorisation of Khoroshkin–Tolstoy and
Damiani (`existsUnique_quasiRMatrix`, `existsUnique_isRMatrixFamily`).  The modules `L^+_{i,a}` of
`O*` are those whose graded duals are the modules `L^-_{i,a}` of Hernandez–Jimbo
(`exists_isDualPrefundamental`), and their twist is
`FurtherNotions.GradedDual.isGradingTwist_prefundamental`.  Their transfer matrices on `W` are those of
the module `L^+_{i,a}` of category `O` at `q⁻¹` on a twist of `W`
(`FurtherNotions.GradedDual.exists_inverse_parameter`, `IsLoopTwist.transferSeriesMatrix_eq`), a step
that the published proof does not have, and `exists_polynomial_categoryO` does the rest.  There
commutativity comes from the q-characters of the two tensor products, as with the commutative
Grothendieck ring of Hernandez–Jimbo (`commute_transferSeriesMatrix_prefundamental`).  The highest
monomial and the form `m ∏ A^{-1}` of the other monomials (Frenkel–Mukhin) are
`existsUnique_isHighestMonomial` and `exists_isHighestMonomial_factor`; their effect on the series
`f_i` is `baxterSeries_sub_aProduct`.  In place of the grading of the prefundamental module, for
which the published proof uses Damiani's coproduct of the root vectors, and in place of its
reduction to tensor products of thin fundamental modules (Hernandez, Frenkel–Mukhin, with type `E₈`
apart), eigenvalues descend to composition factors (`exists_factor_transferSeriesMatrix`) and on a
simple module polynomiality follows from the cyclicity of the highest tensor
(`exists_polynomial_eigen_prefundamental`).  The series on that tensor is identified with `f_i`
through the TQ relation (`thetaMode_prefundamental_top`) instead of the limit of `T_i(z)`.  The
degree of the polynomial is not part of the statement.

Catalogue: qt-thm-w-polynomiality-of-the-eigenvalues-of-generalised -/
theorem baxterPolynomiality_proved {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (q : ℂˣ) (hC : C.IsSimple) (hq : ¬ IsOfFinOrder q) (h : ℂ) (hh : Complex.exp h = q) :
    (∃! Θ, IsQuasiRMatrix C q Θ) ∧ (∃! R, IsRMatrixFamily C q h R) ∧
    ∀ i : I, (∀ a, ∃ L, IsDualPrefundamental C q i a 1 L) ∧
    (∀ a L₁ L, IsDualPrefundamental C q i 1 1 L₁ → IsDualPrefundamental C q i a 1 L →
      Borel.IsGradingTwist C q a L₁ L) ∧
    ∃ hV : (∀ a L, IsDualPrefundamental C q i a 1 L → ∀ ω, Borel.weightSpace C q L ω ≠ ⊥ →
      ∃ n : I →₀ ℕ,
        ω = Borel.weightCharacter C q fun j => ((1 : ℤˣ) : ℤ) * ∑ i, C.cartan j i * (n i : ℤ)),
    ∀ W : TypeOneModule C q, IsTensorOfSimples C q W →
    ∃ f : PowerSeries ℂ, PowerSeries.constantCoeff f = 1 ∧
    ∀ (L : ℂˣ → ModuleCat.{0} (borel C q)) (hL : ∀ a, IsDualPrefundamental C q i a 1 (L a))
      (D : ℕ) (b : Module.Basis (Fin D) ℂ W),
      (∀ a m m', Commute (transferSeriesMatrix C q hh 1 (L a) (hV a (L a) (hL a)) W b m)
        (transferSeriesMatrix C q hh 1 (L a) (hV a (L a) (hL a)) W b m')) ∧
      (∀ (a : ℂˣ) m, transferSeriesMatrix C q hh 1 (L a) (hV a (L a) (hL a)) W b m =
        (MvPowerSeries.C ((a : ℂ) ^ m) : MvPowerSeries I ℂ) •
          transferSeriesMatrix C q hh 1 (L 1) (hV 1 (L 1) (hL 1)) W b m) ∧
      ∀ (a : ℂˣ) (w : Fin D → AlgebraicClosure (FractionRing (MvPowerSeries I ℂ)))
        (μ : ℕ → AlgebraicClosure (FractionRing (MvPowerSeries I ℂ))), w ≠ 0 →
        (∀ m, ((transferSeriesMatrix C q hh 1 (L a) (hV a (L a) (hL a)) W b m).map
          (algebraMap (MvPowerSeries I ℂ)
            (AlgebraicClosure (FractionRing (MvPowerSeries I ℂ))))).mulVec w = μ m • w) →
        ∃ Q : Polynomial (AlgebraicClosure (FractionRing (MvPowerSeries I ℂ))),
          PowerSeries.mk μ =
            PowerSeries.rescale
              (algebraMap ℂ (AlgebraicClosure (FractionRing (MvPowerSeries I ℂ))) a)
              (f.map (algebraMap ℂ (AlgebraicClosure (FractionRing (MvPowerSeries I ℂ)))) *
                (Q : PowerSeries (AlgebraicClosure (FractionRing (MvPowerSeries I ℂ))))) := by
  obtain ⟨hfin, hsimple, i₁, hi₁⟩ := hC
  have hcoprime : Finset.univ.gcd C.d = 1 :=
    Nat.dvd_one.1 (hi₁ ▸ Finset.gcd_dvd (Finset.mem_univ i₁))
  have hqq : q * q⁻¹ = 1 := mul_inv_cancel q
  have hqq' : q⁻¹ * q = 1 := inv_mul_cancel q
  have hq' : ¬ IsOfFinOrder q⁻¹ := by rwa [isOfFinOrder_inv_iff]
  have hh' : Complex.exp (-h) = (q⁻¹ : ℂˣ) := by
    rw [Complex.exp_neg, hh, Units.val_inv_eq_inv_val]
  refine ⟨existsUnique_quasiRMatrix hfin hsimple hq,
    existsUnique_isRMatrixFamily hfin hsimple hq hh, fun i =>
      ⟨fun a => GradedDual.exists_isDualPrefundamental hfin hsimple hq i a 1,
        fun a L₁ L h₁ hL => GradedDual.isGradingTwist_prefundamental hfin hsimple hq h₁
          (by rwa [one_mul]), fun a L hL ω hω => ?_, fun W hW => ?_⟩⟩
  · obtain ⟨n, hn⟩ := GradedDual.exists_weightCharacter_eq hfin hsimple hq hL hω
    exact ⟨n, by simpa using hn⟩
  -- the modules at the inverse parameter
  obtain ⟨e₀, f₀, hpair⟩ := Loop.exists_nodeZeroPair hfin hsimple hq'
  obtain ⟨τ, hτ⟩ := GradedDual.exists_isLoopTwist hqq hqq' hfin hsimple hq' hpair
  obtain ⟨W', e, he⟩ := hτ.exists_module W
  obtain ⟨f, hf, H⟩ := exists_polynomial_categoryO hfin hsimple hcoprime hq' hh' i
    (hτ.isTensorOfSimples he hfin hsimple hq' hW)
  refine ⟨f, hf, fun L hL D b => ?_⟩
  choose L' hO hs htr using fun a =>
    GradedDual.exists_inverse_parameter hfin hsimple hq hqq hqq' (hL a)
  have hV' : ∀ a ω, Borel.weightSpace C q⁻¹ (L' a) ω ≠ ⊥ → ∃ n : I →₀ ℕ,
      ω = Borel.weightCharacter C q⁻¹ fun j => ((-1 : ℤˣ) : ℤ) * ∑ i, C.cartan j i * (n i : ℤ) :=
    fun a ω hω => by
    obtain ⟨n, rfl⟩ :=
      GarsideBaxter.Transfer.isBelowZero_prefundamental hfin hsimple hq' (hs a) ω hω
    exact ⟨n, by simp [GarsideBaxter.Transfer.neg_toWeight_eq]⟩
  have hser : ∀ a hV m, transferSeriesMatrix C q hh 1 (L a) hV W b m =
      transferSeriesMatrix C q⁻¹ hh' (-1) (L' a) (hV' a) W' (b.map e) m := fun a hV m =>
    hτ.transferSeriesMatrix_eq hfin hsimple hq hh hh' (htr a) he hV (hV' a) b m
  simp only [hser]
  exact H L' (fun a => ⟨hO a, hs a⟩) hV' D (b.map e)

end QuantumAffine

end QuantumGroup
