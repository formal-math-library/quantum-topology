import Canon.Subfactor.PimsnerPopa.Statements
import Canon.Lemmas.FurtherNotions.KosakiIndex.Multiplicative
import Canon.Lemmas.Subfactor.BridgeTransfer
import Canon.Lemmas.Subfactor.IndexMultiplicative

/-!
# Proof: the index is multiplicative and detects equality
-/

open scoped ENNReal

namespace Subfactor

universe u

/-- **Multiplicativity of the index.**

Route: the source states the result without proof. Kosaki's operator-valued weight `E⁻¹` exists and
is unique (`FurtherNotions.kosakiIndex.isInverseWeight_inverseWeight`,
`FurtherNotions.kosakiIndex.IsInverseWeight.eq_inverseWeight`), and for a finite quasi-basis `b` of
Watatani its value at `1` is `∑ i, b i * star (b i)`
(`FurtherNotions.kosakiIndex.inverseWeight_eq_rowForm`); between factors a finite index gives such a
basis (`FurtherNotions.kosakiIndex.exists_isQuasiBasis`), so Kosaki's index is the index from finite
bases (`FurtherNotions.kosakiIndex_eq_kosakiIndex`). For the latter the proof is the computation with
bases: the scalar `∑ i, b i * star (b i)` does not depend on the basis and is `1` only for `N = M`
(`Subfactor.quasiBasisIndex_eq_one_iff`), and the products `c j * b i` of bases for `F` and `E` form
a basis for `E ∘ F`, while a basis for `E ∘ F` yields bases for `E` and, the centre of `M` being
trivial, for `F` (`Subfactor.quasiBasisIndex_comp`). Departures: the index is not multiplied through
Kosaki's equation `(E ∘ F)⁻¹ = F⁻¹ ∘ E⁻¹`; for factors of type II₁ the Jones index, defined as the
Hattori–Stallings rank of the module, is not treated through coupling constants as in Jones' paper
but identified with the index of the trace-preserving conditional expectation
(`Subfactor.jonesIndex_eq_quasiBasisIndex_traceExpectation`), using that a finite Jones index gives
a finite Pimsner–Popa basis of that expectation
(`VonNeumannAlgebra.exists_isQuasiBasis_of_jonesIndex_ne_top`), uniqueness of the trace of a factor
(`VonNeumannAlgebra.IsTrace.eq_of_isFactor`) and transitivity of the trace-preserving expectations
(`VonNeumannAlgebra.IsTrace.traceExpectation_traceExpectation`). -/
theorem index_eq_one_iff_and_index_mul_proved (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] :
    (∀ N M : VonNeumannAlgebra H, N.IsIIOneFactor → M.IsIIOneFactor → N ≤ M →
        (VonNeumannAlgebra.jonesIndex N M = 1 ↔ N = M)) ∧
      (∀ N M P : VonNeumannAlgebra H, N.IsIIOneFactor → M.IsIIOneFactor → P.IsIIOneFactor →
        N ≤ M → M ≤ P →
        VonNeumannAlgebra.jonesIndex N P =
          VonNeumannAlgebra.jonesIndex M P * VonNeumannAlgebra.jonesIndex N M) ∧
      (∀ (N M : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H)),
        N.IsFactorB → M.IsFactorB → N ≤ M →
        IsExpectation N M E → IsNormalOn M E → IsFaithfulOn M E →
        (FurtherNotions.kosakiIndex N M E = 1 ↔ N = M)) ∧
      ∀ (N M P : VonNeumannAlgebra H) (E F : (H →L[ℂ] H) → (H →L[ℂ] H)),
        N.IsFactorB → M.IsFactorB → P.IsFactorB → N ≤ M → M ≤ P →
        IsExpectation N M E → IsNormalOn M E → IsFaithfulOn M E →
        IsExpectation M P F → IsNormalOn P F → IsFaithfulOn P F →
        FurtherNotions.kosakiIndex N P (E ∘ F) =
          FurtherNotions.kosakiIndex M P F * FurtherNotions.kosakiIndex N M E := by
  have hbasis : ∀ (N M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ), N.IsFactorB →
      M.IsFactorB → N ≤ M → M.IsTrace τ → VonNeumannAlgebra.jonesIndex N M ≠ ⊤ →
      ∃ (n : ℕ) (b : Fin n → H →L[ℂ] H),
        IsQuasiBasis M (VonNeumannAlgebra.traceExpectation N τ) b :=
    fun N M τ _ hM hNM hτ h =>
      VonNeumannAlgebra.exists_isQuasiBasis_of_jonesIndex_ne_top hM hNM hτ h
  refine ⟨fun N M hN hM hNM => ?_, fun N M P hN hM hP hNM hMP => ?_,
    fun N M E hN hM _ hE hn hf => FurtherNotions.kosakiIndex_eq_one_iff hN hM hE hn hf,
    fun N M P E F hN hM hP _ _ hE hnE hfE hF hnF hfF =>
      FurtherNotions.kosakiIndex_comp hN hM hP hE hnE hfE hF hnF hfF⟩
  · obtain ⟨τ, hτ⟩ := hM.2.2
    exact jonesIndex_eq_one_iff_of_basis hbasis hN.1 hM.1 hNM hτ
  · obtain ⟨τ, hτ⟩ := hP.2.2
    exact jonesIndex_mul_of_basis hbasis hN.1 hM.1 hP.1 hNM hMP hτ

end Subfactor
