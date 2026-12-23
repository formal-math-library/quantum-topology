import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FreeCompositionSeparation

/-!
# The second quotient of `A₃ * A₄` is not `A₃ * A₄`

In a free composition the relative commutants contain only the words of the intermediate tower. An
element of the fourth one that is no such word, as in the flip quotient, separates the standard
invariant from that of every free composition of the same indices.

## Main results

* `FarTopology.Subfactor.FreeComposition.IsFreeComposition.false_of_not_word`
-/

open VonNeumannAlgebra (jonesIndex)
open Subfactor SmallIndexSubfactors

universe u v

namespace FarTopology.Subfactor

/-- **An element that is no word separates from the free compositions.** -/
theorem FreeComposition.IsFreeComposition.false_of_not_word {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {N M : VonNeumannAlgebra H}
    {P Q R : VonNeumannAlgebra K} {a b : ℝ} (hfree : FreeComposition.IsFreeComposition a b N M)
    (ha : 0 < a) (hb : 0 < b) (hP : P.IsIIOneFactor) (hQ : Q.IsIIOneFactor) (hR : R.IsIIOneFactor)
    (hPQ : P ≤ Q) (hQR : Q ≤ R) (hiPQ : jonesIndex P Q = ENNReal.ofReal (b ^ 2))
    (hiQR : jonesIndex Q R = ENNReal.ofReal (a ^ 2)) {n : ℕ}
    (hw : ∀ (B : Type u) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
      (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ) (S : ℕ → StarSubalgebra ℂ B)
      (f : ℕ → B), IsJonesTower P R T e tr → IsIntermediateTower P Q R T e tr S f →
        ∃ q z : B, (∀ k, 1 ≤ k → k < n → q * f k = 0) ∧
          z ∈ relativeCommutant (T 0) (T n) ∧ ∀ c : ℂ, q * z ≠ c • q) :
    ¬ HaveIsomorphicStandardInvariants N M P R := fun hiso => by
  obtain ⟨B, _, _, _, _, T, e, tr, S, f, hJ, hI⟩ :=
    Intermediate.exists_tower hP hQ hR hPQ hQR ha hb hiPQ hiQR
  obtain ⟨q, z, hq, hz, hne⟩ := hw B T e tr S f hJ hI
  obtain ⟨c, hc⟩ := hfree.exists_mul_eq_smul ha hb hQ hiPQ hiQR hJ hI hiso hq hz
  exact hne c hc

end FarTopology.Subfactor
