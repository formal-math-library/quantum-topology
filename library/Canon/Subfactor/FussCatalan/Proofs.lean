/-
The homomorphisms of the Fuss–Catalan algebras onto the algebras of Jones projections.
-/
import Canon.Lemmas.Subfactor.Intermediate.Generation
import Canon.Lemmas.Subfactor.Intermediate.Tower
import Canon.Subfactor.FussCatalan.Statements

/-!
# Proofs: intermediate subfactors and the Fuss–Catalan algebras

The index is multiplicative, the intermediate tower is built step by step along a Jones tower,
its projections have the relations of the block generators and a Markov trace, and so the
algebras of diagrams map onto the algebras they generate.
-/

open scoped ENNReal
open PlanarAlgebraB TemperleyLiebB

universe u v

namespace Subfactor

/-- The Jones projections of an intermediate subfactor generate the Fuss–Catalan algebra.

Route: the source refers to Bisch and Jones for the proof.  The index is multiplicative by
`Intermediate.jonesIndex_eq_sq`.  The basic construction in the presence of an intermediate
subfactor is `Intermediate.exists_tower`; every such tower gives a sequence of block projections by
`Intermediate.exists_isSequence_of_isIntermediateTower`, and these lie in the relative commutants by
`Intermediate.e_f_mem_relativeCommutant`.  The diagrams with one or two arcs generate the algebras
of diagrams (`Intermediate.wordAlg_normGen_eq_top`), with the relations and the Markov trace of the
projections (`Intermediate.blockRelations`, `Intermediate.tr_e_one_eq`), and so there is exactly one
homomorphism (`Intermediate.BlockRelations.exists_hom`).
Departure: no presentation of the algebra of diagrams by generators and relations; the homomorphism
and its kernel come from the traces of words (`Intermediate.existsUnique_hom_jonesProjections`). -/
theorem exists_fussCatalan_hom_jonesProjections_proved {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (N P M : VonNeumannAlgebra H)
    (hN : N.IsIIOneFactor) (hP : P.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNP : N ≤ P)
    (hPM : P ≤ M) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hPN : VonNeumannAlgebra.jonesIndex N P = ENNReal.ofReal (b ^ 2))
    (hMP : VonNeumannAlgebra.jonesIndex P M = ENNReal.ofReal (a ^ 2)) :
    VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal ((a * b) ^ 2) ∧
    (∃ (B : Type u) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
      (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ) (Q : ℕ → StarSubalgebra ℂ B)
      (f : ℕ → B), IsJonesTower N M T e tr ∧ IsIntermediateTower N P M T e tr Q f) ∧
    ∀ (B : Type v) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
      (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ) (Q : ℕ → StarSubalgebra ℂ B)
      (f : ℕ → B), IsJonesTower N M T e tr → IsIntermediateTower N P M T e tr Q f →
      (∀ j, 1 ≤ j →
        e j ∈ relativeCommutant (T 0) (T (j + 1)) ∧ f j ∈ relativeCommutant (T 0) (T (j + 1))) ∧
      ∃ π : ∀ n, FussCatalan ℂ ![(b : ℂ), (a : ℂ)] n →ₐ[ℂ] B,
        ∀ n, 1 ≤ n →
          StarAlgebra.adjoin ℂ {x | ∃ j, 1 ≤ j ∧ j < n ∧ (x = e j ∨ x = f j)} ≤
            relativeCommutant (T 0) (T n) ∧
          (∀ x, π n (FussCatalan.adjoint ![(b : ℂ), (a : ℂ)] n x) = star (π n x)) ∧
          (∀ (j : ℕ) (hj : 1 ≤ j) (hjn : j < n),
            π n (FussCatalan.blockGen ![(b : ℂ), (a : ℂ)] n j 2 hj hjn le_rfl) =
                ((a * b : ℝ) : ℂ) • e j ∧
              π n (FussCatalan.blockGen ![(b : ℂ), (a : ℂ)] n j 1 hj hjn one_le_two) =
                ((if Odd j then a else b : ℝ) : ℂ) • f j) ∧
          (∀ π' : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] n →ₐ[ℂ] B,
            (∀ x, π' (FussCatalan.adjoint ![(b : ℂ), (a : ℂ)] n x) = star (π' x)) →
            (∀ (j : ℕ) (hj : 1 ≤ j) (hjn : j < n),
              π' (FussCatalan.blockGen ![(b : ℂ), (a : ℂ)] n j 2 hj hjn le_rfl) =
                  ((a * b : ℝ) : ℂ) • e j ∧
                π' (FussCatalan.blockGen ![(b : ℂ), (a : ℂ)] n j 1 hj hjn one_le_two) =
                  ((if Odd j then a else b : ℝ) : ℂ) • f j) →
            π' = π n) ∧
          (π n).range =
            (StarAlgebra.adjoin ℂ {x | ∃ j, 1 ≤ j ∧ j < n ∧ (x = e j ∨ x = f j)}).toSubalgebra ∧
          (∀ x, tr (π n x) =
            (((a * b : ℝ) : ℂ) ^ n)⁻¹ * FussCatalan.markovTrace ![(b : ℂ), (a : ℂ)] n x) ∧
          (∀ x, π (n + 1) (FussCatalan.incl ![(b : ℂ), (a : ℂ)] n x) = π n x) ∧
          (∀ x, π n x = 0 ↔ ∀ y, FussCatalan.markovTrace ![(b : ℂ), (a : ℂ)] n (x * y) = 0) ∧
          ((∀ x, (∀ y, FussCatalan.markovTrace ![(b : ℂ), (a : ℂ)] n (x * y) = 0) → x = 0) →
            Function.Injective (π n)) := by
  refine ⟨Intermediate.jonesIndex_eq_sq hN hP hM hNP hPM hPN hMP,
    Intermediate.exists_tower hN hP hM hNP hPM ha hb hPN hMP, ?_⟩
  intro B _ _ _ _ T e tr Q f hJ hI
  obtain ⟨ρ, hs, hρ⟩ :=
    Intermediate.exists_isSequence_of_isIntermediateTower hP ha hb hPN hMP hJ hI
  exact ⟨fun j hj => Intermediate.e_f_mem_relativeCommutant hJ.isAlgebraic hs hj,
    (Intermediate.blockRelations ha hb).exists_hom ha hb hJ.isAlgebraic hs
      (Intermediate.tr_e_one_eq hP hNP hPM hPN hMP hJ) (funext hρ)⟩

end Subfactor
