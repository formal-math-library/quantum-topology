import Canon.Other.Proofs.Lemmas.Skein.MarkedStrands.Window
import Mathlib.Algebra.CharP.Two

/-!
# The state sum of a resolution

In characteristic two the state sums of a crossing and of its two smoothings add up to zero: for
each choice of senses at the four exits that occurs, exactly two of the three shapes allow it and
their orientations with these senses correspond, with equal weights.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {φ : EuclideanSpace ℝ (Fin 2) → S.carrier} {K : Type*} [CommRing K]
  (z : Bool → S.carrier → K)

/-- The part of the state sum with given senses at the exits of a window. -/
def exitSum (φ : EuclideanSpace ℝ (Fin 2) → S.carrier) (X : CurveDiagram S) (σ : Fin 4 → Bool) :
    K :=
  ∑ ε ∈ Finset.univ.filter fun ε => exitSign φ X ε = σ, Strands.weight z X.toStrands ε

lemma sum_exitSum (X : CurveDiagram S) :
    ∑ σ, exitSum z φ X σ = CurveDiagram.stateSum z X :=
  Finset.sum_fiberwise _ _ _

variable {P P' : PairShape} {X Y : CurveDiagram S}

lemma exitSum_eq_zero (hφ : IsPlanarWindow S φ) (hX : HasShape φ P X) {σ : Fin 4 → Bool}
    (hσ : ¬Compatible P σ) : exitSum z φ X σ = 0 :=
  Finset.sum_eq_zero fun ε hε =>
    absurd ((Finset.mem_filter.1 hε).2 ▸ hX.compatible hφ ε) hσ

/-- Shapes that both allow given senses at the exits have equal sums with these senses. -/
lemma exitSum_eq (hφ : IsPlanarWindow S φ) (hX : HasShape φ P X) (hY : HasShape φ P' Y)
    (hXY : Y.image \ φ '' modelSquare = X.image \ φ '' modelSquare) {σ : Fin 4 → Bool}
    (hσ : Compatible P σ) (hσ' : Compatible P' σ) : exitSum z φ X σ = exitSum z φ Y σ := by
  refine Finset.sum_bij' (fun ε _ => Y.toStrands.pullback (windowForward φ X P' ε))
    (fun ε _ => X.toStrands.pullback (windowForward φ Y P ε)) (fun ε hε => ?_) (fun ε hε => ?_)
    (fun ε hε => ?_) (fun ε hε => ?_) (fun ε hε => ?_) <;>
    obtain rfl := (Finset.mem_filter.1 hε).2
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, exitSign_pullback hφ hX hY hXY hσ'⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, exitSign_pullback hφ hY hX hXY.symm hσ⟩
  · exact pullback_windowForward hφ hX hY hXY hσ'
  · exact pullback_windowForward hφ hY hX hXY.symm hσ
  · refine (Strands.weight_eq z (endForward_pullback hφ hX hY hXY hσ') ?_).symm
    have h := endForward_pullback hφ hY hX hXY.symm (ε := Y.toStrands.pullback
      (windowForward φ X P' ε)) (by rwa [exitSign_pullback hφ hX hY hXY hσ'])
    rwa [pullback_windowForward hφ hX hY hXY hσ'] at h

open Classical in
lemma compatible_cases (σ : Fin 4 → Bool) :
    (Compatible crossingPairShape σ ∧ Compatible smoothingPairShapeA σ ∧
      ¬Compatible smoothingPairShapeB σ) ∨
    (Compatible crossingPairShape σ ∧ ¬Compatible smoothingPairShapeA σ ∧
      Compatible smoothingPairShapeB σ) ∨
    (¬Compatible crossingPairShape σ ∧ Compatible smoothingPairShapeA σ ∧
      Compatible smoothingPairShapeB σ) ∨
    (¬Compatible crossingPairShape σ ∧ ¬Compatible smoothingPairShapeA σ ∧
      ¬Compatible smoothingPairShapeB σ) := by
  simp only [Compatible, Fin.forall_fin_two, crossingPairShape, smoothingPairShapeA,
    smoothingPairShapeB, smoothingPairShape, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> decide

/-- In characteristic two the state sum of a crossing is the sum of those of its smoothings. -/
theorem CurveDiagram.IsResolution.stateSum [CharP K 2] {D DA DB : CurveDiagram S}
    (h : CurveDiagram.IsResolution φ D DA DB) :
    CurveDiagram.stateSum z D = CurveDiagram.stateSum z DA + CurveDiagram.stateSum z DB := by
  obtain ⟨hφ, hD, hA, hB, hA', hB'⟩ := h
  have hD : HasShape φ crossingPairShape D := hD
  have hA : HasShape φ smoothingPairShapeA DA := by rwa [HasShape, shape_smoothingPairShapeA]
  have hB : HasShape φ smoothingPairShapeB DB := by rwa [HasShape, shape_smoothingPairShapeB]
  rw [← sum_exitSum z (φ := φ), ← sum_exitSum z (φ := φ), ← sum_exitSum z (φ := φ),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases compatible_cases σ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [exitSum_eq z hφ hD hA hA' h1 h2, exitSum_eq_zero z hφ hB h3, add_zero]
  · rw [exitSum_eq z hφ hD hB hB' h1 h3, exitSum_eq_zero z hφ hA h2, zero_add]
  · rw [exitSum_eq_zero z hφ hD h1, exitSum_eq z hφ hA hB (hB'.trans hA'.symm) h2 h3,
      CharTwo.add_self_eq_zero]
  · rw [exitSum_eq_zero z hφ hD h1, exitSum_eq_zero z hφ hA h2, exitSum_eq_zero z hφ hB h3,
      add_zero]

end Canon.MarkedSurface
