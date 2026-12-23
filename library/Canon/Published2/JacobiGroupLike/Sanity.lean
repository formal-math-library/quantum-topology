/-
Tests for semigroup-like series of Jacobi diagrams.
-/
import Canon.Kontsevich.Combinatorial.Associator
import Canon.Lemmas.Jacobi.LegCount
import Canon.Published2.JacobiGroupLike
import Canon.Published3.Jacobi.TangleCoproduct.Sanity

/-!
# Tests for semigroup-like series of Jacobi diagrams

* The image of a group-like series of chord diagrams, such as the exponential of a chord, is
  semigroup-like, and so is the empty diagram. The sum of the empty diagram and one chord is not.
-/

noncomputable section

namespace Published2.JacobiGroupLike.Sanity

open Jacobi TensorProduct TangleSpace TangleDiagram Published3 TangleCoproductSanity
open Jacobi.SmallDiagram (strandChord)

variable (R : Type*) [CommRing R] {S : Type} (κ : S → SiteKind)
  (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk)

open SkeinStructure.LoopExpansion in
/-- Property. The image of a group-like series of chord diagrams is semigroup-like. -/
theorem isSemigroupLike_strandClass {ι : Type} [DecidableEq ι] {κ : ι → SiteKind}
    (h : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle)
    (hκ : ∀ i, κ i ≠ SiteKind.circledAsterisk) {Z : StrandChord.CompletedChordAlgebra R ι}
    (hZ : StrandChord.IsGroupLike Z) :
    IsSemigroupLike hκ ⟨fun d => strandClass R κ h (GradedCompletion.component _ d Z),
      fun d => strandClass_mem_degreePart R κ h (GradedCompletion.component_mem d Z)⟩ := fun d => by
  change tangleCoproduct R κ hκ (strandClass R κ h _) = _
  rw [tangleCoproduct_strandClass, hZ.comul_component, map_sum]
  exact Finset.sum_congr rfl fun p _ => TensorProduct.map_tmul ..

variable {R κ} {x : GradedCompletion.space (degreePart R κ)}

/-- Example. The series with the empty diagram as its only term is semigroup-like. -/
theorem isSemigroupLike_of_empty (h₀ : x.1 0 = of R κ (empty S)) (h : ∀ d, x.1 (d + 1) = 0) :
    IsSemigroupLike hκ x := by
  rintro (_ | d)
  · simp [h₀, tangleCoproduct_empty]
  · rw [h, map_zero]
    refine (Finset.sum_eq_zero fun p hp => ?_).symm
    obtain ⟨_ | i, _ | j⟩ := p
    · simp at hp
    all_goals simp [h]

/-- Non-example. A chord in degree one cannot be the only term besides the empty diagram. -/
theorem not_isSemigroupLike_of_chord [Nontrivial R] [DecidableEq S] {a b : S}
    (h₁ : x.1 1 = of R κ (strandChord a b)) (h₂ : x.1 2 = 0) : ¬ IsSemigroupLike hκ x := fun h => by
  have h₃ : of R κ (strandChord a b) ⊗ₜ[R] of R κ (strandChord a b) = 0 := by
    simpa [h₁, h₂, Finset.Nat.antidiagonal_succ] using (h 2).symm
  have h₄ := congrArg (TensorProduct.lift ((LinearMap.mul R R).compl₁₂ (legCount R κ fun _ => 1)
    (legCount R κ fun _ => 1))) h₃
  rw [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, map_zero, legCount_of,
    if_pos (show Fintype.card (strandChord a b).V = 0 from rfl)] at h₄
  exact one_ne_zero ((one_mul _).symm.trans h₄)

end Published2.JacobiGroupLike.Sanity

end
