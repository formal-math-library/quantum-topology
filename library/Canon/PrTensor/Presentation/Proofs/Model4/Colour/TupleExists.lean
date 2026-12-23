import Canon.PrTensor.Presentation.Proofs.Model4.Colour.CanonicalTupling
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.EmptyPairing

/-!
# Canonical tuplings exist

Complete spans at the colours and pairings of them, completed by trivial spans at the empty colours
and copowers for the pairings with an empty part, make a canonical tupling with the given planes at
the single points.

## Main results

* `BraidedDualizability.BrTensModel.PlaneTupling.exists_isCanonical_of_isComplete`.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel TensModel.UnitVect TensModel.UnitVect.Copower

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {B : Fin m → Plane k P Q} {T U W : Fin m → Bool}

namespace PlanePairing

/-- A first part that is empty and has the trivial span leaves the copower pairing. -/
theorem exists_emptyLeft (span : ∀ S, PlaneSpan B S) (d : IsColourSum T U W)
    (hT : IsColourEmpty T) (e : span T = PlaneSpan.trivial B hT) :
    ∃ π : PlanePairing d (span T) (span U) (span W),
      (∀ p q g, HEq (π.rowPairing p q g) (CollageSpan.emptyLeftPairing hT
        ((span U).rowSpan p q g) (fun i j h ↦ copower (((span U).plane.row p q g).hom i j h))
          (hT.sum U))) ∧
      ∀ i j h, HEq (π.colPairing i j h) (CollageSpan.emptyLeftPairing hT
        ((span U).colSpan i j h) (fun p q g ↦ copower (((span U).plane.col i j h).hom p q g))
          (hT.sum U)) := by
  obtain rfl : W = U := funext fun x ↦ by rw [(d x).2, hT x, Bool.false_or]
  generalize span T = X at e ⊢
  subst e
  exact ⟨emptyLeft hT (span W) (fun i j h p q g ↦ copower (((span W).plane.row p q g).hom i j h)) d,
    fun _ _ _ ↦ HEq.rfl, fun _ _ _ ↦ HEq.rfl⟩

/-- A second part that is empty and has the trivial span leaves the copower pairing. -/
theorem exists_emptyRight (span : ∀ S, PlaneSpan B S) (d : IsColourSum T U W)
    (hU : IsColourEmpty U) (e : span U = PlaneSpan.trivial B hU) :
    ∃ π : PlanePairing d (span T) (span U) (span W),
      (∀ p q g, HEq (π.rowPairing p q g) (CollageSpan.emptyRightPairing hU
        ((span T).rowSpan p q g) (fun i j h ↦ rightCopower (((span T).plane.row p q g).hom i j h))
          (hU.sum T).symm)) ∧
      ∀ i j h, HEq (π.colPairing i j h) (CollageSpan.emptyRightPairing hU
        ((span T).colSpan i j h) (fun p q g ↦ rightCopower (((span T).plane.col i j h).hom p q g))
          (hU.sum T).symm) := by
  obtain rfl : W = T := funext fun x ↦ by rw [(d x).2, hU x, Bool.or_false]
  generalize span U = X at e ⊢
  subst e
  exact ⟨emptyRight hU (span W)
    (fun i j h p q g ↦ rightCopower (((span W).plane.row p q g).hom i j h)) d,
    fun _ _ _ ↦ HEq.rfl, fun _ _ _ ↦ HEq.rfl⟩

end PlanePairing

/-- If the colours have complete spans and these have pairings, there is a canonical tupling with
the given planes at the single points. -/
theorem PlaneTupling.exists_isCanonical_of_isComplete
    (exists_isComplete : ∀ S : Fin m → Bool, ¬ IsColourEmpty S → ∃ X : PlaneSpan B S,
      X.IsComplete ∧ ∀ a, S a = true → (∀ s, S s = true → s = a) → X.plane = B a)
    (exists_planePairing : ∀ {T U W : Fin m → Bool} (d : IsColourSum T U W) {X : PlaneSpan B T}
      {Y : PlaneSpan B U} {Z : PlaneSpan B W}, X.IsComplete → Y.IsComplete → Z.IsComplete →
      Nonempty (PlanePairing d X Y Z)) :
    ∃ M : PlaneTupling B, M.IsCanonical ∧ ∀ S a, S a = true → (∀ s, S s = true → s = a) →
      (M.span S).plane = B a := by
  have hs : ∀ S : Fin m → Bool, ∃ X : PlaneSpan B S,
      (∀ hS : IsColourEmpty S, X = PlaneSpan.trivial B hS) ∧
        (¬ IsColourEmpty S → X.IsComplete) ∧
          ∀ a, S a = true → (∀ s, S s = true → s = a) → X.plane = B a := fun S ↦ by
    by_cases hS : IsColourEmpty S
    · exact ⟨PlaneSpan.trivial B hS, fun _ ↦ rfl, fun h ↦ absurd hS h,
        fun a ha _ ↦ Bool.noConfusion ((hS a).symm.trans ha)⟩
    · obtain ⟨X, hX, h⟩ := exists_isComplete S hS
      exact ⟨X, fun h' ↦ absurd h' hS, fun _ ↦ hX, h⟩
  choose span h₀ h₁ h₂ using hs
  have hp : ∀ {T U W : Fin m → Bool} (d : IsColourSum T U W),
      ∃ π : PlanePairing d (span T) (span U) (span W),
        (∀ hT : IsColourEmpty T,
          (∀ p q g, HEq (π.rowPairing p q g) (CollageSpan.emptyLeftPairing hT
            ((span U).rowSpan p q g) (fun i j h ↦ copower (((span U).plane.row p q g).hom i j h))
              (hT.sum U))) ∧
          ∀ i j h, HEq (π.colPairing i j h) (CollageSpan.emptyLeftPairing hT
            ((span U).colSpan i j h) (fun p q g ↦ copower (((span U).plane.col i j h).hom p q g))
              (hT.sum U))) ∧
        (¬ IsColourEmpty T → ∀ hU : IsColourEmpty U,
          (∀ p q g, HEq (π.rowPairing p q g) (CollageSpan.emptyRightPairing hU
            ((span T).rowSpan p q g)
              (fun i j h ↦ rightCopower (((span T).plane.row p q g).hom i j h))
              (hU.sum T).symm)) ∧
          ∀ i j h, HEq (π.colPairing i j h) (CollageSpan.emptyRightPairing hU
            ((span T).colSpan i j h)
              (fun p q g ↦ rightCopower (((span T).plane.col i j h).hom p q g))
              (hU.sum T).symm)) :=
    fun {T U W} d ↦ by
      by_cases hT : IsColourEmpty T
      · obtain ⟨π, hπ⟩ := PlanePairing.exists_emptyLeft span d hT (h₀ T hT)
        exact ⟨π, fun _ ↦ hπ, fun h ↦ absurd hT h⟩
      by_cases hU : IsColourEmpty U
      · obtain ⟨π, hπ⟩ := PlanePairing.exists_emptyRight span d hU (h₀ U hU)
        exact ⟨π, fun h ↦ absurd h hT, fun _ _ ↦ hπ⟩
      have hW : ¬ IsColourEmpty W := fun hW ↦ hT fun x ↦ (d.apply_eq_false (hW x)).1
      exact ⟨(exists_planePairing d (h₁ T hT) (h₁ U hU) (h₁ W hW)).some, fun h ↦ absurd h hT,
        fun _ h ↦ absurd h hU⟩
  choose pairing h₃ h₄ using @hp
  refine ⟨⟨span, fun d ↦ pairing d⟩, ⟨h₀, fun p q g ↦ ?_, fun i j h ↦ ?_⟩, h₂⟩
  · exact ⟨fun S hS ↦ congrArg (fun X ↦ X.rowSpan p q g) (h₀ S hS),
      fun d hT ↦ (h₃ d hT).1 p q g, fun d hT hU ↦ (h₄ d hT hU).1 p q g⟩
  · exact ⟨fun S hS ↦ congrArg (fun X ↦ X.colSpan i j h) (h₀ S hS),
      fun d hT ↦ (h₃ d hT).2 i j h, fun d hT hU ↦ (h₄ d hT hU).2 i j h⟩

end BraidedDualizability.BrTensModel

end
