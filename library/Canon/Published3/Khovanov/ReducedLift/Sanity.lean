/-
Tests for the lift of reduced Khovanov chains.
-/
import Canon.Khovanov.BasepointAction
import Canon.Khovanov.Reduced.Sanity
import Canon.Published3.Khovanov.ReducedInclusion.Sanity
import Canon.Published3.Khovanov.ReducedLift

/-!
# Tests for the lift of reduced chains

* The lift of a generator is the same enhanced state.
* The lift is a section of the projection of the Khovanov complex onto the reduced complex, and its
  image consists of the chains without an enhanced state whose marked circle is labelled `x`.
* The differential of a lift projects to the differential of the chain, but on the diagram of the
  unknot with one negative crossing it is not a lift.
* Multiplication by `x` at the marked arc turns the lift into the inclusion of the reduced complex
  as a subcomplex.
-/

namespace Published3.Khovanov.ReducedLiftSanity

open Diagram Diagram.Example KhovanovB

variable (R : Type) [CommRing R] {D : PD} (p : D.Edge)

/-- The coefficient at an enhanced state whose marked circle is labelled `1`. -/
theorem reducedLift_apply (g : ReducedState D p → R) (S : ReducedState D p) :
    reducedLift R D p g S.1 = g S :=
  Function.Injective.extend_apply (fun _ _ => Subtype.ext) g (0 : EnhancedState D → R) S

/-- The coefficient at an enhanced state whose marked circle is labelled `x`. -/
theorem reducedLift_apply_of_true (g : ReducedState D p → R) (T : EnhancedState D)
    (h : T.label (D.circleOf T.state p) = true) : reducedLift R D p g T = 0 := by
  refine Function.extend_apply' g (0 : EnhancedState D → R) T ?_
  rintro ⟨S, rfl⟩
  exact Bool.false_ne_true (S.2.symm.trans h)

/-- The lift of a generator is the same enhanced state. -/
theorem reducedLift_single (S : ReducedState D p) :
    reducedLift R D p (Pi.single S 1) = Pi.single S.1 1 := by
  funext T
  rcases h : T.label (D.circleOf T.state p) with _ | _
  · let T' : ReducedState D p := ⟨T, h⟩
    refine (reducedLift_apply R p _ T').trans ?_
    rw [Pi.single_apply, Pi.single_apply]
    exact if_congr Subtype.ext_iff rfl rfl
  · rw [reducedLift_apply_of_true R p _ T h, Pi.single_eq_of_ne]
    rintro rfl
    exact Bool.false_ne_true (S.2.symm.trans h)

/-- The lift is a section of the projection onto the reduced complex. -/
theorem restrict_reducedLift (g : ReducedState D p → R) :
    (fun S : ReducedState D p => reducedLift R D p g S.1) = g :=
  funext fun S => reducedLift_apply R p g S

/-- The lifts are the chains without an enhanced state whose marked circle is labelled `x`. -/
theorem mem_range_reducedLift (f : EnhancedState D → R) :
    f ∈ LinearMap.range (reducedLift R D p) ↔
      ∀ T : EnhancedState D, T.label (D.circleOf T.state p) = true → f T = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ T h
    exact reducedLift_apply_of_true R p g T h
  · intro h
    refine ⟨fun S => f S.1, funext fun T => ?_⟩
    rcases hT : T.label (D.circleOf T.state p) with _ | _
    · exact reducedLift_apply R p _ ⟨T, hT⟩
    · rw [h T hT, reducedLift_apply_of_true R p _ T hT]

/-- The differential of the lift projects to the differential of the reduced chain. -/
theorem differential_reducedLift (g : ReducedState D p → R) (S : ReducedState D p) :
    differential R D (reducedLift R D p g) S.1 = reducedDifferential R D p g S := by
  have h := congrFun (ReducedSanity.reducedDifferential_restrict R D.isPlanar p
    (reducedLift R D p g)) S
  exact h.symm.trans (congrFun (congrArg (reducedDifferential R D p)
    (restrict_reducedLift R p g)) S)

/-- Multiplication by `x` at the marked arc turns the lift into the inclusion of the reduced complex
as the subcomplex of the chains whose marked circle is labelled `x`. -/
theorem basepointMap_reducedLift (g : ReducedState D p → R) :
    basepointMap R D p (reducedLift R D p g) = reducedInclusion R D p g := by
  rw [← ReducedInclusionSanity.reducedInclusion_restrict, restrict_reducedLift]

/-- Lifts do not form a subcomplex: on the diagram of the unknot with one negative crossing, whose
marked circle splits, the differential of the lift of `1` contains a generator whose marked circle
is labelled `x`. -/
theorem differential_reducedLift_notMem
    (S : ReducedState kinkNeg (kinkNeg.edgeOf ((0 : Fin 1), (0 : ZMod 4))))
    (hS : S.1 = ⟨fun _ => false, fun _ => false⟩) :
    differential ℤ kinkNeg (reducedLift ℤ kinkNeg _ (Pi.single S 1)) ∉
      LinearMap.range (reducedLift ℤ kinkNeg (kinkNeg.edgeOf ((0 : Fin 1), (0 : ZMod 4)))) := by
  intro h
  have h0 := (mem_range_reducedLift ℤ _ _).1 h ⟨fun _ => true,
    fun C => C == kinkNeg.dartCircle (fun _ => true) ((0 : Fin 1), (0 : ZMod 4))⟩ (by decide)
  rw [reducedLift_single, hS, differential_apply, Finset.sum_eq_single
    (⟨fun _ => false, fun _ => false⟩ : EnhancedState kinkNeg)
    (fun x _ hx => by rw [Pi.single_eq_of_ne hx, zero_mul])
    (fun hx => absurd (Finset.mem_univ _) hx), Pi.single_eq_same] at h0
  revert h0
  decide

end Published3.Khovanov.ReducedLiftSanity
