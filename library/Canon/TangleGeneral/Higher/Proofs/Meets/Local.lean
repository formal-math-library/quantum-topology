import Canon.TangleGeneral.Higher.Proofs.Birth.FormedClass
import Canon.TangleGeneral.Higher.Proofs.Classes.Slope.Condition
import Canon.TangleGeneral.Higher.Proofs.Cover.Steps
import Canon.TangleGeneral.Higher.Proofs.Morse.Centred
import Canon.TangleGeneral.Higher.Proofs.Morse.OffHorizontal
import Canon.TangleGeneral.Higher.Proofs.StepLocal.BirthFormNear
import Canon.TangleGeneral.Higher.Proofs.StepLocal.BirthsTransfer

/-!
# The class of a meet with the slope of the identity

The meet of the slope classes of finitely many matrices at a step, together with the step before,
is an open class which asks nothing off the horizontal points.  When the identity is among the
matrices, its data are before the births or in the class of the births with all the slopes; so
for it the middle with one new point and the forms of births are the two kinds of small pieces.

## Main definitions

* `TangleGeneral.Higher.slopeMeet k n g j s`: the class of a meet.

## Main results

* `TangleGeneral.Higher.isOpenCondition_slopeMeet`, `isGoodOffHorizontal_slopeMeet`.
* `TangleGeneral.Higher.hasDataAt_of_slopeMeet`, `slopeMeet_of_hasDataAt`: its data.
* `TangleGeneral.Higher.formedSub_le_slopeMeet`: formed tangles are in it.
* `TangleGeneral.Higher.isLocal_birthStepSub_slopeMeet`: **middle and formed tangles are local.**
-/

open CategoryTheory Simplicial Set Filter Canon.Bordism HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Continuous
open TangleGeneral.FramedFunctions (HasDataAt)
open TangleGeneral.Continuous.MarkCondition (joinMeet)
open TangleGeneral.Local (Sub IsLocal)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {g : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {j : ℕ} {s : Finset ℕ}

variable (k n) in
/-- **The class of a meet**: the step before, or the slope classes of the matrices of the
indices in `s`. -/
abbrev slopeMeet (g : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (j : ℕ) (s : Finset ℕ) :
    MarkCondition k (n + 1) (Mark k n) :=
  joinMeet (filtrationCondition k n j) (fun i ↦ slopeCondition k n (g i) j) (fun _ ↦ rfl) {s}

/-- It is open. -/
theorem isOpenCondition_slopeMeet : (slopeMeet k n g j s).IsOpenCondition :=
  MarkCondition.isOpenCondition_joinMeet _ (isOpenCondition_filtrationCondition k n j)
    (fun _ ↦ isOpenCondition_slopeCondition _ _) _

/-- It asks nothing off the horizontal points. -/
theorem isGoodOffHorizontal_slopeMeet {X : Type} [TopologicalSpace X]
    {π : C(X, Plane k (n + 1))} : IsGoodOffHorizontal π (slopeMeet k n g j s) :=
  fun σ y t h lab hlab ↦ .inl (isGoodOffHorizontal_classCondition _ _ σ y t h lab hlab)

/-- It holds the step before. -/
theorem slopeMeet_of_filtrationCondition {U : Set (Canon.Bordism.Ambient (k + (n + 1)))}
    {e : Canon.Bordism.Ambient (k + (n + 1))} {w : Mark k n}
    (h : (filtrationCondition k n j).Good U e w) : (slopeMeet k n g j s).Good U e w :=
  .inl h

/-- Its points are in each slope class. -/
theorem slopeCondition_of_slopeMeet {U : Set (Canon.Bordism.Ambient (k + (n + 1)))}
    {e : Canon.Bordism.Ambient (k + (n + 1))} {w : Mark k n}
    (h : (slopeMeet k n g j s).Good U e w) {i : ℕ} (hi : i ∈ s) :
    (slopeCondition k n (g i) j).Good U e w := by
  obtain h | ⟨u, hu, hg⟩ := h
  · exact filtrationCondition_le_slopeCondition h
  · exact hg i (Finset.mem_singleton.1 hu ▸ hi)

variable {p : Fin (n + 1)} {a₁ : s}

/-- **The data of a meet with the identity** are before the births or of the class of all its
slopes. -/
theorem hasDataAt_of_slopeMeet (ha₁ : g a₁ = 1) {U : Set (Canon.Bordism.Ambient (k + (n + 1)))}
    {e : Canon.Bordism.Ambient (k + (n + 1))} {w : Mark k n}
    (h : (slopeMeet k n g ((p : ℕ) + 1) s).Good U e w)
    (f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) (hf : IsOrthoFrame w.2.1 f) :
    HasDataAt (fun J ↦ (slopeData 1 J).IsBeforeBirths ((p : ℕ) + 1) ∨
        IsPairClass (fun i : s ↦ g i) p J)
      (prependTimesEquiv k (n + 1) '' U) (prependTimesEquiv k (n + 1) e) (f, slopeLabels w f) :=
  fun c hc hcrit ↦ isBeforeBirths_or_isPairClass (g := fun i : s ↦ g i) ha₁ fun i ↦
    slopeCondition_of_slopeMeet h i.2 f hf c hc hcrit

/-- **Points with data of the class of the births are in the meet.** -/
theorem slopeMeet_of_hasDataAt {U : Set (Canon.Bordism.Ambient (k + (n + 1)))}
    {e : Canon.Bordism.Ambient (k + (n + 1))} {w : Mark k n}
    (h : ∀ f, IsOrthoFrame w.2.1 f → HasDataAt (IsPairClass (fun i : s ↦ g i) p)
      (prependTimesEquiv k (n + 1) '' U) (prependTimesEquiv k (n + 1) e) (f, slopeLabels w f)) :
    (slopeMeet k n g ((p : ℕ) + 1) s).Good U e w :=
  .inr ⟨s, Finset.mem_singleton_self s, fun i hi f hf c hc hcrit ↦
    (h f hf c hc hcrit).isSlopeStep ⟨i, hi⟩⟩

/-- The data of the class allow the forms of births with the standard slope. -/
theorem IsPairClass.isFoldSlope_of_eq_one {ι : Type*}
    {G : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {a : ι} (ha : G a = 1)
    {J : CriticalData (n + 1) (FramedLabel (k + n) n)} (h : IsPairClass G p J) :
    (slopeData 1 J).IsAllowed ((p : ℕ) + 1) ∧
      ((slopeData 1 J).IsBirth p → (slopeData 1 J).IsFoldSlope p) :=
  ⟨h.isAllowed 1, fun _ ↦ ha ▸ (h.2 a).2 p rfl⟩

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
include hπ

/-- **Formed tangles are in the meet.** -/
theorem formedSub_le_slopeMeet :
    memberwiseSub (π := π) (HasBirthFormNear p (IsPairClass (fun i : s ↦ g i) p))
        (fun g' _ h ↦ h.restrict g') ≤ markedSub (slopeMeet k n g ((p : ℕ) + 1) s) π :=
  memberwiseSub_hasBirthFormNear_le hπ (isOpenCondition_isPairClass _ _).isKernelDetermined
    isGoodOffHorizontal_slopeMeet fun _ _ _ h ↦ slopeMeet_of_hasDataAt h

/-- **Middle and formed tangles are local in a meet with the identity.** -/
theorem isLocal_birthStepSub_slopeMeet (ha₁ : g a₁ = 1) :
    IsLocal (Sub.homOfLE (birthStepSub_le (p := p) (Q := IsPairClass (fun i : s ↦ g i) p)
      (le_refl (markedSub (slopeMeet k n g ((p : ℕ) + 1) s) π))
      (middleOneSub_le (j := (p : ℕ) + 1) slopeMeet_of_filtrationCondition))) :=
  isLocal_birthStepSub_le p hπ (isOpenCondition_isPairClass _ _) isOpenCondition_slopeMeet
    (fun _ h ↦ h.isFoldSlope_of_eq_one (G := fun i : s ↦ g i) ha₁)
    (fun _ _ _ hw ↦ hasDataAt_of_slopeMeet ha₁ hw) slopeMeet_of_filtrationCondition

end TangleGeneral.Higher
