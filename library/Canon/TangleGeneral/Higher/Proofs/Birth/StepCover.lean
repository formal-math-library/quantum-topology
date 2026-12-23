import Canon.TangleGeneral.Higher.Proofs.Birth.FormedMiddle
import Canon.TangleGeneral.Higher.Proofs.Birth.MiddleOrStar
import Canon.TangleGeneral.Higher.Proofs.StepLocal.MiddleOne

/-!
# The cover of the step of births

In a class of data allowed at the end of the step of an axis a formed tangle without a birth is in
the middle with at most one new point in each member, and one with a birth has all members stars.
So the middle of the step and the part at the births cover the class of the step.

## Main results

* `TangleGeneral.Higher.mem_middleOneSub_or_isStarMember`: **the cover of the step of births.**
-/

open CategoryTheory Simplicial Opposite Canon.Bordism HigherBord HigherTangle
open CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {G : MarkCondition k (n + 1) (Mark k n)} (hn : 1 ≤ n)
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (hQ : IsOpenCondition Q)
  (hG : ∀ {U e w}, G.Good U e w → (filtrationCondition k n ((p : ℕ) + 2)).Good U e w)
include hn hπ hQ hG

/-- **The cover of the step of births**: a formed tangle of the class is in the middle or all its
members are stars. -/
theorem mem_middleOneSub_or_isStarMember {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (z : ((markedTangles π (Mark k n)).obj d).obj L)
    (h : (birthFormedSub π p Q (markedSub G π)).Mem z) :
    (middleOneSub ((p : ℕ) + 1) π G).Mem z ∨
      z ∈ (memberwisePart (π := π) (V := Mark k n) IsStarMember d).obj L :=
  (mem_middle_or_isStarMember hn hπ hQ z h.1 (markedSub_mono hG z h.2)).imp_left fun hz ↦
    mem_oneNewSub_of_formed z h.1 hz (isCentreCondition_mem (markedSub G π)) h.2

end TangleGeneral.Higher

end
