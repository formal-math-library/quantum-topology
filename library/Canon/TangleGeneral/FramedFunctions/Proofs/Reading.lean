import Canon.Bridge.Proofs.HigherBord.Comparison.Member
import Canon.CobordismGeneral.Generation.Proofs.Classes.Labelled
import Canon.CobordismGeneral.FramedFunctions.Proofs.Tracking
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TimesAsCoordinates

/-!
# Values read as frames with labels

To use the deformations of families with frames and labels for tangles, the values carried by
the points of tangles are read as a frame of the tangent space, in coordinates with the first
directions as space, and a label; conversely a value continues along a path of frames and labels
which begins at its reading.  A class of values at points of members fits a condition on the data
of critical points when it is read and written as that condition.

## Main definitions

* `TangleGeneral.FramedFunctions.HasDataAt Q S x v`: the data at a point with a frame and a label.
* `TangleGeneral.FramedFunctions.IsFrameIn e v`: frames in `ℝ^e × ℝ^n`.
* `TangleGeneral.FramedFunctions.frameSpan e v`: the tangent space they span.
* `TangleGeneral.FramedFunctions.FramedReading`: readings of values.
* `TangleGeneral.FramedFunctions.HasTrackedDeformations`: tracked deformations into a condition.
-/

open CategoryTheory Simplicial Set Canon Canon.Bordism HigherBord CobordismGeneral
open CobordismLow.Generic (atParam IsChartBound)
open CobordismLow.Tower (Deformation)
open scoped unitInterval

noncomputable section

namespace TangleGeneral.FramedFunctions

variable {e n : ℕ} {L : Type} [TopologicalSpace L]

/-- The data of all frame charts at a point of a set with a given frame and label are allowed, if
the last time is critical there. -/
def HasDataAt (Q : CriticalData (n + 1) L → Prop) (S : Set (Canon.Bordism.Ambient (n + 1)))
    (x : Canon.Bordism.Ambient (n + 1)) (v : (Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) × L) :
    Prop :=
  ∀ c, IsFrameChart S x v.1 c →
    fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 → Q (criticalData c v.2)

/-- The vectors of a frame are independent and have `e` space coordinates. -/
def IsFrameIn (e : ℕ) (v : Fin n → Canon.Bordism.Ambient n) : Prop :=
  LinearIndependent ℝ v ∧ ∀ i j, e ≤ j → (v i).1 j = 0

/-- The span of a frame, with the space coordinates read as times. -/
def frameSpan (e : ℕ) (v : Fin n → Canon.Bordism.Ambient n) :
    Submodule ℝ (Canon.Bordism.Ambient (e + n)) :=
  (Submodule.span ℝ (range v)).map (prependTimesEquiv e n).symm.toLinearMap

/-- Readings of values at the points of tangles as frames and labels, and their continuations
along paths of those, with a class of values matching a condition on critical data. -/
structure FramedReading (e n : ℕ) (L Val : Type) [TopologicalSpace L] [TopologicalSpace Val]
    (Adm : Submodule ℝ (Canon.Bordism.Ambient (e + (n + 1))) → Val → Prop)
    (Good : Set (Canon.Bordism.Ambient (e + (n + 1))) → Canon.Bordism.Ambient (e + (n + 1)) →
      Val → Prop)
    (Q : CriticalData (n + 1) L → Prop) where
  /-- The frame and the label read off a value. -/
  read : Val → (Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) × L
  /-- The value continued along a path of frames and labels. -/
  write : Val → (I → (Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) × L) → I → Val
  /-- Readings are continuous on admissible values. -/
  continuous_read : ∀ {X : Type} [TopologicalSpace X] {v : X → Val}, Continuous v →
    (∀ x, ∃ W, Adm W (v x) ∧ Module.finrank ℝ W = n + 1) → Continuous fun x ↦ read (v x)
  /-- The frame read off spans the tangent space. -/
  isAdmissible_read : ∀ {W v}, Adm W v → Module.finrank ℝ W = n + 1 →
    (frameType (n + 1) (n + 1)).IsAdmissible
      (W.map (prependTimesEquiv e (n + 1)).toLinearMap) (read v).1
  /-- At time zero nothing is changed. -/
  write_zero : ∀ {W v f}, Adm W v → Module.finrank ℝ W = n + 1 → f 0 = read v → write v f 0 = v
  /-- A continued value is admissible for the span of the frame at the time. -/
  adm_write : ∀ {W v f} (r : I), Adm W v → Module.finrank ℝ W = n + 1 →
    (Continuous f) → (∀ t, IsFrameIn e (f t).1) → f 0 = read v →
      Adm (frameSpan e (f r).1) (write v f r)
  /-- Continued values vary continuously. -/
  continuous_write : ∀ {X : Type} [TopologicalSpace X] {v : X → Val}
    {f : X → I → (Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) × L} {r : X → I},
    Continuous v → Continuous ↿f → Continuous r →
    (∀ x, ∃ W, Adm W (v x) ∧ Module.finrank ℝ W = n + 1) →
    (∀ x t, IsFrameIn e (f x t).1) → (∀ x, f x 0 = read (v x)) →
      Continuous fun x ↦ write (v x) (f x) (r x)
  /-- A value of the class at a point of a member is read as allowed data. -/
  good_read : ∀ {K : Fin (e + (n + 1)) → ℕ} {μ : FamilyMember (e + (n + 1)) 1 K} {p v},
    IsMemberFamily (n + 1) (fun _ : TopologicalSimplex 0 ↦ μ) → (∀ q ∈ μ.union, q.1 = 0) →
    p ∈ μ.union → Adm (Submodule.span ℝ (tangentConeAt ℝ μ.union p)) v → Good μ.union p v →
      HasDataAt Q (prependTimesEquiv e (n + 1) '' μ.union) (prependTimesEquiv e (n + 1) p) (read v)
  /-- A value continued to allowed data is in the class. -/
  good_write : ∀ {K : Fin (e + (n + 1)) → ℕ} {μ : FamilyMember (e + (n + 1)) 1 K} {p W v f}
    (r : I), IsMemberFamily (n + 1) (fun _ : TopologicalSimplex 0 ↦ μ) → (∀ q ∈ μ.union, q.1 = 0) →
    p ∈ μ.union → Adm W v → Module.finrank ℝ W = n + 1 →
    Continuous f → (∀ t, IsFrameIn e (f t).1) → f 0 = read v →
    frameSpan e (f r).1 = Submodule.span ℝ (tangentConeAt ℝ μ.union p) →
    HasDataAt Q (prependTimesEquiv e (n + 1) '' μ.union) (prependTimesEquiv e (n + 1) p) (f r) →
      Good μ.union p (write v f r)

/-- Every family with allowed data over the boundary deforms, tracked in any open set which
contains it and keeping the boundary allowed, to one with allowed data. -/
def HasTrackedDeformations (e : ℕ) (Q : CriticalData (n + 1) L → Prop) : Prop :=
  ∀ {k : Fin (n + 1) → ℕ} {b : SimplexCategory}
    (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) 1 k b)
    (U : Set (((Fin e → ℝ) × (Fin (n + 1) → ℝ)) × TopologicalSimplex b.len)),
    IsChartBound x.family e → IsOpen U →
    (∀ q, inclPoint e q ∈ x.family.total → q ∈ U) →
    (∀ s : TopologicalSimplex b.len, (∃ i, s i = 0) → HasCriticalPointsIn Q (atParam x s)) →
    ∃ (z : StructuredFamily (fieldStructure (labelType (n + 1) L)) 1 k b) (G : Deformation x z),
      G.KeepsOver (HasCriticalPointsIn Q) {s | ∃ i, s i = 0} ∧
        CobordismGeneral.FramedFunctions.IsTracked G e U ∧ HasCriticalPointsIn Q z

end TangleGeneral.FramedFunctions
