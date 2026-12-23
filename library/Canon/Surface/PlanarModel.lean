/-
Models in the plane of pieces of surfaces: discs with holes, seams and the half twist.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# Planar models

A disc with holes is the closed disc of radius `R` about `0` minus open discs of radius `1/2`
about finitely many points.  The standard pair of pants has `R = 2` and holes about `-1` and `1`.

## Main definitions

* `Surface.Planar.holedDisc R a`, with its open part, its circles and their lowest points.
* `Surface.Planar.standardSeams`, `Surface.Planar.IsPantsSeams`: seams of the standard pair of
  pants.
* `Surface.Planar.halfTwist`: the half twist of the standard pair of pants.
-/

open Metric Set

noncomputable section

namespace Surface.Planar

/-- The closed disc of radius `R` about `0` minus the open discs of radius `1/2` about the
points of `a`. -/
def holedDisc (R : ℝ) (a : Finset ℂ) : Set ℂ :=
  closedBall 0 R \ ⋃ z ∈ a, ball z (1 / 2)

/-- The open disc of radius `R` about `0` minus the closed discs of radius `1/2` about the
points of `a`. -/
def openHoledDisc (R : ℝ) (a : Finset ℂ) : Set ℂ :=
  ball 0 R \ ⋃ z ∈ a, closedBall z (1 / 2)

/-- The boundary circles of a disc with holes. -/
def circles (R : ℝ) (a : Finset ℂ) : Set (Set ℂ) :=
  insert (sphere 0 R) ((fun z => sphere z (1 / 2)) '' a)

/-- The lowest points of the boundary circles of a disc with holes. -/
def vertices (R : ℝ) (a : Finset ℂ) : Set ℂ :=
  insert (-(R : ℂ) * Complex.I) ((fun z => z - Complex.I / 2) '' a)

/-- The centres of the two holes of the standard pair of pants, the disc of radius `2` with
holes about `-1` and `1`. -/
def pantsHoles : Finset ℂ :=
  {-1, 1}

/-- The lowest point of the left hole of the standard pair of pants. -/
def leftPoint : ℂ := -1 - Complex.I / 2

/-- The lowest point of the right hole of the standard pair of pants. -/
def rightPoint : ℂ := 1 - Complex.I / 2

/-- The lowest point of the outer circle of the standard pair of pants. -/
def outerPoint : ℂ := -2 * Complex.I

/-- The standard seams of the standard pair of pants: the three segments between the lowest
points of its boundary circles.  They lie in the closed lower half plane. -/
def standardSeams : Set (Set ℂ) :=
  {segment ℝ leftPoint rightPoint, segment ℝ leftPoint outerPoint,
    segment ℝ rightPoint outerPoint}

/-- The subset `A` of the plane is an arc of the standard pair of pants from `p` to `q`: the
image of an embedding of the unit interval with these ends whose other points are interior
points of the pair of pants. -/
def IsPantsArc (A : Set ℂ) (p q : ℂ) : Prop :=
  ∃ γ : unitInterval → ℂ, Topology.IsEmbedding γ ∧ range γ = A ∧ γ 0 = p ∧ γ 1 = q ∧
    ∀ t, t ≠ 0 → t ≠ 1 → γ t ∈ openHoledDisc 2 pantsHoles

/-- The set `T` consists of three arcs of the standard pair of pants which join the lowest
points of its three boundary circles pairwise and meet only at their ends. -/
def IsPantsSeams (T : Set (Set ℂ)) : Prop :=
  ∃ A B C : Set ℂ, IsPantsArc A leftPoint rightPoint ∧ IsPantsArc B leftPoint outerPoint ∧
    IsPantsArc C rightPoint outerPoint ∧ A ∩ B = {leftPoint} ∧ A ∩ C = {rightPoint} ∧
    B ∩ C = {outerPoint} ∧ T = {A, B, C}

/-- The angle profile falling linearly from `1` at radius `r` to `0` at radius `s`, constant
beyond. -/
def profile (r s x : ℝ) : ℝ :=
  max 0 (min 1 ((s - x) / (s - r)))

/-- The rotation about `a` by the angle `θ` times the profile from `r` to `s`. -/
def turn (a : ℂ) (θ r s : ℝ) (z : ℂ) : ℂ :=
  a + (z - a) * Complex.exp ((θ * profile r s ‖z - a‖ : ℝ) * Complex.I)

/-- The half twist of the standard pair of pants: a rotation by `π` of the disc of radius `8/5`
about `0`, damped to the identity at the outer circle, after turns by `-π` inside small collars
of the two holes.  It fixes the outer circle pointwise and translates each hole circle onto the
other one, lowest point to lowest point. -/
def halfTwist : ℂ → ℂ :=
  turn 0 Real.pi (8 / 5) 2 ∘ turn (-1) (-Real.pi) (1 / 2) (3 / 5) ∘
    turn 1 (-Real.pi) (1 / 2) (3 / 5)

end Surface.Planar
