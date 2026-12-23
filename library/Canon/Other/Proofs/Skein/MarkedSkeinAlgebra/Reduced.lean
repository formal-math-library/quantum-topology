import Canon.Other.Proofs.Skein.MarkedSkeinAlgebra
import Canon.Other.Proofs.Skein.Stated.Simple
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# The reduced skein algebra of a marked surface

The reduced skein algebra is the quotient of the skein algebra of a marked surface by the links
that have an arc parallel to the boundary.
-/

noncomputable section

open scoped Manifold ContDiff
open Canon.Skein Set

namespace Canon.MarkedSurface

variable (S : MarkedSurface)

/-- Some arc of the link can be isotoped into the boundary of the surface: the link is isotopic
to one whose ends lie along each boundary edge in the order of their heights and in which that
arc, vertically framed, projects onto one half of the boundary circle of an embedded closed disc
whose other half lies in the boundary of the surface and may contain marked points, the disc
contains no other marked points, and no other point of the link lies above it. So the boundary
segment that the arc is moved to contains no other end, in position or in order of height.

-/
def HasBoundaryParallelArc (α : StatedTangle S.punctured) : Prop :=
  ∃ (T : Tangle S.punctured) (i : Fin T.numArcs) (f : Metric.closedBall (0 : ℂ) 1 → S.carrier),
    Tangle.IsIsotopic α.toTangle T ∧ T.IsPositivelyOrdered ∧ Topology.IsEmbedding f ∧
    (fun t => ((T.arc i t).proj.1 : S.carrier)) '' Icc 0 1 =
      f '' {z | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im} ∧
    f '' {z | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0} ⊆ S.boundary ∧
    (∀ x ∈ S.marked, x ∈ range f → x ∈ S.boundary) ∧
    InjOn (fun t => ((T.arc i t).proj.1 : S.carrier)) (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), (T.arc i t).vector = (0, c)) ∧
    ∀ k ∈ T.image, (k.1 : S.carrier) ∈ range f → k ∈ (fun t => (T.arc i t).proj) '' Icc 0 1

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The relation that kills every link with an arc parallel to the boundary. -/
def reducedRelation (a b : S.MarkedSkeinAlgebra R A) : Prop :=
  ∃ α, ∃ h : S.IsLink α, S.HasBoundaryParallelArc α ∧
    a = MarkedSkeinAlgebra.mk R A α h ∧ b = 0

/-- The reduced skein algebra `RS(F, B)` of a marked surface: the quotient of the skein algebra by
the two-sided ideal of the links that contain an arc parallel to the boundary.

-/
def ReducedSkeinAlgebra : Type _ := RingQuot (S.reducedRelation R A)

instance : Ring (S.ReducedSkeinAlgebra R A) :=
  inferInstanceAs (Ring (RingQuot (S.reducedRelation R A)))

instance : Algebra R (S.ReducedSkeinAlgebra R A) :=
  inferInstanceAs (Algebra R (RingQuot (S.reducedRelation R A)))

/-- The projection of the skein algebra of a marked surface onto the reduced one.
-/
def toReducedSkeinAlgebra : S.MarkedSkeinAlgebra R A →ₐ[R] S.ReducedSkeinAlgebra R A :=
  RingQuot.mkAlgHom R (S.reducedRelation R A)

end Canon.MarkedSurface

end
