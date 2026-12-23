import Canon.Topology.Knot.Isotopy
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Linking number of two knots and self-linking number of a band

The linking number of two disjoint knots in `ℝ³` is the intersection number of an immersed disk
spanned by the first with the second, and the self-linking number of a band is the linking number
of its core with a parallel copy.

## Main definitions

* `ParametrizedKnot.SpanningDisk A`: an immersed oriented disk with boundary `A`.
* `ParametrizedKnot.IsLinkingNumber A B n`: `n` is the linking number of `A` and `B`.
* `KnottedBand.IsSelfLinkingNumber b n`: `n` is the self-linking number of the band `b`.
-/

open Function Set Metric
open scoped ContDiff

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace ParametrizedKnot

/-- The velocity of a knot at the parameter `t`. -/
noncomputable def velocity (f : ParametrizedKnot) (t : ℝ) : ℝ³ :=
  deriv (fun t => f (Circle.exp t)) t

/-- A disk spanned by the knot `A`: a smooth map of the plane into `ℝ³` that is an immersion on
the closed unit disk and restricts to `A` on the unit circle. The disk has the orientation of
`ℂ`, in which the outward normal followed by the tangent of `A` is a positive basis.

See more: standard textbooks
Convention: the disk is the closed unit disk of `ℂ`, mapped by a map defined on all of `ℂ`; only
its restriction to the disk enters the linking number. -/
structure SpanningDisk (A : ParametrizedKnot) where
  /-- The map of the disk. -/
  toFun : ℂ → ℝ³
  /-- The map is smooth. -/
  contDiff' : ContDiff ℝ ∞ toFun
  /-- The map is an immersion on the closed unit disk. -/
  injective_fderiv' : ∀ w ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ toFun w)
  /-- The boundary of the disk is the knot, with its orientation. -/
  boundary' : ∀ z : Circle, toFun z = A z

namespace SpanningDisk
variable {A : ParametrizedKnot} (D : A.SpanningDisk) (B : ParametrizedKnot)

/-- The determinant of the frame formed by the oriented tangent frame of the disk at `w` and
the velocity of `B` at `t`. -/
noncomputable def frameDet (w : ℂ) (t : ℝ) : ℝ :=
  Matrix.det (Matrix.of
    ![⇑(fderiv ℝ D.toFun w 1), ⇑(fderiv ℝ D.toFun w Complex.I), ⇑(B.velocity t)])

/-- The points of the closed disk that are mapped onto `B`. -/
def intersections : Set ℂ := {w | w ∈ closedBall (0 : ℂ) 1 ∧ D.toFun w ∈ range B}

/-- The disk meets `B` in finitely many points, transversally in each. -/
def IsTransverse : Prop :=
  (D.intersections B).Finite ∧
    ∀ w ∈ D.intersections B, ∀ t, D.toFun w = B (Circle.exp t) → D.frameDet B w t ≠ 0

open scoped Classical in
/-- The sign of an intersection: `1` if the frame of the disk followed by the velocity of `B`
is positively oriented, `-1` if it is negatively oriented. -/
noncomputable def localSign (w : ℂ) : ℤ :=
  if ∃ t, D.toFun w = B (Circle.exp t) ∧ 0 < D.frameDet B w t then 1
  else if ∃ t, D.toFun w = B (Circle.exp t) ∧ D.frameDet B w t < 0 then -1 else 0

/-- The sum of the signs of the intersections of the disk with `B`. -/
noncomputable def intersectionNumber : ℤ := ∑ᶠ w ∈ D.intersections B, D.localSign B w

end SpanningDisk

/-- The integer `n` is the linking number `lk(A, B)` of the disjoint oriented knots `A` and `B`:
some immersed disk spanned by `A` meets `B` in finitely many points, transversally, and `n` is
the sum of their signs. There is at most one such `n`, whatever the disk.

See more: standard textbooks
Convention: closed curves only, as on that page (tangle components are closed up beforehand); the positive frame at an intersection is two vectors of the positively oriented disk followed by the velocity of the second knot. -/
def IsLinkingNumber (A B : ParametrizedKnot) (n : ℤ) : Prop :=
  Disjoint (range A) (range B) ∧
    ∃ D : A.SpanningDisk, D.IsTransverse B ∧ D.intersectionNumber B = n

end ParametrizedKnot

structure KnottedBand where
  toFun : Circle × ℝ → ℝ³
  contDiff' : ContDiff ℝ ∞ fun p : ℝ × ℝ => toFun (Circle.exp p.1, p.2)
  injOn' : InjOn toFun (univ ×ˢ Icc 0 1)
  linearIndependent' : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
    ![deriv (fun t => toFun (Circle.exp t, u)) t, deriv (fun u => toFun (Circle.exp t, u)) u]

namespace KnottedBand
variable (b : KnottedBand)

noncomputable def level (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ParametrizedKnot where
  toFun z := b.toFun (z, u)
  injective' z w h := congrArg Prod.fst (b.injOn' ⟨mem_univ z, hu⟩ ⟨mem_univ w, hu⟩ h)
  contDiff' := b.contDiff'.comp (contDiff_id.prodMk contDiff_const)
  deriv_ne_zero' t := (b.linearIndependent' t u hu).ne_zero 0

noncomputable def core : ParametrizedKnot := b.level (1 / 2) ⟨by norm_num, by norm_num⟩

noncomputable def pushoff : ParametrizedKnot := b.level 1 ⟨zero_le_one, le_rfl⟩

def IsSelfLinkingNumber (n : ℤ) : Prop := b.core.IsLinkingNumber b.pushoff n

end KnottedBand
