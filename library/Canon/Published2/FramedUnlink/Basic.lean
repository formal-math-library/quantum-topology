/-
The zero-framed unlink of Euclidean 3-space.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Framed

/-!
# The zero-framed unlink

A framing of a knot is determined, up to deformation, by an integer, the linking number of the
knot with its copy shifted along the framing.  The zero-framed unlink with `n` components is the
trivial link in which every component has framing `0`.  Its standard picture is a row of round
circles in a plane without any crossing, with the blackboard framing of this plane; for `n = 1`
this is the zero-framed unknot.

## Main definitions

* `Published2.FramedUnlink.zeroFramedUnlink n`: the standard model, plane round circles framed by
  the vector perpendicular to their plane.
* `Published2.FramedUnlink.IsZeroFramedUnlink L`: the framed link `L` is a zero-framed unlink, that
  is, isotopic as a framed link to the standard model.
-/

open scoped Manifold

noncomputable section

namespace Published2.FramedUnlink

/-- The vertical vector is nowhere tangent to the circles of the trivial link, which lie in
horizontal planes. -/
private theorem single_ne_smul_deriv_trivialLink (n : ℕ) (i : Fin n) (t c : ℝ) :
    EuclideanSpace.single 2 (1 : ℝ) ≠ c • deriv (Knot.trivialLink n i) t := by
  have h : deriv (Knot.trivialLink n i) t = _ := (Knot.hasDerivAt_latticeCircle i t).deriv
  rw [h]
  intro e
  simpa using congrFun (congrArg WithLp.ofLp e) 2

/-- The **zero-framed unlink** with `n` components, for every `n ≥ 0`, in its standard model: the
trivial link `Knot.trivialLink n`, made of `n` disjoint round circles of the plane `z = 0` of `ℝ³`,
framed by the constant vector `(0, 0, 1)` perpendicular to this plane.  This is the blackboard
framing of the picture of the circles in their plane.  Each component has framing number `0`: its
copy shifted along the framing lies in a parallel plane and is not linked with it.  For `n = 1`
this is the zero-framed unknot.

See more: gompf-scharlemann-thompson-property-2r p.4
See more: cdm-vassiliev-book p.32
See more: kronheimer-mrowka-unknot-detector p.112
Convention: the sources mean the link up to isotopy; here it is the model of the third source, with the framing perpendicular to the plane of the circles; the components are numbered and oriented. -/
def zeroFramedUnlink (n : ℕ) : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n :=
  Knot.FramedLink.blackboard (Knot.trivialLink n) (EuclideanSpace.single 2 1)
    (single_ne_smul_deriv_trivialLink n)

/-- The framed link `L` of `ℝ³` is a **zero-framed unlink**: it is isotopic, as a framed link, to
the standard model `zeroFramedUnlink n`.  Equivalently, the link is trivial and each of its
components has framing number `0`.  For `n = 1` such a framed link is a zero-framed unknot.

See more: gompf-scharlemann-thompson-property-2r p.4
See more: cdm-vassiliev-book p.337
Convention: isotopy of framed links with numbered and oriented components; neither the numbering nor the orientations matter for this link. -/
def IsZeroFramedUnlink {n : ℕ} (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  L.IsotopicB (zeroFramedUnlink n)

end Published2.FramedUnlink

end
