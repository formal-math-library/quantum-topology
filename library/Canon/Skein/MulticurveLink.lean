/-
Links in a marked surface given by transverse multicurves, and their homotopy classes.
-/
import Canon.Skein.SimpleMulticurveClass
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Links in a marked surface

A link in the sense of Muller is a transverse multicurve with crossing data: at a crossing one of
the two strands is above the other, and at a marked point the strands are layered, several of
them possibly at one height.  Both sorts of data are one relation on the strands through a point,
being at or above, which is a total preorder there and a linear order at the crossings.

A homotopy of links moves the curves of the multicurve, each through curves, so that the
multicurve stays transverse; the crossing data are carried along the intersection points.  An
intersection point in motion is given by a pair of continuous paths of parameters on two of the
curves which have the same image at every time.

## Main definitions

* `Skein.MulticurveLink I M`: the links in the surface with the set `M` of marked points.
* `Skein.MulticurveLink.ofSimple`: a simple multicurve as a link, all ends simultaneous.
* `Skein.MulticurveLink.Homotopic`: homotopy of links, orientation reversal of curves allowed.
* `Skein.MulticurveLinkClass I M`: the classes of links under homotopy.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open HomotopicMulticurves

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

open Classical in
variable (I M) in
/-- A **link** in the surface `S` with the set `M` of marked points: a transverse multicurve
`curves` with crossing data.  The data are the relation `Over a b` on strands, read: `a` passes
at or above `b`.  It relates only strands through one point, and on the strands through each
point it is a total preorder.  So at a marked point it is an equivalence relation of strands,
two strands being simultaneous when each is at or above the other, with a linear order of the
classes.  At a point which is not marked it is antisymmetric: of the two strands at a crossing
exactly one lies on top.

See more: muller-skein-cluster-marked-surfaces p.8
See more: muller-skein-cluster-marked-surfaces p.9
See more: muller-skein-cluster-marked-surfaces p.8
Convention: the surface is any smooth two-dimensional manifold with corners and `M` any set of points, as for `Skein.HomotopicMulticurves`; the source's surfaces, compact and oriented with finitely many marked points on the boundary, are special cases.  A strand is a member of the multicurve with a parameter. -/
structure MulticurveLink where
  /-- The underlying multicurve. -/
  curves : Multiset (MarkedCurve I S M)
  /-- The underlying multicurve is transverse. -/
  transverse : IsTransverseMulticurve curves
  /-- The strand `a` passes at or above the strand `b`. -/
  Over : curves × ℝ → curves × ℝ → Prop
  /-- Only strands through one point are compared. -/
  mem_of_over : ∀ a b, Over a b →
    ∃ p, a ∈ multicurveStrands curves p ∧ b ∈ multicurveStrands curves p
  /-- Any two strands through a point are compared. -/
  over_total : ∀ p, ∀ a ∈ multicurveStrands curves p, ∀ b ∈ multicurveStrands curves p,
    Over a b ∨ Over b a
  /-- The comparison is transitive. -/
  over_trans : ∀ a b c, Over a b → Over b c → Over a c
  /-- At a point which is not marked no two strands are simultaneous. -/
  over_antisymm : ∀ p ∉ M, ∀ a ∈ multicurveStrands curves p,
    ∀ b ∈ multicurveStrands curves p, Over a b → Over b a → a = b

namespace MulticurveLink

open Classical in
/-- A **simple multicurve as a link**: all the strands at a marked point form one class, the
simultaneous ordering.  There is no crossing, so nothing else is to be chosen.

See more: muller-skein-cluster-marked-surfaces p.9 -/
def ofSimple (X : Multiset (MarkedCurve I S M)) (hX : IsSimpleMulticurve X) :
    MulticurveLink I M where
  curves := X
  transverse := hX.1
  Over a b := ∃ p, a ∈ multicurveStrands X p ∧ b ∈ multicurveStrands X p
  mem_of_over _ _ h := h
  over_total p _ ha _ hb := Or.inl ⟨p, ha, hb⟩
  over_trans a b c := by
    rintro ⟨p, ha, hb⟩ ⟨q, hb', hc⟩
    exact ⟨p, ha, (hb.2.symm.trans hb'.2 : p = q) ▸ hc⟩
  over_antisymm p hp _ ha _ hb _ _ := hX.2.1 p hp ha hb

/-- The parameter of a point of a curve in the range of one representative for each point: a
parameter of a loop is taken modulo the period. -/
def normParam (loop : Bool) (t : ℝ) : ℝ := if loop then Int.fract t else t

/-- The parameter on the curve run backwards, if it is run backwards. -/
def revParam (rev : Bool) (t : ℝ) : ℝ := if rev then 1 - t else t

open Classical in
/-- The strand of the member `x` of a multicurve at the parameter `t`. -/
def strandAt {X : Multiset (MarkedCurve I S M)} (x : X) (t : ℝ) : X × ℝ :=
  (x, normParam x.1.loop t)

open Classical in
/-- Two links `X` and `Y` are **homotopic** when a homotopy of links together with reversal of
the orientation of curves leads from one to the other: there are a bijection `e` from the curves
of `X` to those of `Y` and, for every curve `x` of `X`, a homotopy of curves from `x` to `e x`
or to `e x` run backwards, such that at every time the multicurve is transverse, and such that
the data are not changed along moving intersection points: whenever the continuous paths of
parameters `t` and `u` on two curves `x` and `y` have the same image at every time, the strand
of `x` at `t 0` is at or above that of `y` at `u 0` in `X` exactly when the final strands are so
related in `Y`.  At a marked point the paths are the constant ones, the ends staying fixed.

See more: muller-skein-cluster-marked-surfaces p.9
See more: muller-skein-cluster-marked-surfaces p.8
See more: muller-skein-cluster-marked-surfaces p.9
Convention: a homotopy of curves is smooth in time and parameter together, as for `Skein.HomotopicMulticurves`, and fixes the ends of arcs. -/
def Homotopic (X Y : MulticurveLink I M) : Prop :=
  ∃ (e : X.curves ≃ Y.curves) (F : X.curves → unitInterval → MarkedCurve I S M)
    (rev : X.curves → Bool),
    (∀ x, MarkedCurve.IsRegularHomotopy (F x) ∧ F x 0 = x.1 ∧
      (F x 1).toFun = fun t => (e x).1.toFun (revParam (rev x) t)) ∧
    (∀ s, IsTransverseMulticurve (Finset.univ.val.map fun x => F x s)) ∧
    ∀ x y, ∀ t u : C(unitInterval, ℝ),
      (∀ s, t s ∈ MarkedCurve.domain x.1.loop ∧ u s ∈ MarkedCurve.domain y.1.loop ∧
        (F x s).toFun (t s) = (F y s).toFun (u s)) →
      (X.Over (strandAt x (t 0)) (strandAt y (u 0)) ↔
        Y.Over (strandAt (e x) (revParam (rev x) (t 1)))
          (strandAt (e y) (revParam (rev y) (u 1))))

end MulticurveLink

variable (I M) in
/-- The **classes of links** in the surface with the set `M` of marked points, two links being
equivalent when they are homotopic; these form the basis of the free module from which Muller's
skein algebra is defined.

See more: muller-skein-cluster-marked-surfaces p.10 -/
def MulticurveLinkClass : Type _ :=
  Quot (MulticurveLink.Homotopic (I := I) (M := M))

/-- The class of a link. -/
def MulticurveLinkClass.mk (X : MulticurveLink I M) : MulticurveLinkClass I M :=
  Quot.mk _ X

end Skein
