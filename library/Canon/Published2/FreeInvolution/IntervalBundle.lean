/-
The twisted interval bundle of a free involution.
-/
import Canon.Lemmas.Links2.InvolutionQuotient
import Canon.Lemmas.Manifold.MobiusBand
import Canon.Manifold.ModelChangeEuclidean
import Canon.Published2.FreeInvolution

/-!
# The twisted interval bundle of a free involution

Let `ν` be a free involution of a closed manifold `X`.  The map `(t, x) ↦ (1 - t, ν x)` is a free
involution of `[0, 1] × X`.  Its quotient is a compact manifold with boundary, a bundle of intervals
over the quotient of `X` by `ν`.

## Main definitions

* `Published2.FreeInvolution.IntervalBundle ν`: the quotient of `[0, 1] × X`, a smooth manifold.
* `Published2.FreeInvolution.IntervalBundle.mk ν`: the quotient map.

## Main results

* `Published2.FreeInvolution.IntervalBundle.mk_eq_mk_iff`: which points are identified.
* `Published2.FreeInvolution.IntervalBundle.isLocalDiffeomorph_mk`: the quotient map is a local
  diffeomorphism.
-/

noncomputable section

namespace Published2.FreeInvolution

open scoped Manifold ContDiff
open Set Unoriented.BordismB

variable {m : ℕ} {X : ClosedManifold m} (ν : FreeInvolution X)

/-- The **twisted interval bundle** of the free involution `ν` of the closed manifold `X`: the
quotient of `[0, 1] × X` in which `(t, x)` and `(1 - t, ν x)` are one point.  It is a smooth
manifold with boundary, with the charts for which the quotient map is a local diffeomorphism.

See more: standard textbooks -/
def IntervalBundle : Type :=
  Quot fun p q : Icc (0 : ℝ) 1 × X.carrier => q = (unitInterval.symm p.1, ν.toFun p.2)

namespace IntervalBundle

/-- The **quotient map** from `[0, 1] × X` onto the twisted interval bundle of `ν`.

See more: standard textbooks -/
def mk (p : Icc (0 : ℝ) 1 × X.carrier) : ν.IntervalBundle :=
  Quot.mk _ p

private theorem involutive_reflect :
    Function.Involutive fun p : Icc (0 : ℝ) 1 × X.carrier =>
      ((unitInterval.symm p.1, ν.toFun p.2) : Icc (0 : ℝ) 1 × X.carrier) :=
  fun p => Prod.ext (unitInterval.symm_symm p.1) (ν.involutive p.2)

private theorem continuous_reflect :
    Continuous fun p : Icc (0 : ℝ) 1 × X.carrier =>
      ((unitInterval.symm p.1, ν.toFun p.2) : Icc (0 : ℝ) 1 × X.carrier) :=
  unitInterval.continuous_symm.prodMap ν.contMDiff.continuous

private theorem reflect_ne_self (p : Icc (0 : ℝ) 1 × X.carrier) :
    ((unitInterval.symm p.1, ν.toFun p.2) : Icc (0 : ℝ) 1 × X.carrier) ≠ p :=
  fun h => ν.ne_self p.2 (congrArg Prod.snd h)

private theorem contMDiff_reflect :
    ContMDiff (M := Manifold.ProdOverHalfSpace m (Icc (0 : ℝ) 1 × X.carrier))
      (M' := Manifold.ProdOverHalfSpace m (Icc (0 : ℝ) 1 × X.carrier)) (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞
      fun p : Icc (0 : ℝ) 1 × X.carrier => (unitInterval.symm p.1, ν.toFun p.2) :=
  let D := Manifold.ProdOverHalfSpace.diffeomorph m (Icc (0 : ℝ) 1 × X.carrier) ∞
  D.contMDiff.comp ((unitInterval.contMDiff_symm.prodMap ν.contMDiff).comp D.symm.contMDiff)

/-- Two points of `[0, 1] × X` have the same image exactly when they are equal or exchanged by
`(t, x) ↦ (1 - t, ν x)`. -/
theorem mk_eq_mk_iff {p q : Icc (0 : ℝ) 1 × X.carrier} :
    mk ν p = mk ν q ↔ q = p ∨ q = (unitInterval.symm p.1, ν.toFun p.2) :=
  InvolutionQuotient.mk_eq_mk_iff (involutive_reflect ν)

instance : TopologicalSpace ν.IntervalBundle :=
  inferInstanceAs (TopologicalSpace (Quot _))

instance : CompactSpace ν.IntervalBundle :=
  inferInstanceAs (CompactSpace (Quot _))

instance : T2Space ν.IntervalBundle :=
  InvolutionQuotient.t2Space (involutive_reflect ν) (continuous_reflect ν)

/-- The charts of the twisted interval bundle are the charts of `[0, 1] × X`, read through local
inverses of the quotient map. -/
instance : ChartedSpace (EuclideanHalfSpace (m + 1)) ν.IntervalBundle :=
  IsLocalHomeomorph.chartedSpace (M := Manifold.ProdOverHalfSpace m (Icc (0 : ℝ) 1 × X.carrier))
    (InvolutionQuotient.isLocalHomeomorph_mk (involutive_reflect ν) (continuous_reflect ν)
      (reflect_ne_self ν)) Quot.mk_surjective

instance : IsManifold (𝓡∂ (m + 1)) ∞ ν.IntervalBundle :=
  InvolutionQuotient.isManifold (C := Manifold.ProdOverHalfSpace m (Icc (0 : ℝ) 1 × X.carrier))
    (involutive_reflect ν) (contMDiff_reflect ν) (reflect_ne_self ν)

/-- The quotient map is a local diffeomorphism, for the charts of `[0, 1] × X` with values in the
half-space of dimension `m + 1`. -/
theorem isLocalDiffeomorph_mk :
    IsLocalDiffeomorph (M := Manifold.ProdOverHalfSpace m (Icc (0 : ℝ) 1 × X.carrier))
      (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (mk ν) :=
  InvolutionQuotient.isLocalDiffeomorph_mk
    (C := Manifold.ProdOverHalfSpace m (Icc (0 : ℝ) 1 × X.carrier)) (involutive_reflect ν)
    (contMDiff_reflect ν) (reflect_ne_self ν)

end IntervalBundle

end Published2.FreeInvolution
