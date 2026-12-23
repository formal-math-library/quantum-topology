import Canon.Knot.Basic
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# A smooth knot as a link

A smooth knot in a manifold is a smooth embedding of the circle. It is a link with exactly one
component.

## Main definitions

* `Published2.SmoothKnot.toLink`: the link with one component given by a smoothly embedded circle.
-/

namespace Published2

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth knot in the Hausdorff smooth manifold `M`, regarded as a link with exactly one
component. The knot is a smooth embedding `γ` of the unit circle of the complex plane, that is, a
smooth injective map whose differential is injective everywhere; the only component of the link is
the closed curve `t ↦ γ (exp (i t))`, run in the direction of the circle.

See more: standard textbooks
See more: cdm-vassiliev-book p.17
Convention: the manifold may have any dimension and a boundary, the source's case being `ℝ³`; a component of a link is a curve of period `2π` on the line. -/
noncomputable def SmoothKnot.toLink [IsManifold I ∞ M] [T2Space M] (γ : Circle → M)
    (hγ : ContMDiff (𝓡 1) I ∞ γ) (hinj : Function.Injective γ)
    (hd : ∀ z, Function.Injective (mfderiv (𝓡 1) I γ z)) : Knot.Link I M 1 where
  toFun _ t := γ (Circle.exp t)
  contMDiff' _ := hγ.comp contMDiff_circleExp
  periodic' _ := Circle.periodic_exp.comp γ
  mfderiv_ne_zero' _ _ :=
    Manifold.mfderiv_comp_circleExp_ne_zero (hγ.mdifferentiableAt (by simp)) (hd _)
  injective' i j s t h := by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (hinj h)
    exact ⟨Subsingleton.elim i j, m, by linarith⟩

end Published2
