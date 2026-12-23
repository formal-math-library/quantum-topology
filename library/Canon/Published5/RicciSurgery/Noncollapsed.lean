/-
Noncollapsed Ricci flows with surgery.
-/
import Canon.Published5.RicciSurgery.Ancestor
import Canon.Riemannian.Ball
import Canon.Riemannian.CurvatureNorm
import Canon.Riemannian.VolumeMeasure

/-!
# Noncollapsed Ricci flows with surgery

* `Published5.RicciSurgery.SurgeryFlow.IsNoncollapsed F κ ρ`: the Ricci flow with surgery `F` is
  `κ`-noncollapsed on the scales up to `ρ`.
-/

open Set

universe u

namespace Published5.RicciSurgery

/-- The Ricci flow with surgery `F` is `κ`-noncollapsed on the scales up to `ρ`. Let `B` be a ball
of radius `r ≤ ρ` at the time `t`. If its points have met no surgery since the time `t - r²`, and
the norm of the curvature tensor was at most `r⁻²` there in this time, then the volume of `B` is at
least `κ r³`.

See more: Perelman (2003), Ricci flow with surgery on three-manifolds, 5.2 -/
def SurgeryFlow.IsNoncollapsed (F : SurgeryFlow.{u}) (κ ρ : ℝ) : Prop :=
  0 < κ ∧ ∀ (j : Fin (F.card + 1)) (t : Icc (F.start j) (F.finish j)) (x : F.carrier j),
    ∀ r ∈ Ioc 0 ρ,
      (∀ y ∈ Riemannian.ball (F.metric j t) x r, ∀ s ∈ Icc (t - r ^ 2) (t : ℝ),
        ∃ i z, s ∈ Icc (F.start i) (F.finish i) ∧ F.IsAncestor ⟨i, z⟩ ⟨j, y⟩ ∧
          Riemannian.curvatureNorm (F.metric i s) z ≤ (r ^ 2)⁻¹) →
      ENNReal.ofReal (κ * r ^ 3) ≤
        Riemannian.volumeMeasure (F.metric j t) (Riemannian.ball (F.metric j t) x r)

end Published5.RicciSurgery
