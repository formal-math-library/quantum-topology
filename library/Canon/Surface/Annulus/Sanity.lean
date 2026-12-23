/-
Tests for the standard orientation of the annulus.
-/
import Canon.Surface.Annulus
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.Circle
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold3.MappingTorus.Basic

/-!
# Tests for `Skein.annulusOrientation`

The covering `(s, t) ↦ (exp (i s), t)` of the annulus by the plane preserves orientation, this
determines the orientation, and the opposite orientation is another one.  Turning over the line,
turning over the circle and exchanging the two factors reverse the orientation.
-/

noncomputable section

namespace Skein.AnnulusSanity

open scoped Manifold
open Module

/-- The real line oriented by the vector `1`. -/
abbrev line : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
    (finCongr (finrank_self ℝ).symm)).orientation

/-- The covering `(s, t) ↦ (exp (i s), t)` preserves orientation. -/
theorem preserves_cover :
    (line.prod line).Preserves annulusOrientation (Prod.map Circle.exp (id : ℝ → ℝ)) :=
  Manifold.Orientation.Preserves.prodMap Surface.preserves_circleExp
    (fun t => Manifold.Orientation.preservesAt_id Manifold3.realLine t)
    (fun s => Manifold.mdifferentiableAt_circleExp s) mdifferentiable_id

/-- The opposite orientation is another one: the covering preserves it at no point. -/
theorem not_preservesAt_neg (p : ℝ × ℝ) :
    ¬ (line.prod line).PreservesAt (-annulusOrientation) (Prod.map Circle.exp (id : ℝ → ℝ)) p :=
  (preserves_cover p).not_neg

/-- The covering determines the orientation. -/
theorem eq_of_preserves {o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ)}
    (h : (line.prod line).Preserves o (Prod.map Circle.exp (id : ℝ → ℝ))) :
    o = annulusOrientation :=
  Manifold.Orientation.eq_of_preserves_of_surjective
    (Circle.exp_surjective.prodMap Function.surjective_id) h preserves_cover

/-- Turning over the line reverses the orientation. -/
theorem reverses_flip_line :
    annulusOrientation.Reverses annulusOrientation (Prod.map id fun t : ℝ => -t) := by
  rw [Manifold.Orientation.Reverses, annulusOrientation, ← Manifold.Orientation.prod_neg]
  exact Manifold.Orientation.Preserves.prodMap
    (fun z => Manifold.Orientation.preservesAt_id Surface.circleOrientation z)
    (fun t => Manifold3.preservesAt_neg_realLine_neg t) mdifferentiable_id
    (mdifferentiable_id.neg)

/-- Turning over the circle reverses the orientation. -/
theorem reverses_flip_circle :
    annulusOrientation.Reverses annulusOrientation
      (Prod.map (fun z : Circle => z⁻¹) (id : ℝ → ℝ)) := by
  rw [Manifold.Orientation.Reverses, annulusOrientation, ← Manifold.Orientation.neg_prod]
  exact Manifold.Orientation.Preserves.prodMap Surface.reverses_circleOrientation_inv
    (fun t => Manifold.Orientation.preservesAt_id Manifold3.realLine t)
    ((contMDiff_inv (𝓡 1) 1).mdifferentiable one_ne_zero) mdifferentiable_id

/-- The exchange of the factors reverses the orientation: the circle comes first. -/
theorem reverses_swap :
    annulusOrientation.Reverses (Manifold3.realLine.prod Surface.circleOrientation) Prod.swap :=
  Manifold.Orientation.reverses_prod_swap_of_odd _ _ (by simp)

end Skein.AnnulusSanity

end
