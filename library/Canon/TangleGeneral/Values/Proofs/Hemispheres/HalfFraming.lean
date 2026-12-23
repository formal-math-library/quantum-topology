import Canon.TangleGeneral.Values.Proofs.Hemispheres.Labels
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Segments in the halves of the boundary sphere

The sphere without a pole retracts onto each of its points along segments of its stereographic
coordinates.

## Main definitions

* `TangleGeneral.Values.poleSegment v x₀`: the segments of a half towards a point of it.
* `TangleGeneral.Values.poleRetraction`: the segments, run backwards.

## Main results

* `TangleGeneral.Values.poleRetraction_spec`: a half retracts onto each of its points.
-/

open CategoryTheory Opposite Simplicial Metric Module unitInterval HigherTangle

noncomputable section

namespace TangleGeneral.Values

variable {m : ℕ}

/-- The stereographic coordinates of the sphere without the point opposite to `v`. -/
def poleChart (v : RadiusSphere m) : offPole m v ≃ₜ (ℝ ∙ (-v.1))ᗮ :=
  let h := stereographic (v := -v.1) (by rw [norm_neg, norm_eq_of_mem_sphere])
  ((Homeomorph.setCongr (show offPole m v = h.source from Set.ext fun p =>
      ⟨fun hp e => hp (congrArg Subtype.val e), fun hp e => hp (Subtype.ext e)⟩)).trans
    h.toHomeomorphSourceTarget).trans
      ((Homeomorph.setCongr (stereographic_target _)).trans (Homeomorph.Set.univ _))

/-- **The segments of a half towards a point of it**, in stereographic coordinates. -/
def poleSegment (v : RadiusSphere m) (x₀ : offPole m v) : C(I × offPole m v, offPole m v) where
  toFun q := (poleChart v).symm
    ((1 - (q.1 : ℝ)) • poleChart v x₀ + (q.1 : ℝ) • poleChart v q.2)
  continuous_toFun := (poleChart v).symm.continuous.comp
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const).add
      ((continuous_subtype_val.comp continuous_fst).smul
        ((poleChart v).continuous.comp continuous_snd)))

variable (v : RadiusSphere m)

/-- They start at the point. -/
@[simp]
theorem poleSegment_zero (x₀ : offPole m v) (x : offPole m v) : poleSegment v x₀ (0, x) = x₀ := by
  simp [poleSegment]

/-- They end at the given points. -/
@[simp]
theorem poleSegment_one (x₀ : offPole m v) (x : offPole m v) : poleSegment v x₀ (1, x) = x := by
  simp [poleSegment]

/-- The segment of the point is constant. -/
@[simp]
theorem poleSegment_self (x₀ : offPole m v) (t : I) : poleSegment v x₀ (t, x₀) = x₀ := by
  simp [poleSegment, ← add_smul]

/-- The segments of a half, run backwards. -/
def poleRetraction (x₀ : offPole m v) : C(I × offPole m v, offPole m v) :=
  (poleSegment v x₀).comp ⟨fun q => (σ q.1, q.2),
    (continuous_symm.comp continuous_fst).prodMk continuous_snd⟩

/-- A half retracts onto each of its points. -/
theorem poleRetraction_spec (x₀ x : offPole m v) (t : I) :
    poleRetraction v x₀ (0, x) = x ∧ poleRetraction v x₀ (1, x) = x₀ ∧
      poleRetraction v x₀ (t, x₀) = x₀ := by
  simp [poleRetraction]

end TangleGeneral.Values
