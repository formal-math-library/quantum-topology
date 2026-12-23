import Canon.Other.Proofs.Lemmas.Manifold.SpinBall.TurnParity
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveClasses
import Canon.Other.Proofs.Lemmas.Topology.TubeClassExtension

/-!
# Periodic curves as loops

A periodic curve in a set is a loop in it, and periodic curves joined in the set by a periodic
family give loops of one class.

## Main results

* `Canon.exists_circleLoop`
* `Canon.loopHomologyClass_eq_of_periodic`
-/

noncomputable section

open Set Function
open scoped Real

namespace Canon

/-- A periodic curve in a set is a loop in it. -/
theorem exists_circleLoop {Y : Type} [TopologicalSpace Y] {S : Set Y} {f : ℝ → Y}
    (hf : Continuous f) (hp : Periodic f 1) (hS : ∀ t, f t ∈ S) :
    ∃ γ : C(Circle, ↥S), ∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : Y) = f t := by
  obtain ⟨γ, hγ⟩ := exists_circleMap_of_periodic (hf.subtype_mk hS) fun t => Subtype.ext (hp t)
  exact ⟨γ, fun t => congrArg Subtype.val (hγ t)⟩

/-- Loops joined by a periodic family of curves in a set have one class there. -/
theorem loopHomologyClass_eq_of_periodic {Y : Type} [TopologicalSpace Y] {S : Set Y}
    {H : ℝ → ℝ → Y} (hc : Continuous (uncurry H)) (hp : ∀ u t, H u (t + 1) = H u t)
    (hS : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, H u t ∈ S) {a b : C(Circle, ↥S)}
    (ha : ∀ t : ℝ, (a (Circle.exp (2 * π * t)) : Y) = H 0 t)
    (hb : ∀ t : ℝ, (b (Circle.exp (2 * π * t)) : Y) = H 1 t) :
    loopHomologyClass a = loopHomologyClass b := by
  obtain ⟨g, hg⟩ := SpinBall.exists_continuousMap_circle
    (⟨fun q => ⟨H q.1 q.2, hS q.1 q.1.2 q.2⟩,
      (hc.comp (by fun_prop : Continuous fun q : unitInterval × ℝ => ((q.1 : ℝ), q.2))).subtype_mk
        _⟩ : C(unitInterval × ℝ, ↥S)) fun s t => Subtype.ext (hp s t)
  have hsurj : ∀ w : Circle, ∃ t : ℝ, Circle.exp (2 * π * t) = w := fun w => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    exact ⟨θ / (2 * π), by field_simp⟩
  refine loopHomologyClass_eq_of_homotopic
    ⟨{ toContinuousMap := g, map_zero_left := fun w => ?_, map_one_left := fun w => ?_ }⟩
  · obtain ⟨t, rfl⟩ := hsurj w
    exact Subtype.ext ((congrArg Subtype.val (hg 0 t)).trans (ha t).symm)
  · obtain ⟨t, rfl⟩ := hsurj w
    exact Subtype.ext ((congrArg Subtype.val (hg 1 t)).trans (hb t).symm)

end Canon

end
