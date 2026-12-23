import Canon.Other.Proofs.Lemmas.Topology.CWComplex.SemilocallySimplyConnected
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Canon.Other.Proofs.Lemmas.Topology.LoopCurve
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Kernels on fundamental groups as maps of the circle

A map fails to be injective on fundamental groups exactly where some closed curve that is not
null-homotopic has a null-homotopic image.

## Main results

* `Canon.exists_circleMap_of_not_injective`
* `Canon.nullhomotopic_of_injective`
* `Canon.nullhomotopic_of_simplyConnectedSpace`
-/

noncomputable section

open Topology
open scoped Real unitInterval

namespace Canon

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem surjective_exp_two_pi : Function.Surjective fun t : I => Circle.exp (2 * π * t) := by
  intro z
  obtain ⟨y, rfl⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective z
  obtain ⟨a, ha, rfl⟩ := (AddCircle.coe_image_Ico_eq (1 : ℝ) 0).ge (Set.mem_univ y)
  refine ⟨⟨a, ha.1, by linarith [ha.2]⟩, ?_⟩
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  simp

/-- Loops homotopic relative to their ends trace homotopic closed curves. -/
theorem homotopic_circleCurve {x : X} {p q : Path x x} (h : p.Homotopic q) :
    p.circleCurve.Homotopic q.circleCurve := by
  obtain ⟨H⟩ := h
  have hq : IsQuotientMap fun w : I × I => (w.1, Circle.exp (2 * π * w.2)) :=
    IsQuotientMap.of_surjective_continuous
      (Function.surjective_id.prodMap surjective_exp_two_pi) (by fun_prop)
  have hG : ∀ w : I × I, (H.eval w.1).circleCurve (Circle.exp (2 * π * w.2)) = H w := fun w =>
    Path.circleCurve_exp _ _
  refine ⟨⟨⟨fun w => (H.eval w.1).circleCurve w.2, hq.continuous_iff.2 ?_⟩, fun z => ?_,
    fun z => ?_⟩⟩
  · exact H.continuous.congr fun w => (hG w).symm
  · obtain ⟨t, rfl⟩ := surjective_exp_two_pi z
    exact (hG (0, t)).trans ((H.apply_zero t).trans (p.circleCurve_exp t).symm)
  · obtain ⟨t, rfl⟩ := surjective_exp_two_pi z
    exact (hG (1, t)).trans ((H.apply_one t).trans (q.circleCurve_exp t).symm)

/-- The loop that runs once round the circle. -/
def turnLoop : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2 * π * t)
  source' := by simp
  target' := by simp

/-- A loop whose closed curve is null-homotopic is trivial. -/
theorem homotopic_refl_of_nullhomotopic_circleCurve {x : X} {p : Path x x}
    (h : p.circleCurve.Nullhomotopic) : p.Homotopic (Path.refl x) := by
  have key := (h.path_map_homotopic turnLoop (Path.refl 1)).pathCast
    p.circleCurve_one.symm p.circleCurve_one.symm
  convert key using 1
  · exact Path.ext (funext fun t => (p.circleCurve_exp t).symm)
  · exact Path.ext (funext fun _ => p.circleCurve_one.symm)

/-- Where a map is not injective on fundamental groups, some closed curve that is not
null-homotopic has a null-homotopic image. -/
theorem exists_circleMap_of_not_injective (f : C(X, Y)) {x : X}
    (hf : ¬ Function.Injective (FundamentalGroup.map f x)) :
    ∃ γ : C(Circle, X), γ 1 = x ∧ ¬ γ.Nullhomotopic ∧ (f.comp γ).Nullhomotopic := by
  rw [fundamentalGroup_map_injective_iff] at hf
  push Not at hf
  obtain ⟨q, hq, hne⟩ := hf
  induction q using Path.Homotopic.Quotient.ind with | mk p => ?_
  refine ⟨p.circleCurve, p.circleCurve_one, fun h => hne
    (Path.Homotopic.Quotient.eq.2 (homotopic_refl_of_nullhomotopic_circleCurve h)), f x, ?_⟩
  have h1 : (p.map f.continuous).Homotopic (Path.refl (f x)) := Path.Homotopic.Quotient.eq.1 hq
  have h2 : f.comp p.circleCurve = (p.map f.continuous).circleCurve := ContinuousMap.ext fun z => by
    obtain ⟨t, rfl⟩ := surjective_exp_two_pi z
    simp [Path.circleCurve_exp]
  have h3 : (Path.refl (f x)).circleCurve = ContinuousMap.const Circle (f x) :=
    ContinuousMap.ext fun z => by
      obtain ⟨t, rfl⟩ := surjective_exp_two_pi z
      simp [Path.circleCurve_exp]
  rw [h2, ← h3]
  exact homotopic_circleCurve h1

/-- A map that is injective on fundamental groups at a point of a closed curve with null-homotopic
image shows the curve to be null-homotopic. -/
theorem nullhomotopic_of_injective (f : C(X, Y)) (γ : C(Circle, X))
    (hf : Function.Injective (FundamentalGroup.map f (γ 1)))
    (h : (f.comp γ).Nullhomotopic) : γ.Nullhomotopic := by
  have h1 := h.path_map_homotopic turnLoop (Path.refl 1)
  have h2 : (turnLoop.map γ.continuous).Homotopic (Path.refl (γ 1)) := by
    refine Path.Homotopic.Quotient.eq.1 ((fundamentalGroup_map_injective_iff f (γ 1)).1 hf _
      (Path.Homotopic.Quotient.eq.2 ?_))
    exact h1
  refine ⟨γ 1, ?_⟩
  have h3 := homotopic_circleCurve h2
  convert h3 using 1 <;> refine ContinuousMap.ext fun z => ?_ <;>
    obtain ⟨t, rfl⟩ := surjective_exp_two_pi z <;> simp [Path.circleCurve_exp, turnLoop]

/-- In a simply connected space every closed curve is null-homotopic. -/
theorem nullhomotopic_of_simplyConnectedSpace {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] (f : C(Circle, X)) : f.Nullhomotopic := by
  refine ⟨f 1, ?_⟩
  have h := homotopic_circleCurve
    (SimplyConnectedSpace.paths_homotopic (turnLoop.map f.continuous) (Path.refl (f 1)))
  convert h using 1 <;> refine ContinuousMap.ext fun z => ?_ <;>
    obtain ⟨t, rfl⟩ := surjective_exp_two_pi z <;> simp [Path.circleCurve_exp, turnLoop]

end Canon

end
