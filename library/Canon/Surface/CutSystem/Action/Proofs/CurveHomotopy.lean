/-
Closed curves read on the line and isotopies of compact surfaces.
-/
import Canon.Bridge.Proofs.Surface.DiffeomorphIsotopy
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.Surface.SmoothIsotopyHomotopy
import Canon.Surface.CutSystem.Action

/-!
# Curves and isotopies

Periodic curves are maps of the circle, homotopies of such maps are free homotopies of the
curves, and a homeomorphism of a compact surface is carried by an isotopy to a diffeomorphism.

## Main results

* `Surface.exists_circleMap_of_periodic`
* `Surface.LoopHomotopic.of_family`
-/

open Set Function
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace Surface

/-- Every periodic continuous curve is a map of the circle read on the line. -/
theorem exists_circleMap_of_periodic {X : Type*} [TopologicalSpace X] {γ : ℝ → X}
    (hγ : Continuous γ) (hp : Function.Periodic γ 1) :
    ∃ c : C(Circle, X), ∀ t : ℝ, c (Circle.exp (2 * Real.pi * t)) = γ t := by
  let q : Path (γ 0) (γ 0) :=
    { toFun := fun t => γ (t : ℝ)
      continuous_toFun := hγ.comp continuous_subtype_val
      source' := rfl
      target' := by simpa using hp 0 }
  obtain ⟨c, hc⟩ := FundamentalGroup.exists_circleMap q
  refine ⟨c, fun t => ?_⟩
  have he : Circle.exp (2 * Real.pi * t) = Circle.exp (2 * Real.pi * Int.fract t) := by
    rw [← Int.fract_add_floor t, Int.fract_add_intCast, Int.fract_fract, mul_add,
      Circle.exp_add, mul_comm (2 * Real.pi) (⌊t⌋ : ℝ), Circle.exp_int_mul_two_pi, mul_one]
  have hg : γ t = γ (Int.fract t) := by
    conv_lhs => rw [← Int.fract_add_floor t]
    simpa using hp.int_mul ⌊t⌋ (Int.fract t)
  rw [he, hg]
  exact hc ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

/-- Homotopic maps of the circle, read on the line, are freely homotopic. -/
theorem LoopHomotopic.of_homotopic {X : Type*} [TopologicalSpace X] {c c' : C(Circle, X)}
    (h : c.Homotopic c') {γ γ' : ℝ → X} (hc : ∀ t : ℝ, c (Circle.exp (2 * Real.pi * t)) = γ t)
    (hc' : ∀ t : ℝ, c' (Circle.exp (2 * Real.pi * t)) = γ' t) : LoopHomotopic γ γ' := by
  obtain ⟨H⟩ := h
  refine ⟨fun q => H (Set.projIcc 0 1 zero_le_one q.1, Circle.exp (2 * Real.pi * q.2)), ?_,
    fun t => ?_, fun t => ?_, fun u t => ?_⟩
  · exact H.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
      (Circle.exp.continuous.comp (by fun_prop)))
  · simp [Set.projIcc_left, hc]
  · simp [Set.projIcc_right, hc']
  · simp [mul_add, Circle.exp_add, Circle.exp_two_pi]

/-- An isotopy moves a closed curve within its free homotopy class. -/
theorem LoopHomotopic.of_family {X : Type*} [TopologicalSpace X] {G : I → X ≃ₜ X}
    (hG : Continuous fun q : I × X => G q.1 q.2) (h0 : G 0 = Homeomorph.refl X) {γ : ℝ → X}
    (hγ : Continuous γ) (hp : Function.Periodic γ 1) : LoopHomotopic γ (fun t => G 1 (γ t)) := by
  refine ⟨fun q => G (Set.projIcc 0 1 zero_le_one q.1) (γ q.2), ?_, fun t => ?_, fun t => ?_,
    fun u t => congrArg (G _) (hp t)⟩
  · exact Continuous.comp (g := fun q : I × X => G q.1 q.2) hG
      (((continuous_projIcc (h := zero_le_one)).comp continuous_fst).prodMk
        (hγ.comp continuous_snd))
  · simp [Set.projIcc_left, h0]
  · simp [Set.projIcc_right]

end Surface
