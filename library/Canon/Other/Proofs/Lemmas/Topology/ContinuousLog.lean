import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# Continuous logarithms

The exponential is a covering of the punctured plane, so functions without zeros on simply
connected spaces have continuous logarithms.
-/

namespace Canon

open Complex

/-- A zero-free function on a simply connected and locally path-connected space has a continuous
logarithm. -/
theorem exists_continuous_log {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {f : X → ℂ} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) :
    ∃ θ : X → ℂ, Continuous θ ∧ ∀ x, exp (θ x) = f x := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun x => (⟨f x, h0 x⟩ : {z : ℂ // z ≠ 0}), hf.subtype_mk _⟩ x₀ (log (f x₀))
    (Subtype.ext (exp_log (h0 x₀)))
  exact ⟨F, F.continuous, fun x => congrArg Subtype.val (congrFun hF x)⟩

/-- A null-homotopic map to the punctured plane has a continuous square root. -/
theorem exists_sq_root_of_nullhomotopic {X : Type*} [TopologicalSpace X]
    {f : C(X, {z : ℂ // z ≠ 0})} (hf : f.Nullhomotopic) :
    ∃ g : X → ℂ, Continuous g ∧ ∀ x, g x * g x = (f x : ℂ) := by
  obtain ⟨y, ⟨H⟩⟩ := hf
  have h₀ : ∀ a, H.symm.toContinuousMap (0, a) =
      (⟨exp (log (y : ℂ)), exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) := fun a => by
    refine (H.symm.apply_zero a).trans ?_
    exact Subtype.ext (exp_log y.2).symm
  let L := isCoveringMap_exp.liftHomotopy H.symm.toContinuousMap
    (ContinuousMap.const X (log (y : ℂ))) h₀
  refine ⟨fun x => exp (L (1, x) / 2), by fun_prop, fun x => ?_⟩
  have h := congrFun (isCoveringMap_exp.liftHomotopy_lifts H.symm.toContinuousMap
    (ContinuousMap.const X (log (y : ℂ))) h₀) (1, x)
  rw [← exp_add, add_halves]
  exact (congrArg Subtype.val h).trans (congrArg Subtype.val (H.symm.apply_one x))

end Canon
