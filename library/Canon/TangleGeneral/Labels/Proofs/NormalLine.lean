import Canon.Lemmas.TangleGeneral.HyperplaneNormal
import Canon.TangleGeneral.Labels.Proofs.PathsTo

/-!
# Paths of hyperplanes and paths of unit normals

A path of hyperplanes that ends at the hyperplane orthogonal to a unit vector has exactly one path
of unit normals ending at that vector, and the two spaces of paths are homeomorphic.

## Main definitions

* `TangleGeneral.normalPaths hc v`: paths of normals to `v` are paths of hyperplanes to its
  hyperplane.
-/

open Metric Module unitInterval

noncomputable section

namespace TangleGeneral

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {c : ℕ} (hc : finrank ℝ E = c + 1) (v : sphere (0 : E) 1)

/-- The paths of hyperplanes to the hyperplane of `v`, evaluated. -/
def hyperplanePathEval : C(PathsTo (orthHyperplane hc v) × I, RealGrassmannian c E) where
  toFun q := q.1.1 q.2
  continuous_toFun := by fun_prop

/-- The unit normals along the paths of hyperplanes to the hyperplane of `v`. -/
def pathNormal : C(PathsTo (orthHyperplane hc v) × I, sphere (0 : E) 1) :=
  normalLift hc (hyperplanePathEval hc v) fun γ => γ.2

/-- **Paths of normals ending at `v` are paths of hyperplanes ending at its hyperplane.** -/
def normalPaths : PathsTo v ≃ₜ PathsTo (orthHyperplane hc v) where
  toFun γ := ⟨ContinuousMap.comp ⟨_, continuous_orthHyperplane hc⟩ γ.1,
    congrArg (orthHyperplane hc) γ.2⟩
  invFun γ := ⟨(pathNormal hc v).comp ⟨fun t => (γ, t), continuous_const.prodMk continuous_id⟩,
    normalLift_one hc (hyperplanePathEval hc v) (fun δ => δ.2) γ⟩
  left_inv γ := by
    refine Subtype.ext (DFunLike.coe_injective ?_)
    exact (isCoveringMap_orthHyperplane hc).eq_of_comp_eq
      ((pathNormal hc v).continuous.comp (continuous_const.prodMk continuous_id))
      γ.1.continuous
      (funext fun t => orthHyperplane_normalLift hc (hyperplanePathEval hc v) (fun δ => δ.2) (_, t))
      1 ((normalLift_one hc (hyperplanePathEval hc v) (fun δ => δ.2) _).trans γ.2.symm)
  right_inv γ := by
    ext1; ext1 t
    exact orthHyperplane_normalLift hc (hyperplanePathEval hc v) (fun δ => δ.2) (γ, t)
  continuous_toFun := ((ContinuousMap.continuous_postcomp _).comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    exact (pathNormal hc v).continuous

end TangleGeneral
