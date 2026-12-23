import Canon.AlgebraicTopology.Operad.RectilinearCubes
import Canon.Topology.ConfigurationSpace.Maps
import Mathlib.Topology.ContinuousMap.Basic

/-!
# The centres of little cubes

A rectilinear embedding of `□^k × I` in the open cube `□^k = (-1, 1)^k` puts disjoint boxes in the
cube, one for every element of `I`. Their centres are distinct points of the cube. This compares
the operations of the little `k`-cubes operad with configurations of points.

## Main definitions

* `Published3.cubeCentres k I`: the map from the rectilinear embeddings to the configuration space.
-/

namespace Published3

open Operad

/-- **The map of centres**, from the space `Rect(□^k × I, □^k)` of the rectilinear embeddings of
`□^k × I` in the open cube `□^k` to the configuration space `Conf(I; □^k)`. It is evaluation at the
origin `0` of `□^k`: an embedding `f` goes to the injective map `i ↦ f(0, i)`. For `I = {1, …, n}`
the source is the space of the operations with `n` inputs of the little `k`-cubes operad.

See more: lurie-ha p.762
Convention: a rectilinear embedding is given by its coefficients (a, b), one pair for every i in I: on the i-th cube it is x ↦ a x + b. The set I need not be finite. -/
def cubeCentres (k : ℕ) (I : Type*) :
    C({c : I → (Fin k → ℝ) × (Fin k → ℝ) // IsRectEmbedding c},
      TopCat.configurationSpace I (openCube k)) :=
  have h₀ : (0 : Fin k → ℝ) ∈ openCube k := Set.mem_univ_pi.2 fun _ => by simp
  { toFun := fun c => ⟨fun i => ⟨rectilinearMap (c.1 i) 0, c.2.2.1 i h₀⟩, fun i j hij => by
      by_contra hne
      exact Set.disjoint_left.1 (c.2.2.2 hne) ⟨0, h₀, rfl⟩ ⟨0, h₀, (congrArg Subtype.val hij).symm⟩⟩
    continuous_toFun := by
      refine .subtype_mk (continuous_pi fun i => .subtype_mk (continuous_pi fun j => ?_) _) _
      have h := (continuous_apply i).comp (continuous_subtype_val (p := IsRectEmbedding (k := k)))
      exact (((continuous_apply j).comp h.fst).mul_const _).add ((continuous_apply j).comp h.snd) }

end Published3
