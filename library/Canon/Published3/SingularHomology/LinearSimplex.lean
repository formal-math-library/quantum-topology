/-
Linear singular simplices of subsets of a vector space.
-/
import Canon.Lemmas.SingularCohomology.Simplex
import Mathlib.Analysis.Convex.Hull

/-!
# Linear singular simplices

## Main definition

* `Published3.linearSimplex v h`: the linear singular simplex `[v₀, …, v_m]` of a subset of a real
  topological vector space.
-/

namespace Published3

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E]

/-- The **linear singular simplex** `[v₀, …, v_m]` of a subset `S` of a real topological vector
space: the map from the standard `m`-simplex to `S` that sends the point with the barycentric
coordinates `t₀, …, t_m` to `t₀ v₀ + ⋯ + t_m v_m`.  It is defined when `S` contains the convex hull
of the points `v₀, …, v_m`; they may be dependent, or equal.

See more: standard notion (Friedl, Algebraic Topology I–VI, §43.8, proof of Lemma 43.25 (notation); Møller,
From singular chains to Alexander Duality, 1.21; Martelli, An Introduction to Geometric Topology,
arXiv:1610.02592, 13.2.5) -/
def linearSimplex {S : Set E} {m : ℕ} (v : Fin (m + 1) → E)
    (h : convexHull ℝ (Set.range v) ⊆ S) : C(stdSimplex ℝ (Fin (m + 1)), S) where
  toFun t := ⟨SingularSimplex.affine v t,
    h ((convex_convexHull ℝ _).sum_mem (fun i _ => t.2.1 i) t.2.2
      fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))⟩
  continuous_toFun := (SingularSimplex.affine v).continuous.subtype_mk _

end Published3
