/-
The cone on a singular simplex of a star convex set.
-/
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval

/-!
# Cones on singular simplices

Let `Y` be a subset of a real topological vector space that is star convex about a point `b`.  The
cone with apex `b` turns a singular simplex of `Y` into a singular simplex of one dimension more,
whose vertex `0` is `b` and whose opposite face is the given simplex.

## Main definitions

* `Published2.SingularSimplex.cone b σ`: the cone with apex `b` on the singular simplex `σ`.
-/

open Set Topology

namespace Published2.SingularSimplex

variable {n : ℕ}

/-- The map that sends `s` and a point `x` of the face of a simplex opposite the vertex `v₀` to the
point `s v₀ + (1 - s) x` of the segment from `v₀` to `x`. -/
private def divide :
    C(unitInterval × stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 2))) where
  toFun p := ⟨Fin.cons (p.1 : ℝ) fun i => (1 - (p.1 : ℝ)) * p.2 i, by
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.cases p.1.2.1 (fun i => ?_) i
      exact mul_nonneg (sub_nonneg.2 p.1.2.2) (p.2.2.1 i)
    · rw [Fin.sum_univ_succ]
      simp [← Finset.mul_sum]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine Fin.cases (continuous_subtype_val.comp continuous_fst) (fun i => ?_) i
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

private theorem isQuotientMap_divide : IsQuotientMap (divide (n := n)) := by
  refine divide.continuous.isClosedMap.isQuotientMap divide.continuous fun t => ?_
  have h := stdSimplex.sum_eq_one t
  rw [Fin.sum_univ_succ, ← eq_sub_iff_add_eq'] at h
  refine (?_ : ∃ x : stdSimplex ℝ (Fin (n + 1)), ∀ i, (1 - t 0) * x i = t i.succ).elim fun x hx =>
    ⟨(⟨t 0, stdSimplex.zero_le t 0, stdSimplex.le_one t 0⟩, x), stdSimplex.ext (funext ?_)⟩
  · by_cases ht : 1 - t 0 = 0
    · rw [ht, Finset.sum_eq_zero_iff_of_nonneg fun i _ => stdSimplex.zero_le t _] at h
      exact ⟨stdSimplex.vertex 0, fun i => by rw [h i (Finset.mem_univ i), ht, zero_mul]⟩
    · refine ⟨⟨fun i => t i.succ * (1 - t 0)⁻¹, fun i => ?_, ?_⟩, fun i => mul_div_cancel₀ _ ht⟩
      · exact mul_nonneg (stdSimplex.zero_le t _)
          (inv_nonneg.2 (sub_nonneg.2 (stdSimplex.le_one t 0)))
      · rw [← Finset.sum_mul, h, mul_inv_cancel₀ ht]
  · exact Fin.cases rfl hx

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {Y : Set E}

/-- The cone `bσ` with apex `b` on a singular simplex `σ : Δⁿ → Y` of a set `Y` that is star convex
about `b`: the singular simplex `Δⁿ⁺¹ → Y` that maps the segment from the vertex `v₀` to each point
`x` of the opposite face affinely onto the segment from `b` to `σ(x)`.

See more: Miller, Lectures on Algebraic Topology, proof of Proposition 5.14; Boardman, The Cone Operator
in Singular Homology, Definition 5
Convention: the apex is the first vertex, as in Hatcher's `b[w₀, …, wₙ] = [b, w₀, …, wₙ]`; Munkres puts it last. -/
noncomputable def cone (b : Y) (hb : StarConvex ℝ (b : E) Y)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), Y)) : C(stdSimplex ℝ (Fin (n + 2)), Y) :=
  isQuotientMap_divide.lift
    ⟨fun p => ⟨(p.1 : ℝ) • (b : E) + (1 - (p.1 : ℝ)) • (σ p.2 : E),
      hb (σ p.2).2 p.1.2.1 (sub_nonneg.2 p.1.2.2) (by ring)⟩, by fun_prop⟩ <| by
    intro p q h
    have h0 : (p.1 : ℝ) = q.1 := DFunLike.congr_fun h 0
    have h1 (i) : (1 - (p.1 : ℝ)) * p.2 i = (1 - (q.1 : ℝ)) * q.2 i := DFunLike.congr_fun h i.succ
    refine Subtype.ext ?_
    rcases eq_or_ne (1 - (q.1 : ℝ)) 0 with hq | hq
    · simp [h0, hq]
    · have h2 : p.2 = q.2 := stdSimplex.ext (funext fun i => mul_left_cancel₀ hq (h0 ▸ h1 i))
      simp [h0, h2]

end Published2.SingularSimplex
