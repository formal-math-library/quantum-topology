import Canon.Other.Proofs.Lemmas.Subfactor.GraphWalks
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The growth of walks bounds the graph norm

If every vertex of a graph is reached from the base point and there are at most `s ^ n` walks of
length `n` from the base point, then the norm of the graph is at most `s`: for `r > s` the
generating function `x ↦ ∑ n, W n x r⁻ⁿ` of the walks to `x` is a positive super-eigenvector of
the adjacency matrix with eigenvalue `r`.

## Main results

* `Canon.Subfactor.PointedGraph.graphNorm_le_of_walkCount_le`
* `Canon.Subfactor.IsRowData.tsum_walkCount_eq`
-/

noncomputable section

open scoped ENNReal ComplexOrder
open Module

namespace Canon.Subfactor

universe u

namespace PointedGraph

variable (G : PointedGraph.{u})

/-- A bound `s ^ n` for the number of walks of length `n` from the base point of a connected graph
bounds its norm by `s`. -/
theorem graphNorm_le_of_walkCount_le (hconn : ∀ x, ∃ n, G.walkCount n G.base x ≠ 0) {s : ℝ}
    (hs : 0 ≤ s) (hle : ∀ n, ∑' x, G.walkCount n G.base x ≤ ENNReal.ofReal (s ^ n)) :
    G.graphNorm ≤ ENNReal.ofReal s := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set r : ℝ := s + ε
  have hε' : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hr : 0 < r := by positivity
  rw [show ENNReal.ofReal s + (ε : ℝ≥0∞) = ENNReal.ofReal r by
    rw [ENNReal.ofReal_add hs hε'.le, ENNReal.ofReal_coe_nnreal]]
  let c : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (r⁻¹ ^ n)
  let g : G.V → ℝ≥0∞ := fun x => ∑' n, G.walkCount n G.base x * c n
  have hc : ∀ n, c n = ENNReal.ofReal r * c (n + 1) := fun n => by
    rw [← ENNReal.ofReal_mul hr.le, pow_succ', ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have hg : ∀ x, g x ≠ ⊤ := fun x => by
    have hq : s / r < 1 := (div_lt_one hr).2 (lt_add_of_pos_right s hε')
    have hq0 : 0 ≤ s / r := div_nonneg hs hr.le
    refine ne_top_of_le_ne_top
      (b := ∑' n, ENNReal.ofReal ((s / r) ^ n)) ?_ (ENNReal.tsum_le_tsum fun n => ?_)
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg hq0 n)
        (summable_geometric_of_lt_one hq0 hq)]
      exact ENNReal.ofReal_ne_top
    · rw [div_eq_mul_inv, mul_pow, ENNReal.ofReal_mul (pow_nonneg hs n)]
      exact mul_le_mul' ((ENNReal.le_tsum x).trans (hle n)) le_rfl
  have hpos : ∀ x, g x ≠ 0 := fun x h0 => by
    obtain ⟨n, hn⟩ := hconn x
    exact mul_ne_zero hn (ENNReal.ofReal_pos.2 (pow_pos (inv_pos.2 hr) n)).ne'
      (ENNReal.tsum_eq_zero.1 h0 n)
  have hstep : ∀ (x : G.V) (t : Finset G.V),
      ∑ y ∈ t, (G.mult x y : ℝ≥0∞) * g y ≤ ENNReal.ofReal r * g x := fun x t => by
    calc ∑ y ∈ t, (G.mult x y : ℝ≥0∞) * g y
        ≤ ∑' y, (G.mult x y : ℝ≥0∞) * g y := ENNReal.sum_le_tsum t
      _ = ∑' n, G.walkCount (n + 1) G.base x * c n := by
          simp only [g, ← ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_comm]
          refine tsum_congr fun n => ?_
          rw [walkCount_succ, ← ENNReal.tsum_mul_right]
          exact tsum_congr fun y => by rw [G.mult_comm y x, mul_comm _ (G.mult x y : ℝ≥0∞),
            mul_assoc]
      _ = ENNReal.ofReal r * ∑' n, G.walkCount (n + 1) G.base x * c (n + 1) := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun n => by rw [hc n]; ring
      _ ≤ ENNReal.ofReal r * g x :=
          mul_le_mul_of_nonneg_left
          (ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective
            fun n => G.walkCount n G.base x * c n) zero_le
  refine G.graphNorm_le_of_superEigen (fun x => (g x).toReal)
    (fun x => ENNReal.toReal_pos (hpos x) (hg x)) hr.le fun x t => ?_
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hg x)) (hstep x t)
  rw [ENNReal.toReal_sum fun y _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hg y)] at h
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le] using h

end PointedGraph

variable {A : ℕ → Type u} [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)] [∀ k, StarRing (A k)]
  {e : ∀ k, A (k + 2)} {ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1)} {φ : ∀ k, A k →ₗ[ℂ] ℂ} {τ : ℝ}

/-- The walks of length `k` from the base point of the principal graph are as many as the
multiplicities in the unit of the minimal projections of `A k` together. -/
theorem IsRowData.tsum_walkCount_eq (h : IsRowData e ι φ τ) [∀ k, FiniteDimensional ℂ (A k)]
    [∀ k, StarModule ℂ (A k)] (h₀ : IsMinimalProjection (1 : A 0)) (k : ℕ) {S : Finset (A k)}
    (hS : ∀ s ∈ S, IsMinimalProjection s)
    (hS' : ∀ q, IsMinimalProjection q → ∃! s, s ∈ S ∧ ∃ v, star v * v = q ∧ v * star v = s) :
    ∑' x, (principalPart e ι h₀).walkCount k (principalPart e ι h₀).base x =
      ((∑ s ∈ S, finrank ℂ (cornerSubspace 1 s) : ℕ) : ℝ≥0∞) := by
  classical
  let f : {r // r ∈ S} → (principalPart e ι h₀).V := fun r => h.foldVertex k r.1 (hS _ r.2)
  have hf : Function.Injective f := fun r r' hrr => Subtype.ext <| by
    obtain ⟨v, hv⟩ := (h.foldVertex_eq_iff k r.1 r'.1 (hS _ r.2) (hS _ r'.2)).1 hrr
    exact (hS' r.1 (hS _ r.2)).unique ⟨r.2, exists_partialIsometry_refl (hS _ r.2).1⟩
      ⟨r'.2, v, hv⟩
  rw [← hf.tsum_eq fun x hx => ?_, tsum_fintype, Nat.cast_sum, ← Finset.sum_coe_sort S]
  · exact Finset.sum_congr rfl fun r _ =>
      (h.finrank_cornerSubspace_one_eq_walkCount h₀ k r.1 (hS _ r.2)).symm
  · obtain ⟨h1, h2⟩ := IsRowData.level_of_walkCount_ne_zero h₀ k x hx
    obtain ⟨q, hq, rfl⟩ := h.exists_foldVertex k x h1 h2
    obtain ⟨r, ⟨hr, hv⟩, -⟩ := hS' q hq
    exact ⟨⟨r, hr⟩, ((h.foldVertex_eq_iff k q r hq (hS r hr)).2 hv).symm⟩

end Canon.Subfactor

end
