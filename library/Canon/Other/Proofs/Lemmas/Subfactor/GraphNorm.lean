import Canon.Other.Proofs.Subfactor.PointedGraph
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Bounds for the graph norm

Positive super-eigenvectors bound the norm of a graph from above (Schur test), and vectors in
the domain of the adjacency matrix bound it from below.
-/

noncomputable section

open scoped ENNReal

namespace Canon.Subfactor.PointedGraph

universe u v

variable {G : PointedGraph.{u}}

theorem adjApply_eq_sum_univ [Fintype G.V] (f : G.V →₀ ℝ) (x : G.V) :
    G.adjApply f x = ∑ y, (G.mult x y : ℝ) * f y :=
  f.sum_fintype _ (fun y => by simp)

/-- The adjacency matrix of a graph given by a list of edges, computed edge by edge. -/
theorem sum_ofEdges_mult_mul {n : ℕ} (edges : List (Fin n × Fin n)) (b x : Fin n)
    (w : Fin n → ℝ) :
    ∑ y : Fin n, ((ofEdges edges b).mult x y : ℝ) * w y =
      (edges.map fun e => (if e.1 = x then w e.2 else 0) + (if e.2 = x then w e.1 else 0)).sum := by
  induction edges with
  | nil => simp
  | cons e l ih =>
    have hcount (u v : Fin n) :
        ((e :: l).count (u, v) : ℝ) = l.count (u, v) + if e.1 = u ∧ e.2 = v then 1 else 0 := by
      obtain ⟨c, d⟩ := e
      by_cases h : c = u ∧ d = v
      · simp [h.1, h.2]
      · simp [h]
    simp only [List.map_cons, List.sum_cons, ← ih, Nat.cast_add, hcount, add_mul, ite_mul,
      one_mul, zero_mul, Finset.sum_add_distrib, ite_and, Finset.sum_ite_irrel,
      Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases h : e.2 = x <;> simp [h] <;> ring

/-- Schur test: a positive vector `w` with `A w ≤ β w` bounds the adjacency matrix by `β`. -/
theorem graphNorm_le_of_superEigen (w : G.V → ℝ) (hw : ∀ x, 0 < w x) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ (x : G.V) (s : Finset G.V), ∑ y ∈ s, (G.mult x y : ℝ) * w y ≤ β * w x) :
    G.graphNorm ≤ ENNReal.ofReal β := by
  refine iSup₂_le fun f hf => ?_
  have key : ∑' x, ENNReal.ofReal (G.adjApply f x ^ 2) ≤ ENNReal.ofReal (β ^ 2) := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun t => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => sq_nonneg _]
    refine ENNReal.ofReal_le_ofReal ?_
    have hx : ∀ x, G.adjApply f x ^ 2 ≤
        β * w x * ∑ y ∈ f.support, (G.mult x y : ℝ) * (f y ^ 2 / w y) := by
      intro x
      refine le_trans (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul f.support
        (f := fun y => (G.mult x y : ℝ) * w y) (g := fun y => (G.mult x y : ℝ) * (f y ^ 2 / w y))
        (r := fun y => (G.mult x y : ℝ) * f y) (fun y _ => by have := hw y; positivity)
        (fun y _ => by have := hw y; positivity) fun y _ => ?_) ?_
      · have := (hw y).ne'
        exact le_of_eq (by field_simp)
      · exact mul_le_mul_of_nonneg_right (h x f.support)
          (Finset.sum_nonneg fun y _ => by have := hw y; positivity)
    refine le_trans (Finset.sum_le_sum fun x _ => hx x) ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun y (_ : y ∈ f.support) => ?_)
      (show ∑ y ∈ f.support, β ^ 2 * f y ^ 2 ≤ β ^ 2 from ?_)
    · calc ∑ x ∈ t, β * w x * ((G.mult x y : ℝ) * (f y ^ 2 / w y))
          = β * (f y ^ 2 / w y) * ∑ x ∈ t, (G.mult y x : ℝ) * w x := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by rw [G.mult_comm y x]; ring
        _ ≤ β * (f y ^ 2 / w y) * (β * w y) :=
            mul_le_mul_of_nonneg_left (h y t) (by have := hw y; positivity)
        _ = β ^ 2 * f y ^ 2 := by have := (hw y).ne'; field_simp
    · rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (sq_nonneg _) hf
  refine le_trans (ENNReal.rpow_le_rpow key (by norm_num)) ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq hβ]

/-- Every admissible vector gives a lower bound. -/
theorem le_graphNorm (f : G.V →₀ ℝ) (hf : f.sum (fun _ c => c ^ 2) ≤ 1) :
    (∑' x, ENNReal.ofReal (G.adjApply f x ^ 2)) ^ (1 / 2 : ℝ) ≤ G.graphNorm :=
  le_iSup₂_of_le f hf le_rfl

/-- An eigenvector of a finite graph gives a lower bound by the modulus of its eigenvalue. -/
theorem ofReal_abs_le_graphNorm [Fintype G.V] (w : G.V → ℝ) (hw : w ≠ 0) {β : ℝ}
    (h : ∀ x, ∑ y, (G.mult x y : ℝ) * w y = β * w x) :
    ENNReal.ofReal |β| ≤ G.graphNorm := by
  classical
  set N := ∑ y, w y ^ 2 with hN
  have hN0 : 0 < N := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
    exact Finset.sum_pos' (fun y _ => sq_nonneg _) ⟨x, Finset.mem_univ x, sq_pos_of_ne_zero hx⟩
  let f : G.V →₀ ℝ := Finsupp.equivFunOnFinite.symm fun y => w y / √N
  have hfy : ∀ y, f y = w y / √N := fun y => rfl
  have hf : f.sum (fun _ c => c ^ 2) ≤ 1 := by
    rw [f.sum_fintype _ (fun y => by simp)]
    simp only [hfy, div_pow, Real.sq_sqrt hN0.le, ← Finset.sum_div]
    rw [← hN, div_self hN0.ne']
  refine le_trans (le_of_eq ?_) (G.le_graphNorm f hf)
  have hx : ∀ x, G.adjApply f x = β * (w x / √N) := by
    intro x
    simp only [adjApply_eq_sum_univ, hfy, ← mul_div_assoc, ← Finset.sum_div, h]
  simp only [tsum_fintype, hx]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => sq_nonneg _,
    ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun x _ => sq_nonneg _) (by norm_num),
    ← Real.sqrt_eq_rpow]
  simp only [mul_pow, div_pow, Real.sq_sqrt hN0.le, ← Finset.mul_sum, ← Finset.sum_div]
  rw [← hN, div_self hN0.ne', mul_one, Real.sqrt_sq_eq_abs]

/-- A positive eigenvector of a finite graph computes the norm. -/
theorem graphNorm_eq_of_pos_eigen [Fintype G.V] (w : G.V → ℝ) (hw : ∀ x, 0 < w x) {β : ℝ}
    (hβ : 0 ≤ β) (h : ∀ x, ∑ y, (G.mult x y : ℝ) * w y = β * w x) :
    G.graphNorm = ENNReal.ofReal β := by
  refine le_antisymm (G.graphNorm_le_of_superEigen w hw hβ fun x s => ?_) ?_
  · rw [← h x]
    exact Finset.sum_le_univ_sum_of_nonneg fun y => by have := hw y; positivity
  · have hne : w ≠ 0 := fun hc => (hw G.base).ne' (congrFun hc G.base)
    simpa [abs_of_nonneg hβ] using G.ofReal_abs_le_graphNorm w hne h

/-- Isomorphic graphs have the same norm. -/
theorem IsIsomorphic.graphNorm_eq {H : PointedGraph.{v}} (h : G.IsIsomorphic H) :
    G.graphNorm = H.graphNorm := by
  obtain ⟨e, hmult, -⟩ := h
  have hsum (f : G.V →₀ ℝ) :
      (f.equivMapDomain e).sum (fun _ c => c ^ 2) = f.sum fun _ c => c ^ 2 :=
    Finsupp.sum_equivMapDomain _ _ _
  have hadj (f : G.V →₀ ℝ) (x : G.V) :
      H.adjApply (f.equivMapDomain e) (e x) = G.adjApply f x := by
    simp only [adjApply, Finsupp.sum_equivMapDomain, hmult]
  have hval (f : G.V →₀ ℝ) :
      ∑' y, ENNReal.ofReal (H.adjApply (f.equivMapDomain e) y ^ 2)
        = ∑' x, ENNReal.ofReal (G.adjApply f x ^ 2) := by
    rw [← e.tsum_eq]
    simp only [hadj]
  refine le_antisymm (iSup₂_le fun f hf => ?_) (iSup₂_le fun f hf => ?_)
  · rw [← hval]
    exact H.le_graphNorm _ ((hsum f).trans_le hf)
  · have hback : (f.equivMapDomain e.symm).equivMapDomain e = f := by
      ext y
      simp
    rw [← hback, hval]
    exact G.le_graphNorm _ (by rw [← hsum, hback]; exact hf)

end Canon.Subfactor.PointedGraph

end
