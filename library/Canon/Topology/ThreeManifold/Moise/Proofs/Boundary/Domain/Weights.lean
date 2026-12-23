import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Secant
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A piecewise affine partition of unity through given functions

Countably many functions with values in the unit interval and locally finite supports are scaled
to a sum at most one half. What is left to one is dealt out greedily among functions of sum at
least one by their partial sums, which takes only minima and differences. So the resulting
partition of unity is piecewise affine wherever the given functions are, and separates the points
that they separate.

## Main results

* `Canon.exists_piecewiseAffine_weights`
-/

open Set Filter Function
open scoped Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] {D : Set X} {f χ : ℕ → X → ℝ}

/-- Functions with values in the unit interval, scaled by the powers of one half from the second
on, have sum at most one half. -/
theorem finsum_scaled_le (hf : LocallyFinite fun k => support (f k))
    (hfI : ∀ k x, f k x ∈ Icc (0 : ℝ) 1) (x : X) :
    ∑ᶠ k, (1 / 2 : ℝ) ^ (k + 2) * f k x ≤ 1 / 2 := by
  rw [finsum_eq_sum_of_support_subset _ (s := (hf.point_finite x).toFinset) fun k hk => by
    simp only [mem_support] at hk
    simpa using right_ne_zero_of_mul hk]
  calc ∑ k ∈ (hf.point_finite x).toFinset, (1 / 2 : ℝ) ^ (k + 2) * f k x
      ≤ ∑ k ∈ (hf.point_finite x).toFinset, (1 / 2 : ℝ) ^ k / 4 := Finset.sum_le_sum fun k _ => by
        rw [pow_add]
        nlinarith [(hfI k x).1, (hfI k x).2, pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) k]
    _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k / 4 :=
        (summable_geometric_two.div_const 4).sum_le_tsum _ fun k _ => by positivity
    _ = 1 / 2 := by rw [tsum_div_const, tsum_geometric_two]; norm_num

/-- Functions separating the points of a set and functions of sum at least one on it, both with
values in the unit interval and locally finite supports, give a partition of unity on the set
which separates its points, has supports in theirs and is piecewise affine with them on each
piece with compact image. -/
theorem exists_piecewiseAffine_weights (hf : ∀ k, Continuous (f k)) (hχ : ∀ k, Continuous (χ k))
    (hfI : ∀ k x, f k x ∈ Icc (0 : ℝ) 1) (hχI : ∀ k x, χ k x ∈ Icc (0 : ℝ) 1)
    (hffin : LocallyFinite fun k => support (f k)) (hχfin : LocallyFinite fun k => support (χ k))
    (hfsupp : ∀ k, IsCompact (closure (support (f k))))
    (hχsupp : ∀ k, IsCompact (closure (support (χ k))))
    (hsep : InjOn (fun x k => f k x) D) (hone : ∀ x ∈ D, 1 ≤ ∑ᶠ k, χ k x) :
    ∃ w : ℕ ⊕ ℕ → X → ℝ, (∀ i, Continuous (w i)) ∧
      (LocallyFinite fun i => support (w i)) ∧ (∀ i, IsCompact (closure (support (w i)))) ∧
      (∀ i, ∀ x ∈ D, 0 ≤ w i x) ∧ (∀ x ∈ D, ∑ᶠ i, w i x = 1) ∧
      InjOn (fun x i => w i x) D ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : E → X) (S : Set E),
        IsCompact (h '' S) → (∀ k, IsPiecewiseAffineOn (f k ∘ h) S) →
          (∀ k, IsPiecewiseAffineOn (χ k ∘ h) S) → ∀ i, IsPiecewiseAffineOn (w i ∘ h) S := by
  classical
  let c : ℕ → ℝ := fun k => (1 / 2) ^ (k + 2)
  have hc : ∀ k, 0 < c k := fun k => pow_pos (by norm_num) _
  let s : X → ℝ := fun x => 1 - ∑ᶠ k, c k * f k x
  let A : ℕ → X → ℝ := fun n x => ∑ k ∈ Finset.range n, χ k x
  let w : ℕ ⊕ ℕ → X → ℝ :=
    Sum.elim (fun k x => c k * f k x) fun k x => min (A (k + 1) x) (s x) - min (A k x) (s x)
  have hscaled : LocallyFinite fun k => support fun x => c k * f k x :=
    hffin.subset fun k x hx => right_ne_zero_of_mul hx
  have hsc : Continuous s :=
    continuous_const.sub (continuous_finsum (fun k => continuous_const.mul (hf k)) hscaled)
  have hAc : ∀ n, Continuous (A n) := fun n => continuous_finsetSum _ fun k _ => hχ k
  have hs : ∀ x, 0 ≤ s x ∧ s x ≤ 1 := fun x => by
    have h₁ : ∑ᶠ k, c k * f k x ≤ 1 / 2 := finsum_scaled_le hffin hfI x
    have h₂ : 0 ≤ ∑ᶠ k, c k * f k x := finsum_nonneg fun k => mul_nonneg (hc k).le (hfI k x).1
    constructor <;> simp only [s] <;> linarith
  have hAsucc : ∀ n x, A (n + 1) x = A n x + χ n x := fun n x => Finset.sum_range_succ _ _
  have hsuppr : ∀ k, support (w (.inr k)) ⊆ support (χ k) := fun k x hx h0 =>
    hx (by simp [w, hAsucc, h0])
  have hsupp : ∀ i, support (w i) ⊆ Sum.elim (fun k => support (f k)) (fun k => support (χ k)) i
    | .inl k => fun x hx => right_ne_zero_of_mul hx
    | .inr k => hsuppr k
  have hfin : LocallyFinite fun i => support (w i) := (hffin.sumElim hχfin).subset hsupp
  refine ⟨w, ?_, hfin, ?_, ?_, fun x hx => ?_, fun x hx y hy hxy => hsep hx hy ?_, ?_⟩
  · rintro (k | k)
    · exact continuous_const.mul (hf k)
    · exact ((hAc (k + 1)).min hsc).sub ((hAc k).min hsc)
  · rintro (k | k)
    · exact (hfsupp k).of_isClosed_subset isClosed_closure (closure_mono (hsupp (.inl k)))
    · exact (hχsupp k).of_isClosed_subset isClosed_closure (closure_mono (hsupp (.inr k)))
  · rintro (k | k) x -
    · exact mul_nonneg (hc k).le (hfI k x).1
    · exact sub_nonneg.2 (min_le_min_right _ (by linarith [hAsucc k x, (hχI k x).1]))
  · obtain ⟨N, hN⟩ := ((hffin.point_finite x).union (hχfin.point_finite x)).bddAbove
    have hNf : ∀ k, f k x ≠ 0 → k < N + 1 := fun k hk => Nat.lt_succ_of_le (hN (.inl hk))
    have hNχ : ∀ k, χ k x ≠ 0 → k < N + 1 := fun k hk => Nat.lt_succ_of_le (hN (.inr hk))
    rw [finsum_eq_sum_of_support_subset _ (s := (Finset.range (N + 1)).disjSum
      (Finset.range (N + 1))) ?_, Finset.sum_disjSum]
    · have hA : 1 ≤ A (N + 1) x := by
        have heq : ∑ᶠ k, χ k x = A (N + 1) x := finsum_eq_sum_of_support_subset _ fun k hk => by
          simpa using Nat.lt_succ_iff.1 (hNχ k hk)
        exact heq ▸ hone x hx
      have hsum : ∑ᶠ k, c k * f k x = ∑ k ∈ Finset.range (N + 1), c k * f k x :=
        finsum_eq_sum_of_support_subset _ fun k hk => by
          simpa using Nat.lt_succ_iff.1 (hNf k (right_ne_zero_of_mul hk))
      simp only [w, Sum.elim_inl, Sum.elim_inr]
      rw [Finset.sum_range_sub (fun k => min (A k x) (s x)), min_eq_right ((hs x).2.trans hA),
        show A 0 x = 0 by simp [A], min_eq_left (hs x).1, sub_zero]
      simp only [s, hsum]
      ring
    · rintro (k | k) hk
      · simpa using Nat.lt_succ_iff.1 (hNf k (hsupp (.inl k) hk))
      · simpa using Nat.lt_succ_iff.1 (hNχ k (hsuppr k hk))
  · funext k
    exact mul_left_cancel₀ (hc k).ne' (congrFun hxy (.inl k))
  · intro E _ _ h S hhS hPf hPχ
    have hfk : ∀ k, IsPiecewiseAffineOn (fun z => c k * f k (h z)) S := fun k =>
      ((isPiecewiseAffineOn_continuousAffineMap
        (c k • (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap) univ).comp (hPf k)
          (mapsTo_univ _ _)).congr fun z _ => by simp
    have hs' : IsPiecewiseAffineOn (s ∘ h) S := by
      have hJ := hscaled.finite_nonempty_inter_compact hhS
      refine ((isPiecewiseAffineOn_continuousAffineMap
        (ContinuousAffineMap.const ℝ ℝ 1 - (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap)
          univ).comp (isPiecewiseAffineOn_sum hJ.toFinset fun k _ => hfk k)
            (mapsTo_univ _ _)).congr fun z hz => ?_
      simp [s, finsum_eq_sum_of_support_subset (fun k => c k * f k (h z))
        (s := hJ.toFinset) fun k hk => by
          simpa using (show (support (fun x => c k * f k x) ∩ h '' S).Nonempty from
            ⟨h z, hk, mem_image_of_mem h hz⟩)]
    have hA : ∀ n, IsPiecewiseAffineOn (fun z => min (A n (h z)) (s (h z))) S := fun n =>
      (isPiecewiseAffineOn_sum (Finset.range n) fun k _ => hPχ k).min hs'
    rintro (k | k)
    · exact hfk k
    · exact ((isPiecewiseAffineOn_continuousAffineMap (ContinuousLinearMap.fst ℝ ℝ ℝ -
        ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap univ).comp
          ((hA (k + 1)).prodMk (hA k)) (mapsTo_univ _ _)).congr fun z _ => by simp [w]

end Canon
