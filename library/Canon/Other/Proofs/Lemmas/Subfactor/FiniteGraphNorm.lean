import Canon.Other.Proofs.Lemmas.Subfactor.GraphNorm
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Hermitian

/-!
# The norm of a finite graph is its largest eigenvalue

The adjacency matrix is symmetric with non-negative entries, so the modulus of every eigenvalue is
at most the largest one.

## Main results

* `Canon.Subfactor.PointedGraph.exists_graphNorm_eq_isGreatest`
-/

noncomputable section

open scoped InnerProductSpace ENNReal

namespace Canon.Subfactor.PointedGraph

universe u

/-- The norm of a finite graph is the largest eigenvalue of its adjacency matrix. -/
theorem exists_graphNorm_eq_isGreatest (G : PointedGraph.{u}) [Fintype G.V] :
    ∃ r : ℝ, G.graphNorm = ENNReal.ofReal r ∧
      IsGreatest {μ : ℝ | ∃ f : G.V → ℝ, f ≠ 0 ∧
        ∀ x, ∑ y, (G.mult x y : ℝ) * f y = μ * f x} r := by
  classical
  set T := Matrix.toEuclideanLin (Matrix.of fun x y => (G.mult x y : ℝ))
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.2
    (Matrix.IsHermitian.ext fun x y => by simp [G.mult_comm x y])
  have happly : ∀ (f : EuclideanSpace ℝ G.V) x, T f x = ∑ y, (G.mult x y : ℝ) * f y :=
    fun f x => by simp [T, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  set b := hT.eigenvectorBasis rfl
  set ev := hT.eigenvalues (n := Module.finrank ℝ (EuclideanSpace ℝ G.V)) rfl
  have hev : ∀ i, T (b i) = ev i • b i := hT.apply_eigenvectorBasis rfl
  have hrepr : ∀ f i, ⟪b i, T f⟫_ℝ = ev i * ⟪b i, f⟫_ℝ := fun f i => by
    rw [← hT, hev, inner_smul_left]; rfl
  have : Nonempty (Fin (Module.finrank ℝ (EuclideanSpace ℝ G.V))) :=
    ⟨⟨0, by rw [finrank_euclideanSpace]; exact Fintype.card_pos_iff.2 ⟨G.base⟩⟩⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.univ.exists_max_image ev Finset.univ_nonempty
  have hquad : ∀ f, ⟪f, T f⟫_ℝ ≤ ev i₀ * ‖f‖ ^ 2 := fun f => by
    rw [← b.sum_inner_mul_inner f (T f), ← b.sum_sq_norm_inner_right f, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [hrepr, real_inner_comm f, Real.norm_eq_abs, sq_abs]
    nlinarith [hi₀ i hi, sq_nonneg ⟪b i, f⟫_ℝ]
  have habs : ∀ i, |ev i| ≤ ev i₀ := fun i => by
    set w : EuclideanSpace ℝ G.V := WithLp.toLp 2 fun x => |b i x|
    have hw : ‖w‖ = 1 := by
      rw [← b.norm_eq_one i, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      simp [w]
    have h1 : ev i = ⟪b i, T (b i)⟫_ℝ := by
      rw [hev, inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, mul_one]
    have h2 : |ev i| ≤ ⟪w, T w⟫_ℝ := by
      rw [h1, PiLp.inner_apply, PiLp.inner_apply]
      simp only [happly, RCLike.inner_apply, conj_trivial]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
      exact le_of_eq (Finset.sum_congr rfl fun y _ => by simp [w])
    simpa [hw] using h2.trans (hquad w)
  have hr : 0 ≤ ev i₀ := (abs_nonneg _).trans (habs i₀)
  have hbound : G.graphNorm ≤ ENNReal.ofReal (ev i₀) := by
    refine iSup₂_le fun f hf => ?_
    set f' : EuclideanSpace ℝ G.V := WithLp.toLp 2 fun x => f x
    have hf' : ‖f'‖ ^ 2 ≤ 1 := by
      rw [f.sum_fintype _ fun _ => by simp] at hf
      simpa [EuclideanSpace.norm_sq_eq, f'] using hf
    have hsum : ∑ x, G.adjApply f x ^ 2 ≤ ev i₀ ^ 2 := by
      calc ∑ x, G.adjApply f x ^ 2 = ‖T f'‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            exact Finset.sum_congr rfl fun x _ => by
              rw [adjApply_eq_sum_univ, happly, Real.norm_eq_abs, sq_abs]
        _ = ∑ i, ev i ^ 2 * ‖⟪b i, f'⟫_ℝ‖ ^ 2 := by
            rw [← b.sum_sq_norm_inner_right (T f')]
            exact Finset.sum_congr rfl fun i _ => by
              rw [hrepr, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
        _ ≤ ev i₀ ^ 2 * ‖f'‖ ^ 2 := by
            rw [← b.sum_sq_norm_inner_right f', Finset.mul_sum]
            exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
              (sq_le_sq.2 ((habs i).trans (le_abs_self _))) (sq_nonneg _)
        _ ≤ ev i₀ ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hf'
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun x _ => sq_nonneg _]
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hsum) (by norm_num)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hr]
  have hlow : ∀ (μ : ℝ) (f : G.V → ℝ), f ≠ 0 →
      (∀ x, ∑ y, (G.mult x y : ℝ) * f y = μ * f x) → |μ| ≤ ev i₀ := fun μ f hf h =>
    (ENNReal.ofReal_le_ofReal_iff hr).1 ((G.ofReal_abs_le_graphNorm f hf h).trans hbound)
  have hne : (fun x => b i₀ x) ≠ 0 := fun h => by
    have := b.norm_eq_one i₀
    rw [show b i₀ = 0 from PiLp.ext (congrFun h), norm_zero] at this
    exact zero_ne_one this
  have heig : ∀ x, ∑ y, (G.mult x y : ℝ) * b i₀ y = ev i₀ * b i₀ x := fun x => by
    rw [← happly, hev]; rfl
  refine ⟨ev i₀, le_antisymm hbound ?_, ⟨_, hne, heig⟩, fun μ ⟨f, hf, h⟩ =>
    (le_abs_self μ).trans (hlow μ f hf h)⟩
  rw [← abs_of_nonneg hr]
  exact G.ofReal_abs_le_graphNorm _ hne heig

end Canon.Subfactor.PointedGraph
