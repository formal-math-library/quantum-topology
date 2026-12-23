import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.NormalDeformation

/-!
# Inverses of the changes of time which normalise a grid

A change of each time with positive rate which is onto the line has an inverse, again smooth
along the fibres.  The changes of time which normalise a grid at a marked interval are of this
kind, as they grow linearly far from the grid.

## Main definitions

* `TangleGeneral.Free.inverseTime F`: the inverse change of the times.

## Main results

* `TangleGeneral.Free.isSmoothAlongFibres_inverseTime`: it is smooth along the fibres.
* `TangleGeneral.Free.surjective_time_normalize`: normalising changes are onto.
-/

open Set Filter Canon.Bordism
open scoped Topology

noncomputable section

namespace TangleGeneral.Free

variable {d l : ℕ} (F : AmbientMove d l)

/-- The times which a change of times takes to given ones, at a parameter. -/
def inverseTime (q : (Fin d → ℝ) × Canon.TopologicalSimplex l) : Fin d → ℝ :=
  fun i ↦ Function.invFun (fun r ↦ F.time i (r, q.2)) (q.1 i)

variable {F} (hF : ∀ i s, Function.Surjective fun r ↦ F.time i (r, s))

include hF in
/-- Changing the times after going back gives the times. -/
theorem time_inverseTime (q : (Fin d → ℝ) × Canon.TopologicalSimplex l) (i : Fin d) :
    F.time i (inverseTime F q i, q.2) = q.1 i :=
  Function.rightInverse_invFun (hF i q.2) (q.1 i)

include hF in
/-- Changes of times which agree at two parameters have inverses which agree there. -/
theorem inverseTime_eq_of_time_eq {l' : ℕ} {F' : AmbientMove d l'}
    (hF' : ∀ i s, Function.Surjective fun r ↦ F'.time i (r, s))
    {s : Canon.TopologicalSimplex l} {s' : Canon.TopologicalSimplex l'}
    (h : ∀ i x, F'.time i (x, s') = F.time i (x, s)) (x : Fin d → ℝ) :
    inverseTime F' (x, s') = inverseTime F (x, s) :=
  funext fun i ↦ (F.strictMono_time i s).injective (((h i _).symm.trans
    (time_inverseTime hF' (x, s') i)).trans (time_inverseTime hF (x, s) i).symm)

/-- The derivative of a change of times is diagonal. -/
theorem fibreDeriv_timeMap (q : (Fin d → ℝ) × Canon.TopologicalSimplex l) (v : Fin d → ℝ) :
    fibreDeriv (fun q ↦ (F.timeMap q).1) q v =
      fun i ↦ deriv (fun r ↦ F.time i (r, q.2)) (q.1 i) * v i := by
  have h : HasFDerivAt (fun x : Fin d → ℝ ↦ (F.timeMap (x, q.2)).1)
      (ContinuousLinearMap.pi fun i ↦ deriv (fun r ↦ F.time i (r, q.2)) (q.1 i) •
        (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)) q.1 :=
    hasFDerivAt_pi.2 fun i ↦ by
      have hd : HasDerivAt (fun r ↦ F.time i (r, q.2)) (deriv (fun r ↦ F.time i (r, q.2)) (q.1 i))
          (q.1 i) :=
        (((F.smooth_time i).1 (q.1 i, q.2) trivial).differentiableAt (by simp)).hasDerivAt
      exact hd.comp_hasFDerivAt q.1 (hasFDerivAt_apply (𝕜 := ℝ) i q.1)
  rw [show fibreDeriv (fun q ↦ (F.timeMap q).1) q = _ from h.fderiv]
  rfl

/-- A change of times is smooth along the fibres. -/
theorem isSmoothAlongFibres_timeMap :
    IsSmoothAlongFibres (fun q ↦ (F.timeMap q).1) univ :=
  IsSmoothAlongFibres.pi fun i ↦
    ((F.smooth_time i).comp_right isOpen_univ
      (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)).mono fun _ _ ↦ trivial

include hF in
/-- **The inverse change of times is smooth along the fibres.** -/
theorem isSmoothAlongFibres_inverseTime : IsSmoothAlongFibres (inverseTime F) univ := by
  have : Nonempty ((Fin d → ℝ) × Canon.TopologicalSimplex l) := ⟨0, stdSimplex.vertex 0⟩
  obtain ⟨G, hGs, hG, hG'⟩ :=
    (isSmoothAlongFibres_timeMap (F := F)).exists_openPartialHomeomorph_of_injOn isOpen_univ
      (fun q _ ↦ ⟨(LinearEquiv.ofInjectiveEndo (fibreDeriv _ q).toLinearMap fun v w h ↦
          funext fun i ↦ mul_left_cancel₀ (F.deriv_time_pos i (q.1 i) q.2).ne'
            (congrFun ((fibreDeriv_timeMap q v).symm.trans (h.trans (fibreDeriv_timeMap q w))) i)
          ).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ ↦ rfl⟩)
      fun q _ q' _ h ↦ by
        obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
        obtain ⟨x, s⟩ := q
        obtain ⟨x', s'⟩ := q'
        obtain rfl : s = s' := h₂
        exact Prod.ext (funext fun i ↦ (F.strictMono_time i s).injective (congrFun h₁ i)) rfl
  have key : ∀ q, q ∈ G.target ∧ (G.symm q).1 = inverseTime F q := fun q ↦ by
    have hmem : (inverseTime F q, q.2) ∈ G.source := hGs ▸ mem_univ _
    have e : G (inverseTime F q, q.2) = q :=
      (hG _).trans (Prod.ext (funext fun i ↦ time_inverseTime hF q i) rfl)
    refine ⟨e ▸ G.map_source hmem, ?_⟩
    conv_lhs => rw [← e, G.left_inv hmem]
  exact (hG'.mono fun q _ ↦ (key q).1).congr isOpen_univ fun q _ ↦ (key q).2.symm

/-- A continuous map of the line within a bound of an increasing affine one is onto. -/
theorem surjective_of_abs_sub_le {f : ℝ → ℝ} (hf : Continuous f) {a C : ℝ} (ha : 0 < a)
    (h : ∀ x, |f x - a * x| ≤ C) : Function.Surjective f := by
  refine hf.surjective ?_ ?_
  · exact tendsto_atTop_mono (fun x ↦ by linarith [(abs_le.1 (h x)).1] : ∀ x, a * x + -C ≤ f x)
      (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop ha))
  · exact tendsto_atBot_mono (fun x ↦ by linarith [(abs_le.1 (h x)).2] : ∀ x, f x ≤ a * x + C)
      (tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atBot ha))

/-- The standardising change of the line is onto. -/
theorem surjective_timeMap {m : ℕ} (I : IntervalFamily m l)
    (u : C(Canon.TopologicalSimplex l, unitInterval)) (s : Canon.TopologicalSimplex l) :
    Function.Surjective fun r ↦ I.timeMap u (r, s) := by
  set c := I.node s
  set w : Fin (2 * m + 1) → ℝ :=
    fun j ↦ 1 / ((2 * m : ℕ) + 1 : ℝ) - knotSlope c * (c j.succ - c j.castSucc)
  have ha : 0 < 1 - (u s : ℝ) + (u s : ℝ) * knotSlope c := by
    have hs := knotSlope_pos (I.strictMono_node s)
    rcases (u s).2.2.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 h) (mul_nonneg (u s).2.1 hs.le)
    · simp [h, c, hs]
  refine surjective_of_abs_sub_le (C := |knotSlope c * c 0| + ∑ j, |w j|)
    ((continuousOn_univ.1 (I.isSmoothAlongFibres_timeMap u).continuousOn).comp
      (continuous_id.prodMk continuous_const)) ha fun x ↦ ?_
  have e : I.timeMap u (x, s) - (1 - (u s : ℝ) + (u s : ℝ) * knotSlope c) * x =
      (u s : ℝ) * (-(knotSlope c * c 0) +
        ∑ j, w j * Real.smoothTransition ((x - c j.castSucc) / (c j.succ - c j.castSucc))) := by
    simp only [IntervalFamily.timeMap, knotMap, w, c]
    ring
  rw [e, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) ((abs_of_nonneg (u s).2.1).trans_le (u s).2.2)).trans
    ((abs_add_le _ _).trans (add_le_add (abs_neg _).le ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ ?_))))
  rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)

/-- **The changes of time which normalise a grid are onto.** -/
theorem surjective_time_normalize {k : Fin d → ℕ} (I : IntervalGrid k l) (i : Fin d)
    (t : Fin (k i + 1)) (u : C(Canon.TopologicalSimplex l, unitInterval)) (j : Fin d)
    (s : Canon.TopologicalSimplex l) :
    Function.Surjective fun r ↦ (AmbientMove.normalize I i t u).time j (r, s) := by
  simp only [AmbientMove.normalize]
  rcases eq_or_ne j i with rfl | hj
  · rw [Function.update_self]
    intro y
    refine ⟨(y + (u s : ℝ) * (I j).lo t s / ((I j).hi t s - (I j).lo t s)) /
      (I j).normalSlope t u s, ?_⟩
    show (I j).normalSlope t u s * _ - _ = y
    rw [mul_div_cancel₀ _ ((I j).normalSlope_pos t u s).ne']
    ring
  · rw [Function.update_of_ne hj]
    exact surjective_timeMap (I j) u s

end TangleGeneral.Free
