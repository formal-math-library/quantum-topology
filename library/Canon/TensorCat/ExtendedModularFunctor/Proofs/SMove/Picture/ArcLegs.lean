/-
The pieces of the cup and of the cap in the picture of the S-move.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.AxisArcs
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.HalfSquares

/-!
# The two arcs of the picture

The two colegs to the holes `1`, `2` reach the coupon of the second column from the cut at `1/4`,
one of them turning under it; the two legs to these holes reach that of the first column from the
cut at `1/2`.  All four run on the arcs of the axes, one in each direction of the depth, and the
squares meet these arcs in their middle columns alone, so the two pieces are arcs with a coupon
beside the turn.

## Main results

* `BordismPresentation.ModularFunctor.exists_arcPiece_cup`, `exists_arcPiece_cap`.
-/

open Set Filter RibbonGraphB
open scoped ContDiff Topology Real

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {top : Bool} {a b : Fin 2 → ℝ} {γ ν : Fin 2 → ℝ → ℝ × ℝ × ℝ}

/-- Two ribbons on an arc which leave its middle in both directions of the depth, from a coupon
off the extremum to the depths `±w`, make a piece with the coupon. -/
theorem isArcPiece_of_depth {Q : ℝ × ℝ → ℝ × ℝ × ℝ} {m w : ℝ} {z : Fin 2 → ℝ → ℝ}
    (hab : ∀ i, a i < b i)
    (hsm : ∀ i, ∃ U, IsOpen U ∧ Icc (a i) (b i) ⊆ U ∧
      ContDiffOn ℝ ∞ (γ i) U ∧ ContDiffOn ℝ ∞ (ν i) U)
    (hpl : ∀ i, ∀ t ∈ Icc (a i) (b i), ∀ᶠ s in 𝓝 t, γ i s = arcPoint top (z i s))
    (hz : ∀ i, ∀ t ∈ Icc (a i) (b i),
      ∃ d, 0 < outward top * (![-1, 1] i * d) ∧ HasDerivAt (z i) d t)
    (hfr : ∀ i, ∀ t ∈ Icc (a i) (b i), HasFrontFraming (γ i) (ν i) t)
    (hfree : ∀ i, ∀ᶠ t in 𝓝 (arcParam (a i) (b i) top), HasFrontFraming (γ i) (ν i) t)
    (hm : m ∈ Ioo (a 0) (b 0)) (hzm : z 0 m = 0) (hw : w ≤ 3 / 5)
    (hw₀ : z 0 (arcParam (a 0) (b 0) top) = -w) (hw₁ : z 1 (arcParam (a 1) (b 1) top) = w)
    (hcut : (arcPoint top w).2.2 = arcParam (lowCut top) (highCut top) top)
    (hzero : (arcPoint top 0).2.2 ∈ Ioo (lowCut top) (highCut top))
    (hend : z 0 (arcParam (a 0) (b 0) (!top)) < z 1 (arcParam (a 1) (b 1) (!top)))
    (hsq : (∀ q ∈ unitSquare, (Q q).1 = 1 / 2) ∧
      (∀ q ∈ unitSquare, 0 < (fderiv ℝ Q q (1, 0)).2.1 ∧
        0 ≤ outward top * (fderiv ℝ Q q (0, 1)).2.1 ∧
        outward top * (fderiv ℝ Q q (1, 0)).2.2 ≤ 0) ∧
      (∃ V, IsOpen V ∧ unitSquare ⊆ V ∧ ContDiffOn ℝ ∞ Q V) ∧ InjOn Q unitSquare ∧
      (∀ q ∈ unitSquare, Function.Injective (fderiv ℝ Q q)) ∧
      (∀ q ∈ unitSquare, 0 < (fderiv ℝ Q q (0, 1)).2.2) ∧
      ∀ q ∈ unitSquare, (Q q).2.1 ∈ Ioo (1 / 2 : ℝ) (3 / 4) ∧
        (Q q).2.2 ∈ Ioo (lowCut top) (highCut top))
    (hmid : ∀ s ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (z 0 (arcParam (a 0) (b 0) (!top)))
      (z 1 (arcParam (a 1) (b 1) (!top))), Q (1 / 2, s) = arcPoint top u)
    (hright : ∀ q ∈ unitSquare, (arcPoint top 0).2.1 < (Q q).2.1)
    (hat₀ : γ 0 (arcParam (a 0) (b 0) (!top)) = Q (1 / 2, level (!top)))
    (hat₁ : γ 1 (arcParam (a 1) (b 1) (!top)) = Q (1 / 2, level top))
    (hat : ∀ i, ∀ μ : ℝ × ℝ × ℝ, 0 < μ.1 → ∃ x ∈ Ioo (0 : ℝ) 1,
      Q (x, level (arcBase (if top then 0 else 1) i)) = γ i (arcParam (a i) (b i) (!top)) ∧
        (∃ α : ℝ, ∃ β > 0, -outward (!top) • deriv (γ i) (arcParam (a i) (b i) (!top)) =
          α • fderiv ℝ Q (x, level (arcBase (if top then 0 else 1) i)) (1, 0) +
            (β * outward (arcBase (if top then 0 else 1) i)) •
              fderiv ℝ Q (x, level (arcBase (if top then 0 else 1) i)) (0, 1)) ∧
        0 < det3 (fderiv ℝ Q (x, level (arcBase (if top then 0 else 1) i)) (1, 0))
          (fderiv ℝ Q (x, level (arcBase (if top then 0 else 1) i)) (0, 1)) μ) :
    IsArcPiece top a b γ ν Q m := by
  obtain ⟨hQ1, hQ2, hQ3, hQ4, hQ5, hQ6, hQ7⟩ := hsq
  have hfree_mem : ∀ i, arcParam (a i) (b i) top ∈ Icc (a i) (b i) := fun i => by
    cases top
    exacts [left_mem_Icc.2 (hab i).le, right_mem_Icc.2 (hab i).le]
  have hend_mem : ∀ i, arcParam (a i) (b i) (!top) ∈ Icc (a i) (b i) := fun i => by
    cases top
    exacts [right_mem_Icc.2 (hab i).le, left_mem_Icc.2 (hab i).le]
  have hmono : ∀ i,
      StrictMonoOn (fun t => outward top * (![-1, 1] i * z i t)) (Icc (a i) (b i)) := fun i => by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht => ?_) fun t ht => ?_
    · obtain ⟨d, -, h⟩ := hz i t ht
      exact ((h.const_mul _).const_mul _).continuousAt.continuousWithinAt
    · obtain ⟨d, hd, h⟩ := hz i t (interior_subset ht)
      rw [((h.const_mul _).const_mul _).deriv]
      exact hd
  have hrange : ∀ i, ∀ t ∈ Icc (a i) (b i),
      ![-1, 1] i * z i (arcParam (a i) (b i) (!top)) ≤ ![-1, 1] i * z i t ∧
      ![-1, 1] i * z i t ≤ w ∧
      (t ≠ arcParam (a i) (b i) top → ![-1, 1] i * z i t < w) := fun i t ht => by
    have hwi : ![-1, 1] i * z i (arcParam (a i) (b i) top) = w := by
      fin_cases i
      · simp [hw₀]
      · simp [hw₁]
    have h1 := (hmono i).monotoneOn
    refine ⟨?_, ?_, fun hne => ?_⟩
    · cases top
      · have := h1 ht (right_mem_Icc.2 (hab i).le) ht.2
        simp only [outward, Bool.false_eq_true, if_false] at this
        simp only [arcParam, Bool.not_false, if_true]
        linarith
      · have := h1 (left_mem_Icc.2 (hab i).le) ht ht.1
        simp only [outward, if_true] at this
        simp only [arcParam, Bool.not_true, Bool.false_eq_true, if_false]
        linarith
    · rw [← hwi]
      cases top
      · have := h1 (left_mem_Icc.2 (hab i).le) ht ht.1
        simp only [outward, Bool.false_eq_true, if_false] at this
        simp only [arcParam, Bool.false_eq_true, if_false]
        linarith
      · have := h1 ht (right_mem_Icc.2 (hab i).le) ht.2
        simp only [outward, if_true] at this
        simp only [arcParam, if_true]
        linarith
    · rw [← hwi]
      cases top
      · have := hmono i (left_mem_Icc.2 (hab i).le) ht (ht.1.lt_of_ne (Ne.symm hne))
        simp only [outward, Bool.false_eq_true, if_false] at this
        simp only [arcParam, Bool.false_eq_true, if_false]
        linarith
      · have := hmono i ht (right_mem_Icc.2 (hab i).le) (ht.2.lt_of_ne hne)
        simp only [outward, if_true] at this
        simp only [arcParam, if_true]
        linarith
  set z₀ := z 0 (arcParam (a 0) (b 0) (!top))
  set z₁ := z 1 (arcParam (a 1) (b 1) (!top))
  have hz₀ : 0 < z₀ := by
    cases top
    · have := hmono 0 (Ioo_subset_Icc_self hm) (right_mem_Icc.2 (hab 0).le) hm.2
      simpa [outward, hzm, z₀, arcParam] using this
    · have := hmono 0 (left_mem_Icc.2 (hab 0).le) (Ioo_subset_Icc_self hm) hm.1
      simpa [outward, hzm, z₀, arcParam] using this
  have hr0 : ∀ t ∈ Icc (a 0) (b 0), z 0 t ∈ Icc (-w) z₀ := fun t ht => by
    have h := hrange 0 t ht
    simp only [Matrix.cons_val_zero, neg_mul, one_mul] at h
    exact ⟨by linarith [h.2.1], by linarith [h.1]⟩
  have hr1 : ∀ t ∈ Icc (a 1) (b 1), z 1 t ∈ Icc z₁ w := fun t ht => by
    have h := hrange 1 t ht
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at h
    exact ⟨h.1, h.2.1⟩
  have hwpos : 0 < w := by linarith [(hr1 _ (hend_mem 1)).2]
  have habs : ∀ i, ∀ t ∈ Icc (a i) (b i), |z i t| ≤ w := by
    refine Fin.forall_fin_two.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
    · exact abs_le.2 ⟨(hr0 t ht).1, by linarith [(hr0 t ht).2, (hr1 _ (hend_mem 1)).2]⟩
    · exact abs_le.2 ⟨by linarith [(hr1 t ht).1], (hr1 t ht).2⟩
  have hval : ∀ i, ∀ t ∈ Icc (a i) (b i), γ i t = arcPoint top (z i t) :=
    fun i t ht => (hpl i t ht).self_of_nhds
  have hvel : ∀ i, ∀ t ∈ Icc (a i) (b i), ∃ c, 0 < outward top * (![-1, 1] i * c) ∧
      deriv (γ i) t = (0, c, 5 / 8 * (outward top * (z i t / (1 - z i t ^ 2))) *
        (deriv (z i) t)) ∧ 0 < outward top * (![-1, 1] i * deriv (z i) t) := fun i t ht => by
    obtain ⟨d, hd, h⟩ := hz i t ht
    obtain ⟨c, hc, hP⟩ := hasDerivAt_arcPoint top ((habs i t ht).trans hw)
    refine ⟨d * c, ?_, ?_, by rwa [h.deriv]⟩
    · have := mul_pos hd hc
      linarith [show outward top * (![-1, 1] i * d) * c = outward top * (![-1, 1] i * (d * c)) by
        ring]
    · rw [((hP.scomp t h).congr_of_eventuallyEq (hpl i t ht)).deriv, h.deriv]
      simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq, true_and]
      ring
  have hy : ∀ {u v : ℝ}, |u| ≤ 3 / 5 → |v| ≤ 3 / 5 →
      ((arcPoint top u).2.1 < (arcPoint top v).2.1 ↔ u < v) := fun hu hv =>
    (strictMonoOn_arcPoint top).lt_iff_lt (abs_le.1 hu) (abs_le.1 hv)
  have hyinj : ∀ {u v : ℝ}, |u| ≤ 3 / 5 → |v| ≤ 3 / 5 → arcPoint top u = arcPoint top v → u = v :=
    fun hu hv h => (strictMonoOn_arcPoint top).injOn (abs_le.1 hu) (abs_le.1 hv)
      (congrArg (fun p => p.2.1) h)
  have hzinj : ∀ i, InjOn (z i) (Icc (a i) (b i)) := fun i t ht t' ht' h =>
    (hmono i).injOn ht ht' (by simp only [h])
  have hmid' : ∀ q ∈ unitSquare, ∀ u, |u| ≤ 3 / 5 → arcPoint top u = Q q →
      q.1 = 1 / 2 ∧ u ∈ Icc z₀ z₁ := by
    rintro ⟨x, s⟩ hq u hu h
    obtain ⟨v, ⟨hv0, hv1⟩, hv⟩ := hmid s hq.2
    have hvw : |v| ≤ 3 / 5 := abs_le.2 ⟨by linarith, by linarith [(hr1 _ (hend_mem 1)).2]⟩
    have hu0 : 0 < u :=
      (hy (by norm_num) hu).1 (by rw [h]; exact hright _ hq)
    obtain ⟨V, hV, hVs, hVQ⟩ := hQ3
    have hd : ∀ p ∈ unitSquare, DifferentiableAt ℝ Q p := fun p hp =>
      (hVQ.contDiffAt (hV.mem_nhds (hVs hp))).differentiableAt (by simp)
    have hacross := strictMonoOn_across hd (fun p hp => (hQ2 p hp).1) hq.2
    have hT : AntitoneOn (fun x => outward top * (Q (x, s)).2.2) (Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun x hx => ?_) (fun x hx => ?_)
        fun x hx => ?_
      · exact ((hasDerivAt_coords (hasDerivAt_lines (hd (x, s) ⟨hx, hq.2⟩)).1).2.const_mul
          _).continuousAt.continuousWithinAt
      · exact ((hasDerivAt_coords (hasDerivAt_lines (hd (x, s) ⟨interior_subset hx, hq.2⟩)).1
          ).2.const_mul _).differentiableAt.differentiableWithinAt
      · rw [((hasDerivAt_coords (hasDerivAt_lines (hd (x, s) ⟨interior_subset hx, hq.2⟩)).1
          ).2.const_mul _).deriv]
        exact (hQ2 (x, s) (show (x, s) ∈ unitSquare from ⟨interior_subset hx, hq.2⟩)).2.2
    have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have e1 : x = 1 / 2 := by
      rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
      · have y1 := hacross hq.1 hh hlt
        simp only [hv, ← h] at y1
        have huv := (hy hu hvw).1 y1
        have t1 := hT hq.1 hh hlt.le
        simp only [hv, ← h] at t1
        have := arcPoint_height_lt top (show |u| < |v| by
          rwa [abs_of_pos hu0, abs_of_pos (hu0.trans huv)]) hvw
        linarith
      · rfl
      · have y1 := hacross hh hq.1 hgt
        simp only [hv, ← h] at y1
        have huv := (hy hvw hu).1 y1
        have t1 := hT hh hq.1 hgt.le
        simp only [hv, ← h] at t1
        have := arcPoint_height_lt top (show |v| < |u| by
          rwa [abs_of_pos hu0, abs_of_pos (lt_of_lt_of_le hz₀ hv0)]) hu
        linarith
    subst e1
    exact ⟨rfl, hyinj hu hvw (h.trans hv) ▸ ⟨hv0, hv1⟩⟩
  have hneg : ∀ i, ∀ t ∈ Icc (a i) (b i), |z i t| ≤ 3 / 5 := fun i t ht => (habs i t ht).trans hw
  have htop : outward top * outward top = 1 := by cases top <;> simp [outward]
  have hframe : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < (ν i t).1 := fun i t ht => by
    obtain ⟨k, hk, n, e⟩ := hfr i t ht
    obtain ⟨c, -, hc, -⟩ := hvel i t ht
    rw [e, hc]
    simpa using hk
  have hwend : ∀ i, (γ i (arcParam (a i) (b i) top)).2.2 =
      arcParam (lowCut top) (highCut top) top := fun i => by
    rw [hval i _ (hfree_mem i), ← hcut]
    fin_cases i
    · simp [hw₀, arcPoint, arcLog]
    · simp [hw₁]
  exact {
    square_centred := hQ1
    attached₀ := hat₀
    attached₁ := hat₁
    turn_mem := hm
    turns := fun t ht hne => by
      obtain ⟨c, -, hc, hd⟩ := hvel 0 t ht
      simp only [Matrix.cons_val_zero] at hd
      rw [hc]
      have hsign : 0 < (t - m) * (z 0 t * deriv (z 0) t) := by
        have e : z 0 t * deriv (z 0) t =
            (outward top * z 0 t) * (outward top * deriv (z 0) t) := by
          linear_combination -(z 0 t * deriv (z 0) t) * htop
        rw [e]
        rcases lt_or_gt_of_ne hne with h | h
        · have := hmono 0 ht (Ioo_subset_Icc_self hm) h
          simp only [Matrix.cons_val_zero, hzm, mul_zero] at this
          exact mul_pos_of_neg_of_neg (sub_neg.2 h)
            (mul_neg_of_pos_of_neg (by linarith) (by linarith))
        · have := hmono 0 (Ioo_subset_Icc_self hm) ht h
          simp only [Matrix.cons_val_zero, hzm, mul_zero] at this
          exact mul_pos (sub_pos.2 h) (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      have hp : 0 < 1 - z 0 t ^ 2 := by linarith [(arc_sq_le (hneg 0 t ht)).1]
      calc (0 : ℝ) < (outward top * outward top) *
          (5 / 8 * ((t - m) * (z 0 t * deriv (z 0) t)) / (1 - z 0 t ^ 2)) := by
            rw [htop, one_mul]; positivity
        _ = _ := by field_simp
    across_turn := by
      obtain ⟨c, hc0, hc, -⟩ := hvel 0 m (Ioo_subset_Icc_self hm)
      simp only [Matrix.cons_val_zero] at hc0
      rw [hc]
      linarith
    beside := fun t ht hne => by
      rw [hval 0 m (Ioo_subset_Icc_self hm), hval 0 t ht, hzm]
      rcases lt_or_gt_of_ne hne with h | h
      · have := hmono 0 ht (Ioo_subset_Icc_self hm) h
        simp only [Matrix.cons_val_zero, hzm, mul_zero] at this
        cases top <;> simp [outward] at this ⊢
        · have := (hy (hneg 0 t ht) (show |(0 : ℝ)| ≤ 3 / 5 by norm_num)).2 (by linarith)
          nlinarith
        · have := (hy (show |(0 : ℝ)| ≤ 3 / 5 by norm_num) (hneg 0 t ht)).2 (by linarith)
          nlinarith
      · have := hmono 0 (Ioo_subset_Icc_self hm) ht h
        simp only [Matrix.cons_val_zero, hzm, mul_zero] at this
        cases top <;> simp [outward] at this ⊢
        · have := (hy (show |(0 : ℝ)| ≤ 3 / 5 by norm_num) (hneg 0 t ht)).2 (by linarith)
          nlinarith
        · have := (hy (hneg 0 t ht) (show |(0 : ℝ)| ≤ 3 / 5 by norm_num)).2 (by linarith)
          nlinarith
    before₀ := fun t ht _ => by
      rw [hval 0 _ ht, hval 0 _ (hend_mem 0)]
      exact (strictMonoOn_arcPoint top).monotoneOn (abs_le.1 (hneg 0 t ht))
        (abs_le.1 (hneg 0 _ (hend_mem 0))) (hr0 t ht).2
    rises₁ := fun t ht => by
      obtain ⟨c, -, hc, hd⟩ := hvel 1 t ht
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at hd
      rw [hc]
      have hp : 0 < 1 - z 1 t ^ 2 := by linarith [(arc_sq_le (hneg 1 t ht)).1]
      have hu : 0 < z 1 t := by linarith [(hr1 t ht).1]
      calc (0 : ℝ) < 5 / 8 * (outward top * deriv (z 1) t) * (z 1 t / (1 - z 1 t ^ 2)) := by
            positivity
        _ = _ := by ring
    after₁ := fun t ht => by
      rw [hval 1 _ ht, hval 1 _ (hend_mem 1)]
      exact (strictMonoOn_arcPoint top).monotoneOn (abs_le.1 (hneg 1 _ (hend_mem 1)))
        (abs_le.1 (hneg 1 t ht)) (hr1 t ht).1
    square := hQ2
    interval := hab
    smooth_ribbon := hsm
    smooth_square := hQ3
    centred := fun i t ht => by rw [hval i t ht]; rfl
    moving := fun i t ht e => by
      obtain ⟨c, hc0, hc, -⟩ := hvel i t ht
      rw [hc, Prod.ext_iff, Prod.ext_iff] at e
      rw [show c = 0 from e.2.1] at hc0
      simp at hc0
    framed := hframe
    injective := fun i j t ht t' ht' h => by
      rw [hval i t ht, hval j t' ht'] at h
      have e := hyinj (hneg i t ht) (hneg j t' ht') h
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact ⟨rfl, hzinj 0 ht ht' e⟩
      · exact absurd e (ne_of_lt (by linarith [(hr0 t ht).2, (hr1 t' ht').1]))
      · exact absurd e (ne_of_gt (by linarith [(hr1 t ht).1, (hr0 t' ht').2]))
      · exact ⟨rfl, hzinj 1 ht ht' e⟩
    meets := fun i t ht q hq h => by
      rw [hval i t ht] at h
      obtain ⟨hx, hu⟩ := hmid' q hq _ (hneg i t ht) h
      have key : ∀ e : Bool, z i t = z i (arcParam (a i) (b i) (!top)) →
          γ i (arcParam (a i) (b i) (!top)) = Q (1 / 2, level e) →
          t = arcParam (a i) (b i) (!top) ∧ q.2 = level e := fun e he hQe => by
        have ht' := hzinj i ht (hend_mem i) he
        refine ⟨ht', congrArg Prod.snd (hQ4 hq (middle_base_mem e) ?_)⟩
        rw [← hQe, ← ht', hval i t ht, h]
      fin_cases i
      · have hb : arcBase (if top then 0 else 1) 0 = !top := by cases top <;> rfl
        show _ ∧ q.2 = level (arcBase (if top then 0 else 1) 0)
        rw [hb]
        exact key _ (le_antisymm (hr0 t ht).2 hu.1) hat₀
      · have hb : arcBase (if top then 0 else 1) 1 = top := by cases top <;> rfl
        show _ ∧ q.2 = level (arcBase (if top then 0 else 1) 1)
        rw [hb]
        exact key _ (le_antisymm hu.2 (hr1 t ht).1) hat₁
    square_injective := hQ4
    square_immersion := hQ5
    square_upward := hQ6
    square_mem := hQ7
    place := fun i t ht => by rw [hval i t ht]; exact arcPoint_mem top (hneg i t ht)
    inside := fun i t ht hne => by
      rw [hval i t ht]
      have hlt : |z i t| < |w| := by
        rw [abs_of_pos hwpos]
        have := (hrange i t ht).2.2 hne
        fin_cases i
        · simp at this ⊢
          exact abs_lt.2 ⟨by linarith, by linarith [(hr0 t ht).2, (hr1 _ (hend_mem 1)).2]⟩
        · simp at this ⊢
          exact abs_lt.2 ⟨by linarith [(hr1 t ht).1], this⟩
      have h1 := arcPoint_height_lt top hlt (by rwa [abs_of_pos hwpos])
      have h2 : 0 ≤ outward top * ((arcPoint top (z i t)).2.2 - (arcPoint top 0).2.2) := by
        rcases eq_or_ne (z i t) 0 with h0 | h0
        · simp [h0]
        · exact (arcPoint_height_lt top (by rw [abs_zero]; exact abs_pos.2 h0) (hneg i t ht)).le
      rw [hcut] at h1
      cases top <;> simp [outward, arcParam, lowCut, highCut] at h1 h2 hzero ⊢ <;>
        constructor <;> linarith [hzero.1, hzero.2]
    face := hwend
    upright := fun i => by
      obtain ⟨c, -, hc, hd⟩ := hvel i _ (hfree_mem i)
      refine ⟨?_, ((hpl i _ (hfree_mem i)).and (hfree i)).mono fun s hs => ⟨?_, hs.2⟩⟩
      · rw [hc]
        have hp : z i (arcParam (a i) (b i) top) ≠ 0 := by
          fin_cases i <;> simp [hw₀, hw₁, hwpos.ne']
        have hq : 1 - z i (arcParam (a i) (b i) top) ^ 2 ≠ 0 := by
          have := (arc_sq_le (hneg i _ (hfree_mem i))).1
          linarith
        have h2 : deriv (z i) (arcParam (a i) (b i) top) ≠ 0 := fun e => by simp [e] at hd
        have h3 : outward top ≠ 0 := by cases top <;> simp [outward]
        positivity
      · rw [hs.1]; rfl
    after_end := by
      rw [hval 1 _ (hfree_mem 1), hval 1 _ (hend_mem 1)]
      refine (hy (hneg 1 _ (hend_mem 1)) (hneg 1 _ (hfree_mem 1))).2 ?_
      rw [hw₁]
      simpa using (hrange 1 _ (hend_mem 1)).2.2 (by
        cases top
        · exact (hab 1).ne'
        · exact (hab 1).ne)
    attached := fun i => hat i _ (hframe i _ (hend_mem i)) }

/-- A square of a column is right of the extremum of its arc. -/
theorem arcSlope_zero_lt_columnSlope {v u : ℝ} (hv : |v| ≤ 1 / 32)
    (hu : u ∈ Ico (3 / 4 : ℝ) 1) : arcSlope 0 < columnSlope v u := by
  obtain ⟨-, hY, -, hs, -⟩ := columnAxis_bounds hv (Ico_subset_Icc_self hu)
  have hZ : 0 < axisZ (columnAxis v u) := mul_pos (axisFactor_pos _) (hs hu.2)
  set Y := axisY (columnAxis v u)
  set Z := axisZ (columnAxis v u)
  have hY0 : Y < 0 := by linarith
  have hr : √(Y ^ 2 + Z ^ 2) ≤ Z - Y := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hZr : Z ≤ √(Y ^ 2 + Z ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h := Real.one_lt_sqrt_two
  have hd : 0 < √2 * √(Y ^ 2 + Z ^ 2) - (Y + Z) := by nlinarith
  rw [arcSlope, slabSlope, columnSlope, pageSlope]
  show _ < (Z - Y) / _
  norm_num
  rw [← one_div, div_lt_div_iff₀ (by linarith) hd]
  nlinarith

/-- The depths at the coupons of the columns. -/
theorem axisDepth_column :
    -axisDepth (13 / 12) = axisDepth (11 / 12) ∧ axisDepth (11 / 12) < axisDepth (5 / 6) ∧
      ∀ τ ∈ Icc (5 / 6 : ℝ) (11 / 12), axisDepth τ ∈ Icc (axisDepth (11 / 12)) (axisDepth (5 / 6)) ∧
        |axisDepth τ| ≤ 3 / 5 := by
  have hanti := strictAntiOn_axisDepth
  refine ⟨?_, hanti ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num),
    fun τ hτ => ⟨⟨hanti.antitoneOn ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      ⟨by norm_num, by norm_num⟩ hτ.2, hanti.antitoneOn ⟨by norm_num, by norm_num⟩
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ hτ.1⟩, ?_⟩⟩
  · rw [(axisDepth_eq_of_ge (τ := 13 / 12) (by norm_num)).2,
      (axisDepth_eq_of_ge (τ := 11 / 12) (by norm_num)).2, ← Real.sin_neg]
    congr 1
    ring
  · obtain ⟨τ₀, h0, hw⟩ := exists_axisDepth_eq (w := 1 / 2) (by norm_num)
    exact abs_axisDepth_le h0 (by linarith) ⟨by linarith [h0.2, hτ.1], by linarith [hτ.2]⟩

/-- The depth at the cut of a slab and, a little further, the limit of its arc. -/
theorem exists_depth_cut (top : Bool) : ∃ τ ∈ Ioo (1 / 8 : ℝ) (3 / 4), ∃ τ' ∈ Ioo (1 / 8 : ℝ) τ,
    (arcPoint top (axisDepth τ)).2.2 = arcParam (lowCut top) (highCut top) top ∧
      ∀ s ∈ Icc τ' (9 / 8), |axisDepth s| ≤ 3 / 5 := by
  set c : ℝ := if top then -(3 / 10) else 2 * (11 / 20 - Real.log 2) with hc
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have hcb : c ∈ Icc (-(3 / 10) : ℝ) (-(1 / 4)) := by
    rw [hc]; cases top <;> simp only [mem_Icc, Bool.false_eq_true, if_false, if_true] <;>
      constructor <;> linarith
  have he : 7 / 10 ≤ Real.exp c := le_trans (by linarith [hcb.1]) (Real.add_one_le_exp c)
  have he' : Real.exp c ≤ 4 / 5 := by
    refine (Real.exp_le_exp.2 hcb.2).trans ?_
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
  set w := √(1 - Real.exp c) with hw
  have hw1 : 1 / 50 < w := (Real.lt_sqrt (by norm_num)).2 (by linarith)
  have hw2 : w < 57 / 100 := (Real.sqrt_lt' (by norm_num)).2 (by linarith)
  obtain ⟨τ, hτ, hDτ⟩ := exists_axisDepth_eq (w := w) ⟨hw1, by linarith⟩
  obtain ⟨τ', hτ', hDτ'⟩ := exists_axisDepth_eq (w := 29 / 50) (by norm_num)
  have hlt : τ' < τ := by
    refine (strictAntiOn_axisDepth.lt_iff_gt ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩).1 ?_
    rw [hDτ, hDτ']
    linarith
  refine ⟨τ, hτ, τ', ⟨hτ'.1, hlt⟩, ?_, fun s hs =>
    abs_axisDepth_le hτ' (by linarith) hs⟩
  rw [hDτ, arcPoint, arcLog, hw, Real.sq_sqrt (by linarith), sub_sub_cancel, Real.log_exp, hc]
  cases top <;> simp [outward, arcParam, lowCut, highCut] <;> ring

/-- **The cup of the picture.**  Its two colegs reach the cut `1/4` at the free ends. -/
theorem exists_arcPiece_cup : ∃ b : Fin 2 → ℝ, (∀ i, b i ∈ Ioo (-1 : ℝ) (-(1 / 16))) ∧
    IsArcPiece true ![-(13 / 12), -(5 / 6)] b ![slabColeg 1, slabColeg 2]
      ![slabColegFraming 1, slabColegFraming 2] cupPlaque (-1) := by
  obtain ⟨τ, hτ, τ', hτ', hcut, hlim⟩ := exists_depth_cut true
  obtain ⟨hrefl, hlt, hcol⟩ := axisDepth_column
  refine ⟨fun _ => -τ, fun _ => ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, ?_⟩
  have hk : ∀ i : Fin 2, (![1, 2] i : ℕ) = 1 ∨ (![1, 2] i : ℕ) = 2 := by
    intro i; fin_cases i <;> simp
  have hsub : ∀ i, ∀ t ∈ Icc (![-(13 / 12), -(5 / 6)] i : ℝ) (-τ),
      t ∈ Icc (-(13 / 12) : ℝ) (-τ) := fun i t ht => by
    fin_cases i
    · exact ht
    · exact ⟨le_trans (by norm_num) ht.1, ht.2⟩
  have hγ : ∀ i, (![slabColeg 1, slabColeg 2] : Fin 2 → _) i = slabColeg (![1, 2] i) := by
    intro i; fin_cases i <;> rfl
  have hν : ∀ i, (![slabColegFraming 1, slabColegFraming 2] : Fin 2 → _) i =
      slabColegFraming (![1, 2] i) := by
    intro i; fin_cases i <;> rfl
  have hside : ∀ i : Fin 2, axisSide (![1, 2] i) = ![-1, 1] i := by
    intro i; fin_cases i <;> simp [axisSide]
  refine isArcPiece_of_depth (z := fun i t => ![-1, 1] i * axisDepth (-t))
    (w := axisDepth τ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hcut ?_ ?_ cupPlaque_square ?_ ?_
    slabLeg_attached_middle.1.1 slabLeg_attached_middle.1.2 ?_
  · intro i; fin_cases i <;> simp <;> linarith [hτ.2]
  · intro i
    have hk3 : (![1, 2] i : ℕ) < 3 := by rcases hk i with h | h <;> omega
    obtain ⟨U, hU, hUs, h1, h2⟩ := exists_isOpen_contDiffOn_slabColeg hk3
    rw [hγ, hν]
    exact ⟨U, hU, fun t ht => hUs ⟨(hsub i t ht).1, by linarith [ht.2, hτ.1]⟩, h1, h2⟩
  · intro i t ht
    filter_upwards [Ioo_mem_nhds (show (-(9 / 8) : ℝ) < t by linarith [(hsub i t ht).1])
      (show t < -τ' by linarith [ht.2, hτ'.2])] with s hs
    rw [hγ, slabColeg_eq_arcPoint (hk i) ⟨hs.1.le, by linarith [hs.2, hτ'.1]⟩
      (hlim _ ⟨by linarith [hs.2], by linarith [hs.1]⟩), hside]
  · intro i t ht
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_axisDepth (τ := -t)
      ⟨by linarith [ht.2, hτ.1], by linarith [(hsub i t ht).1]⟩
    refine ⟨![-1, 1] i * -d, ?_, ((HasDerivAt.comp (h₂ := axisDepth) t h
      (hasDerivAt_neg t)).congr_deriv (by ring)).const_mul _⟩
    fin_cases i <;> simp [outward] <;> linarith
  · intro i t ht
    rw [hγ, hν]
    exact hasFrontFraming_slabColeg (hk i)
      ⟨(hsub i t ht).1, by linarith [ht.2, hτ.1]⟩
      (hlim _ ⟨by linarith [ht.2, hτ'.2], by linarith [(hsub i t ht).1]⟩)
  · intro i
    rw [hγ, hν]
    filter_upwards [Ioo_mem_nhds (show (-(13 / 12) : ℝ) < -τ by linarith [hτ.2])
      (show -τ < -τ' by linarith [hτ'.2])] with s hs
    exact hasFrontFraming_slabColeg (hk i) ⟨hs.1.le, by linarith [hs.2, hτ'.1]⟩
      (hlim _ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  · exact ⟨by norm_num, by simp; linarith [hτ.2]⟩
  · simp [axisDepth_one]
  · exact (le_abs_self _).trans (hlim τ ⟨hτ'.2.le, by linarith [hτ.2]⟩)
  · simp [arcParam]
  · simp [arcParam]
  · rw [arcPoint_height_zero]
    norm_num [lowCut, highCut]
  · simp [arcParam, hrefl]
    exact hlt
  · intro s hs
    obtain ⟨h1, h2⟩ := hcol ((11 - s) / 12) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine ⟨axisDepth ((11 - s) / 12), ?_, ?_⟩
    · simpa [arcParam, hrefl] using h1
    · have e := slabColeg_eq_arcPoint (k := 2) (Or.inr rfl) (t := (s - 11) / 12)
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
        (by rwa [show -((s - 11) / 12) = (11 - s) / 12 by ring])
      rw [slabColeg, slabCoord_hopfColeg_two (by linarith [hs.2]),
        show 12 * ((s - 11) / 12) + 11 = s by ring,
        show -((s - 11) / 12) = (11 - s) / 12 by ring] at e
      simpa [axisSide] using e
  · intro q hq
    rw [(cupPlaque_eq (column_range_of_mem hq).1 (column_range_of_mem hq).2).1]
    simp only [arcPoint, add_lt_add_iff_left]
    exact strictMono_slabShrink (arcSlope_zero_lt_columnSlope
      (by rw [abs_le]; constructor <;> linarith [hq.1.1, hq.1.2])
      ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩)
  · intro i μ hμ
    rw [hγ]
    fin_cases i
    · exact cupPlaque_attached 0 hμ
    · exact cupPlaque_attached 1 hμ

/-- **The cap of the picture.**  Its two legs reach the cut `1/2` at the free ends. -/
theorem exists_arcPiece_cap : ∃ a : Fin 2 → ℝ, (∀ i, a i ∈ Ioo (17 / 16 : ℝ) 2) ∧
    IsArcPiece false a ![25 / 12, 11 / 6] ![slabLeg 1, slabLeg 2]
      ![slabLegFraming 1, slabLegFraming 2] capPlaque 2 := by
  obtain ⟨τ, hτ, τ', hτ', hcut, hlim⟩ := exists_depth_cut false
  obtain ⟨hrefl, hlt, hcol⟩ := axisDepth_column
  refine ⟨fun _ => 1 + τ, fun _ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, ?_⟩
  have hk : ∀ i : Fin 2, (![1, 2] i : ℕ) = 1 ∨ (![1, 2] i : ℕ) = 2 := by
    intro i; fin_cases i <;> simp
  have hsub : ∀ i, ∀ t ∈ Icc (1 + τ) (![25 / 12, 11 / 6] i : ℝ),
      t ∈ Icc (1 + τ) (25 / 12 : ℝ) := fun i t ht => by
    fin_cases i
    · exact ht
    · exact ⟨ht.1, le_trans ht.2 (by norm_num)⟩
  have hγ : ∀ i, (![slabLeg 1, slabLeg 2] : Fin 2 → _) i = slabLeg (![1, 2] i) := by
    intro i; fin_cases i <;> rfl
  have hν : ∀ i, (![slabLegFraming 1, slabLegFraming 2] : Fin 2 → _) i =
      slabLegFraming (![1, 2] i) := by
    intro i; fin_cases i <;> rfl
  have hside : ∀ i : Fin 2, axisSide (![1, 2] i) = ![-1, 1] i := by
    intro i; fin_cases i <;> simp [axisSide]
  refine isArcPiece_of_depth (z := fun i t => ![-1, 1] i * axisDepth (t - 1))
    (w := axisDepth τ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hcut ?_ ?_ capPlaque_square ?_ ?_
    slabLeg_attached_middle.2.1 slabLeg_attached_middle.2.2 ?_
  · intro i; fin_cases i <;> simp <;> linarith [hτ.2]
  · intro i
    have hk3 : (![1, 2] i : ℕ) < 3 := by rcases hk i with h | h <;> omega
    obtain ⟨U, hU, hUs, h1, h2⟩ := exists_isOpen_contDiffOn_slabLeg hk3
    rw [hγ, hν]
    exact ⟨U, hU, fun t ht => hUs ⟨by linarith [ht.1, hτ.1], (hsub i t ht).2⟩, h1, h2⟩
  · intro i t ht
    filter_upwards [Ioo_mem_nhds (show 1 + τ' < t by linarith [ht.1, hτ'.2])
      (show t < (17 / 8 : ℝ) by linarith [(hsub i t ht).2])] with s hs
    rw [hγ, slabLeg_eq_arcPoint (hk i) ⟨by linarith [hs.1, hτ'.1], hs.2.le⟩
      (hlim _ ⟨by linarith [hs.1], by linarith [hs.2]⟩), hside]
  · intro i t ht
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_axisDepth (τ := t - 1)
      ⟨by linarith [ht.1, hτ.1], by linarith [(hsub i t ht).2]⟩
    refine ⟨![-1, 1] i * d, ?_, (h.comp_sub_const t 1).const_mul _⟩
    fin_cases i <;> simp [outward] <;> linarith
  · intro i t ht
    rw [hγ, hν]
    exact hasFrontFraming_slabLeg (hk i)
      ⟨by linarith [ht.1, hτ.1], (hsub i t ht).2⟩
      (hlim _ ⟨by linarith [ht.1, hτ'.2], by linarith [(hsub i t ht).2]⟩)
  · intro i
    rw [hγ, hν]
    filter_upwards [Ioo_mem_nhds (show 1 + τ' < 1 + τ by linarith [hτ'.2])
      (show 1 + τ < (25 / 12 : ℝ) by linarith [hτ.2])] with s hs
    exact hasFrontFraming_slabLeg (hk i) ⟨by linarith [hs.1, hτ'.1], hs.2.le⟩
      (hlim _ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  · exact ⟨show 1 + τ < 2 by linarith [hτ.2], by norm_num⟩
  · norm_num [axisDepth_one]
  · exact (le_abs_self _).trans (hlim τ ⟨hτ'.2.le, by linarith [hτ.2]⟩)
  · simp [arcParam]
  · simp [arcParam]
  · rw [arcPoint_height_zero]
    have := Real.log_two_gt_d9
    have := Real.log_two_lt_d9
    simp [lowCut, highCut]
    constructor <;> linarith
  · norm_num [arcParam, hrefl]
    exact hlt
  · intro s hs
    obtain ⟨h1, h2⟩ := hcol ((10 + s) / 12) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨axisDepth ((10 + s) / 12), ?_, ?_⟩
    · norm_num [arcParam, hrefl]
      exact h1
    · have e := slabLeg_eq_arcPoint (k := 2) (Or.inr rfl) (t := (s + 22) / 12)
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
        (by rwa [show (s + 22) / 12 - 1 = (10 + s) / 12 by ring])
      rw [slabLeg, slabCoord_hopfLeg_two (by linarith [hs.1]),
        show 12 * ((s + 22) / 12) - 22 = s by ring,
        show (s + 22) / 12 - 1 = (10 + s) / 12 by ring] at e
      simpa [axisSide] using e
  · intro q hq
    rw [(capPlaque_eq (column_range_of_mem hq).1 (column_range_of_mem hq).2).1]
    simp only [arcPoint, add_lt_add_iff_left]
    exact strictMono_slabShrink (arcSlope_zero_lt_columnSlope
      (by rw [abs_le]; constructor <;> linarith [hq.1.1, hq.1.2])
      ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩)
  · intro i μ hμ
    rw [hγ]
    fin_cases i
    · exact capPlaque_attached 0 hμ
    · exact capPlaque_attached 1 hμ

end BordismPresentation.ModularFunctor

end
