import Canon.Other.Proofs.Lemmas.Skein.MarkedStrands.Character
import Mathlib.Algebra.DualNumber

/-!
# A character of the Muller algebra that sees the order of ends

On a surface whose marked points are on the boundary, two ends at one marked point always make a
positive frame in exactly one order. So the twist of a link has the parity of the number of pairs
of ends at one point with different heights. Over the dual numbers modulo two, with `v = 1 + ε`,
the state sum times `v` to the number of pairs of simultaneous ends is therefore a character of
the Muller algebra: it separates the orders of two ends at one marked point.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-! ### Inward velocities -/

lemma endVelocity_zero_pos {D : CurveDiagram S} {i : Fin D.numCurves} (hi : D.isArc i = true)
    (b : Bool) (hx : D.curve i (endParam b) ∈ S.boundary) :
    0 < endVelocity S (D.curve i) b 0 := by
  have hne := (D.isTransverse.2.2.2.1 i hi b).2 hx
  have hd := (D.isRegularPath i).contMDiffOn (endParam b) (endParam_mem_paramDomain b)
  have hf := (hd.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.2
  set g := extChartAt (𝓡∂ 2) (D.curve i (endParam b)) ∘ D.curve i with hg
  obtain ⟨A, hA1, hF⟩ : ∃ A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2),
      A 1 = curveVelocityWithin S true (D.curve i) (endParam b) ∧
        HasFDerivWithinAt g A (Icc 0 1) (endParam b) := by
    simp only [mfld_simps] at hf
    exact ⟨_, rfl, hf⟩
  have hf' : HasDerivWithinAt g (curveVelocityWithin S true (D.curve i) (endParam b))
      (Icc 0 1) (endParam b) := hA1 ▸ hF.hasDerivWithinAt
  have h0 : g (endParam b) 0 = 0 := by
    have h : extChartAt (𝓡∂ 2) (D.curve i (endParam b)) (D.curve i (endParam b)) ∈
        frontier (range (𝓡∂ 2)) := (𝓡∂ 2).isBoundaryPoint_iff.1 hx
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h
    exact h.symm
  have hl : Tendsto (fun y => slope g (endParam b) y 0) (𝓝[Icc 0 1 \ {endParam b}] endParam b)
      (𝓝 (curveVelocityWithin S true (D.curve i) (endParam b) 0)) :=
    ((PiLp.continuous_apply 2 _ (0 : Fin 2)).tendsto _).comp
      (hasDerivWithinAt_iff_tendsto_slope.1 hf')
  have hpos : ∀ y, 0 ≤ g y 0 := fun y => by
    show 0 ≤ (extChartAt (𝓡∂ 2) (D.curve i (endParam b)) (D.curve i y)) 0
    exact (chartAt (EuclideanHalfSpace 2) (D.curve i (endParam b)) (D.curve i y)).2
  have hnb : (𝓝[Icc (0 : ℝ) 1 \ {endParam b}] endParam b).NeBot :=
    neBot_punctured (endParam_mem_paramDomain b : endParam b ∈ Icc (0 : ℝ) 1)
  refine lt_of_le_of_ne ?_ (Ne.symm hne)
  cases b
  · refine le_of_le_of_eq (ge_of_tendsto hl ?_) (by simp [endVelocity])
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [slope, vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, h0, sub_zero, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.2 ?_) (hpos y)
    simpa [endParam] using hy.1.1
  · have : curveVelocityWithin S true (D.curve i) (endParam true) 0 ≤ 0 := by
      refine le_of_tendsto hl ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [slope, vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, h0, sub_zero, smul_eq_mul]
      refine mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 ?_) (hpos y)
      simpa [endParam] using sub_nonpos.2 hy.1.2
    simpa [endVelocity] using this

/-- Two linearly independent vectors make a positive frame in one of the two orders. -/
lemma isPositiveFrame_or_swap {x : S.carrier} {v w : EuclideanSpace ℝ (Fin 2)}
    (h : LinearIndependent ℝ ![v, w]) :
    IsPositiveFrame x v w ∧ ¬IsPositiveFrame x w v ∨
      ¬IsPositiveFrame x v w ∧ IsPositiveFrame x w v := by
  unfold IsPositiveFrame
  generalize S.orientation.orient x = o
  induction o using Module.Ray.ind with | h f hf =>
  rw [isPositiveFrame_rayOfNeZero, isPositiveFrame_rayOfNeZero]
  set c := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)
  have hswap : (fun i => ![w, v] (Fin.cast c i)) =
      (fun i => ![v, w] (Fin.cast c i)) ∘ Equiv.swap (Fin.cast c.symm 0) (Fin.cast c.symm 1) := by
    funext i
    obtain ⟨j, rfl⟩ : ∃ j, Fin.cast c.symm j = i := ⟨Fin.cast c i, by simp⟩
    fin_cases j <;> simp
  have hne : f (fun i => ![v, w] (Fin.cast c i)) ≠ 0 := by
    have hli := h.comp (Fin.cast c) (Fin.cast_injective c)
    let B := basisOfLinearIndependentOfCardEqFinrank' _ hli (Fintype.card_fin _)
    have := (f.map_basis_ne_zero_iff B).2 hf
    simpa [B, Function.comp_def] using this
  rw [hswap, f.map_swap _ (by simp [Fin.ext_iff])]
  rcases hne.lt_or_gt with h' | h'
  · exact .inr ⟨h'.not_gt, by linarith⟩
  · exact .inl ⟨h', by linarith⟩

namespace CurveDiagram

variable {D : CurveDiagram S}

/-- The point of an end. -/
def endPoint (D : CurveDiagram S) (a : D.ends) : S.carrier := D.curve a.1.1 (endParam a.1.2)

/-- The inward velocity at an end. -/
def endVec (D : CurveDiagram S) (a : D.ends) : EuclideanSpace ℝ (Fin 2) :=
  endVelocity S (D.curve a.1.1) a.1.2

lemma isArc_of_mem_ends (a : D.ends) : D.isArc a.1.1 = true := (Finset.mem_filter.1 a.2).2

lemma endPoint_mem_marked (a : D.ends) : D.endPoint a ∈ S.marked :=
  D.isTransverse.end_mem_marked (isArc_of_mem_ends a) _

lemma eq_of_endVec {a b : D.ends} (hp : D.endPoint a = D.endPoint b) {r : ℝ} (hr : 0 < r)
    (h : D.endVec a = r • D.endVec b) : a = b := by
  obtain ⟨h₁, h₂⟩ := D.toStrands.end_unique a.1.1 b.1.1 a.1.2 b.1.2 r (isArc_of_mem_ends a)
    (isArc_of_mem_ends b) hp hr h
  exact Subtype.ext (Prod.ext h₁ h₂)

/-- At a boundary point two ends make a positive frame in exactly one order. -/
lemma frame_iff_not (hS : S.BoundaryMarked) {a b : D.ends} (hp : D.endPoint a = D.endPoint b)
    (hab : a ≠ b) : IsPositiveFrame (D.endPoint a) (D.endVec a) (D.endVec b) ↔
      ¬IsPositiveFrame (D.endPoint a) (D.endVec b) (D.endVec a) := by
  have ha : 0 < D.endVec a 0 :=
    endVelocity_zero_pos (isArc_of_mem_ends a) _ (hS (endPoint_mem_marked a))
  have hb : 0 < D.endVec b 0 :=
    endVelocity_zero_pos (isArc_of_mem_ends b) _ (hS (endPoint_mem_marked b))
  have hli : LinearIndependent ℝ ![D.endVec a, D.endVec b] := by
    refine (LinearIndependent.pair_iff' fun h => by simp [h] at ha).2 fun r h => ?_
    have hr : 0 < r := by
      have h' : r * D.endVec a 0 = D.endVec b 0 := congrArg (fun u => u 0) h
      exact (mul_pos_iff_of_pos_right ha).1 (h'.symm ▸ hb)
    exact hab (eq_of_endVec hp.symm hr h.symm).symm
  rcases isPositiveFrame_or_swap (x := D.endPoint a) hli with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

/-- The square of a window is covered by a closed set without marked points. -/
lemma _root_.Canon.MarkedSurface.IsPlanarWindow.exists_isClosed
    {φ : EuclideanSpace ℝ (Fin 2) → S.carrier}
    (h : IsPlanarWindow S φ) :
    ∃ W, IsClosed W ∧ φ '' modelSquare ⊆ W ∧ ∀ x ∈ S.marked, x ∉ W := by
  refine ⟨φ '' Metric.closedBall 0 2, ((isCompact_closedBall _ _).image h.1.continuous).isClosed,
    image_mono fun p hp => ?_, ?_⟩
  · have h0 := sq_lt_sq.2 (show |p 0| < |(1 : ℝ)| by simpa using hp 0)
    have h1 := sq_lt_sq.2 (show |p 1| < |(1 : ℝ)| by simpa using hp 1)
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_le_left zero_le_two]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith
  · rintro _ hx ⟨p, -, rfl⟩
    exact (h.2.2 p).2.1 hx

/-- Parameters which tend to two ends have quotients of the sign of the inward directions. -/
lemma _root_.Canon.MarkedSurface.signOf_mul_nonneg {σ τ : ℕ → ℝ} {a b : Bool} {ρ : ℝ}
    (hσ : ∀ n, σ n ∈ Icc (0 : ℝ) 1) (hτ : ∀ n, τ n ∈ Icc (0 : ℝ) 1)
    (hq : Tendsto (fun n => (τ n - endParam a) / (σ n - endParam b)) atTop (𝓝 ρ)) :
    0 ≤ signOf (!b) * ρ * signOf (!a) := by
  refine ge_of_tendsto ((hq.const_mul (signOf (!b))).mul_const (signOf (!a)))
    (.of_forall fun n => ?_)
  obtain ⟨h0, h1⟩ := hτ n
  obtain ⟨h2, h3⟩ := hσ n
  cases a <;> cases b <;> simp only [endParam, Bool.cond_true, Bool.cond_false, Bool.not_true,
    Bool.not_false, signOf_true, signOf_false, one_mul, mul_one, mul_neg_one, neg_one_mul,
    neg_neg]
  · exact div_nonneg (by linarith) (by linarith)
  · exact neg_nonneg.2 (div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  · exact neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  · exact div_nonneg_of_nonpos (by linarith) (by linarith)

/-- An end of a path which runs on the diagram near that end is an end of the diagram. -/
lemma exists_end_of_frequently {γ : ℝ → S.carrier} (hγ : IsRegularPath S γ) (b : Bool)
    (hm : γ (endParam b) ∈ S.marked)
    (h : ∃ᶠ y in 𝓝[Icc 0 1 \ {endParam b}] endParam b, γ y ∈ D.image) :
    ∃ a : D.ends, D.endPoint a = γ (endParam b) ∧
      ∃ r : ℝ, 0 < r ∧ endVelocity S γ b = r • D.endVec a := by
  obtain ⟨σ, hσ, hσe⟩ :=
    exists_seq_forall_of_frequently (h.and_eventually eventually_mem_nhdsWithin)
  have hP : ∀ n, ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, γ (σ n) = D.curve j t := fun n => by
    have := (hσe n).1
    rw [← D.image_toStrands] at this
    obtain ⟨j, t, ht, htj⟩ := mem_iUnion.1 this
    exact ⟨j, t, ht, htj.symm⟩
  obtain ⟨j, t, ht, φ, hφ, τ, hτ, hτt, hp⟩ := exists_subseq_witness hP
  obtain ⟨hx, ρ, hρ, hv, hq, -⟩ := hγ.exists_smul_velocity (D.isRegularPath j)
    (fun n => (hσe (φ n)).2.1) hτ (fun n => (hσe (φ n)).2.2)
    ((tendsto_nhdsWithin_iff.1 hσ).1.comp hφ.tendsto_atTop) hτt hp
  obtain ⟨hj, a, rfl⟩ :=
    (D.isTransverse.mem_marked_iff (D.Icc_subset_paramDomain j ht)).1 (hx ▸ hm)
  refine ⟨⟨(j, a), Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩, hx.symm,
    signOf (!b) * ρ * signOf (!a), lt_of_le_of_ne ?_ (Ne.symm (mul_ne_zero
      (mul_ne_zero (signOf_ne_zero _) hρ) (signOf_ne_zero _))), ?_⟩
  · exact signOf_mul_nonneg (fun n => (hσe (φ n)).2.1) hτ hq
  · have e : ∀ (c : ℝ → S.carrier) (d : Bool),
        endVelocity S c d = signOf (!d) • curveVelocityWithin S true c (endParam d) := by
      intro c d; cases d <;> rfl
    rw [endVec, e, e, hv, smul_smul, smul_smul, mul_assoc _ (signOf (!a)), signOf_mul_self,
      mul_one]

/-- Two diagrams with the same points near the marked points have the same ends. -/
lemma exists_endEquiv {D' : CurveDiagram S} {W : Set S.carrier}
    (hW : IsClosed W) (hWm : ∀ x ∈ S.marked, x ∉ W) (h : D'.image \ W = D.image \ W) :
    ∃ E : D'.ends ≃ D.ends, ∀ a, D.endPoint (E a) = D'.endPoint a ∧
      ∃ r : ℝ, 0 < r ∧ D'.endVec a = r • D.endVec (E a) := by
  have key : ∀ A B : CurveDiagram S, A.image \ W ⊆ B.image → ∀ a : A.ends, ∃ b : B.ends,
      B.endPoint b = A.endPoint a ∧ ∃ r : ℝ, 0 < r ∧ A.endVec a = r • B.endVec b := by
    intro A B hAB a
    refine exists_end_of_frequently (A.isRegularPath a.1.1) a.1.2 (A.endPoint_mem_marked a) ?_
    have := neBot_punctured (endParam_mem_paramDomain a.1.2 : endParam a.1.2 ∈ Icc (0 : ℝ) 1)
    have hc := (A.isRegularPath a.1.1).continuousOn (endParam a.1.2) (endParam_mem_paramDomain _)
    refine Eventually.frequently ?_
    filter_upwards [(hc.mono sdiff_subset).tendsto.eventually (hW.isOpen_compl.mem_nhds
      (hWm _ (A.endPoint_mem_marked a))), self_mem_nhdsWithin] with y hy hyI
    exact hAB ⟨A.apply_mem_image _ (A.Icc_subset_paramDomain _ hyI.1), hy⟩
  choose f hfp r hr hf using key D' D (h ▸ sdiff_subset)
  choose g hgp r' hr' hg using key D D' (h.symm ▸ sdiff_subset)
  refine ⟨⟨f, g, fun a => ?_, fun a => ?_⟩, fun a => ⟨hfp a, r a, hr a, hf a⟩⟩
  · exact eq_of_endVec ((hgp _).trans (hfp a)) (inv_pos.2 (mul_pos (hr a) (hr' (f a))))
      (by rw [hf a, hg (f a), smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀
        (mul_pos (hr a) (hr' (f a))).ne', one_smul])
  · exact eq_of_endVec ((hfp _).trans (hgp a)) (inv_pos.2 (mul_pos (hr' a) (hr (g a))))
      (by rw [hg a, hf (g a), smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀
        (mul_pos (hr' a) (hr (g a))).ne', one_smul])

/-- The ends of a transverse union are the ends of the two diagrams. -/
lemma IsUnion.exists_endEquiv {D₁ D₂ : CurveDiagram S} (h : IsUnion D₁ D₂ D) :
    ∃ E : D₁.ends ⊕ D₂.ends ≃ D.ends,
      (∀ c, D.endPoint (E c) = Sum.elim D₁.endPoint D₂.endPoint c) ∧
      ∀ c, ∃ r : ℝ, 0 < r ∧ Sum.elim D₁.endVec D₂.endVec c = r • D.endVec (E c) := by
  obtain ⟨himg, hdis⟩ := h
  have hmemdir : ∀ (M : CurveDiagram S) (c : M.ends) (r : ℝ), 0 < r →
      r • M.endVec c ∈ M.directions (M.endPoint c) := fun M c r hr =>
    M.endVelocity_mem_directions (CurveDiagram.isArc_of_mem_ends c) c.1.2 hr
  have hL : ∀ a : D.ends, ∃ c : D₁.ends ⊕ D₂.ends, ∃ r : ℝ, 0 < r ∧
      Sum.elim D₁.endPoint D₂.endPoint c = D.endPoint a ∧
      D.endVec a = r • Sum.elim D₁.endVec D₂.endVec c := by
    intro a
    have := neBot_punctured (endParam_mem_paramDomain a.1.2 : endParam a.1.2 ∈ Icc (0 : ℝ) 1)
    have hev : ∀ᶠ y in 𝓝[Icc 0 1 \ {endParam a.1.2}] endParam a.1.2,
        D.curve a.1.1 y ∈ D₁.image ∨ D.curve a.1.1 y ∈ D₂.image := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact himg.le (D.apply_mem_image _
        (D.Icc_subset_paramDomain _ hy.1))
    rcases frequently_or_distrib.1 hev.frequently with hf | hf
    · obtain ⟨c, hc, r, hr, hv⟩ := CurveDiagram.exists_end_of_frequently
        (D.isRegularPath _) a.1.2 (D.endPoint_mem_marked a) hf
      exact ⟨.inl c, r, hr, hc, hv⟩
    · obtain ⟨c, hc, r, hr, hv⟩ := CurveDiagram.exists_end_of_frequently
        (D.isRegularPath _) a.1.2 (D.endPoint_mem_marked a) hf
      exact ⟨.inr c, r, hr, hc, hv⟩
  have hXY : ∀ M : CurveDiagram S, M.image ⊆ D.image → ∀ c : M.ends, ∃ a : D.ends,
      D.endPoint a = M.endPoint c ∧ ∃ r : ℝ, 0 < r ∧ M.endVec c = r • D.endVec a := by
    intro M hM c
    have := neBot_punctured (endParam_mem_paramDomain c.1.2 : endParam c.1.2 ∈ Icc (0 : ℝ) 1)
    refine CurveDiagram.exists_end_of_frequently (M.isRegularPath _) _
      (M.endPoint_mem_marked c) (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hM (M.apply_mem_image _
      (M.Icc_subset_paramDomain _ hy.1))
  have hg' : ∀ c : D₁.ends ⊕ D₂.ends, ∃ a : D.ends,
      D.endPoint a = Sum.elim D₁.endPoint D₂.endPoint c ∧ ∃ r : ℝ, 0 < r ∧
        Sum.elim D₁.endVec D₂.endVec c = r • D.endVec a := by
    rintro (c | c)
    · exact hXY D₁ (fun z hz => himg.ge (.inl hz)) c
    · exact hXY D₂ (fun z hz => himg.ge (.inr hz)) c
  choose g hgp r hr hgv using hg'
  have hinj : Function.Injective g := by
    intro c d hcd
    obtain ⟨q, hq, hv⟩ : ∃ q : ℝ, 0 < q ∧
        Sum.elim D₁.endVec D₂.endVec c = q • Sum.elim D₁.endVec D₂.endVec d :=
      ⟨r c / r d, div_pos (hr c) (hr d), by
        rw [hgv c, hgv d, hcd, smul_smul, div_mul_cancel₀ _ (hr d).ne']⟩
    have hpt := (hgp c).symm.trans ((congrArg D.endPoint hcd).trans (hgp d))
    rcases c with c | c <;> rcases d with d | d <;> simp only [Sum.elim_inl, Sum.elim_inr] at hpt hv
    · rw [D₁.eq_of_endVec hpt hq hv]
    · exact ((hdis _).notMem_of_mem_left (hmemdir D₁ c 1 one_pos)
        (by rw [one_smul, hpt, hv]; exact hmemdir D₂ d q hq)).elim
    · exact ((hdis _).notMem_of_mem_right (hmemdir D₂ c 1 one_pos)
        (by rw [one_smul, hpt, hv]; exact hmemdir D₁ d q hq)).elim
    · rw [D₂.eq_of_endVec hpt hq hv]
  have hsurj : Function.Surjective g := by
    intro a
    obtain ⟨c, q, hq, hcp, hcv⟩ := hL a
    refine ⟨c, D.eq_of_endVec ((hgp c).trans hcp) (inv_pos.2 (mul_pos hq (hr c))) ?_⟩
    rw [hcv, hgv c, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀
      (mul_pos hq (hr c)).ne', one_smul]
  exact ⟨Equiv.ofBijective g ⟨hinj, hsurj⟩, hgp, fun c => ⟨r c, hr c, hgv c⟩⟩

end CurveDiagram

namespace Link

variable {L L' : Link S}

/-- The height at an end. -/
def endHeight (L : Link S) (a : L.ends) : ℝ := L.height a.1.1 (endParam a.1.2)

lemma isStrandDirection_endVec (a : L.ends) {r : ℝ} (hr : 0 < r) :
    L.IsStrandDirection a.1.1 (endParam a.1.2) (r • L.endVec a) := by
  have hi := CurveDiagram.isArc_of_mem_ends (D := L.toCurveDiagram) a
  obtain ⟨⟨i, b⟩, hm⟩ := a
  refine ⟨r * signOf (!b), mul_ne_zero hr.ne' (signOf_ne_zero _), fun _ => ?_, ?_⟩
  · cases b <;> simp [endParam, hr]
  · simp only [CurveDiagram.endVec, endVelocity, smul_smul, hi]
    cases b <;> simp

/-- Whether an end is over another can be read from the crossing data at its point. -/
lemma isOver_end_iff {a b : L.ends} (hp : L.endPoint a = L.endPoint b) {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) :
    L.IsOver (L.endPoint a) (r • L.endVec a) (s • L.endVec b) ↔
      L.endHeight b < L.endHeight a := by
  have hd : ∀ c : L.ends, endParam c.1.2 ∈ paramDomain (L.isArc c.1.1) := fun c => by
    rw [CurveDiagram.isArc_of_mem_ends (D := L.toCurveDiagram) c]
    exact endParam_mem_paramDomain _
  refine ⟨?_, fun h => ⟨_, _, hd a, _, _, hd b, rfl, hp.symm, h,
    isStrandDirection_endVec a hr, isStrandDirection_endVec b hs⟩⟩
  rintro ⟨i, t, ht, j, u, hu, hit, hju, hlt, hti, huj⟩
  rwa [height_eq hti (isStrandDirection_endVec a hr) ht (hd a) hit,
    height_eq huj (isStrandDirection_endVec b hs) hu (hd b) (hju.trans hp)] at hlt

open Classical in
/-- The pairs of different ends at one point which satisfy `P`. -/
def endPairsWith (L : Link S) (P : L.ends → L.ends → Prop) : Finset (L.ends × L.ends) :=
  Finset.univ.filter fun p => p.1 ≠ p.2 ∧ L.endPoint p.1 = L.endPoint p.2 ∧ P p.1 p.2

/-- The parity of the number of pairs of simultaneous ends. -/
def tieParity (L : Link S) : ZMod 2 :=
  (((L.endPairsWith fun a b => L.endHeight a = L.endHeight b).card / 2 : ℕ) : ZMod 2)

lemma card_endPairsWith_of_equiv (E : L'.ends ≃ L.ends) {P : L.ends → L.ends → Prop}
    {P' : L'.ends → L'.ends → Prop} (hpt : ∀ a, L.endPoint (E a) = L'.endPoint a)
    (h : ∀ a b, L'.endPoint a = L'.endPoint b → (P' a b ↔ P (E a) (E b))) :
    (L'.endPairsWith P').card = (L.endPairsWith P).card := by
  classical
  refine Finset.card_equiv (E.prodCongr E) fun p => ?_
  simp only [endPairsWith, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.prodCongr_apply,
    Prod.map_fst, Prod.map_snd, ne_eq, E.injective.eq_iff, hpt]
  exact and_congr_right fun _ => and_congr_right fun hp => h _ _ hp

lemma tieParity_eq_of_equiv (E : L'.ends ≃ L.ends) (hpt : ∀ a, L.endPoint (E a) = L'.endPoint a)
    (h : ∀ a b, L'.endPoint a = L'.endPoint b →
      (L'.endHeight a < L'.endHeight b ↔ L.endHeight (E a) < L.endHeight (E b))) :
    L'.tieParity = L.tieParity := by
  unfold tieParity
  rw [card_endPairsWith_of_equiv E (P := fun a b => L.endHeight a = L.endHeight b) hpt
    fun a b hp => ?_]
  simp only [le_antisymm_iff, ← not_lt, h a b hp, h b a hp.symm]

open Classical in
/-- A symmetric relation holds for twice as many pairs as it holds for pairs in positive order. -/
lemma card_endPairsWith (hS : S.BoundaryMarked) {P : L.ends → L.ends → Prop}
    (hP : ∀ a b, P a b → P b a) :
    (L.endPairsWith P).card = 2 * ((L.endPairsWith P).filter fun p =>
      IsPositiveFrame (L.endPoint p.1) (L.endVec p.1) (L.endVec p.2)).card := by
  rw [two_mul, ← Finset.card_filter_add_card_filter_not (s := L.endPairsWith P) fun p =>
    IsPositiveFrame (L.endPoint p.1) (L.endVec p.1) (L.endVec p.2)]
  congr 1
  refine Finset.card_equiv (Equiv.prodComm _ _) fun ⟨a, b⟩ => ?_
  simp only [endPairsWith, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.prodComm_apply,
    Prod.swap_prod_mk]
  constructor
  · rintro ⟨⟨hne, hp, h⟩, hf⟩
    refine ⟨⟨hne.symm, hp.symm, hP _ _ h⟩, ?_⟩
    rw [← hp]
    by_contra hf'
    exact hf ((CurveDiagram.frame_iff_not hS hp hne).2 hf')
  · rintro ⟨⟨hne, hp, h⟩, hf⟩
    refine ⟨⟨hne.symm, hp.symm, hP _ _ h⟩, fun hf' => ?_⟩
    rw [← hp] at hf'
    exact (CurveDiagram.frame_iff_not hS hp hne).1 hf hf'

open Classical in
/-- The twist and the parity of the simultaneous pairs add up to the parity of all pairs. -/
lemma twist_add_tieParity (hS : S.BoundaryMarked) (L : Link S) :
    (L.endpointTwist : ZMod 2) + L.tieParity =
      (((L.endPairsWith fun _ _ => True).card / 2 : ℕ) : ZMod 2) := by
  rw [tieParity, card_endPairsWith hS fun a b h => h.symm, card_endPairsWith hS fun _ _ h => h,
    Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos]
  unfold endpointTwist endPairsWith
  rw [← Finset.sum_coe_sort L.ends, Finset.card_filter, Finset.card_filter, Finset.sum_filter,
    Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_coe_sort L.ends, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  show _ + _ = _
  by_cases hf : IsPositiveFrame (L.endPoint a) (L.endVec a) (L.endVec b)
  · by_cases hp : L.endPoint a = L.endPoint b
    · have hne : a ≠ b := by
        rintro rfl
        obtain ⟨f, -, -, hpos⟩ := hf
        rw [f.map_eq_zero_of_eq _ (i := Fin.cast finrank_euclideanSpace_fin.symm 0)
          (j := Fin.cast finrank_euclideanSpace_fin.symm 1) (by simp) (by simp [Fin.ext_iff])] at hpos
        exact lt_irrefl _ hpos
      simp only [CurveDiagram.endPoint, CurveDiagram.endVec] at hp hf
      rw [if_pos ⟨hp, hf⟩]
      simp only [CurveDiagram.endPoint, CurveDiagram.endVec, hne, hp, ne_eq, not_false_eq_true,
        true_and, and_true, if_true]
      rw [hp] at hf
      simp only [hf, if_true]
      rcases lt_trichotomy (L.endHeight a) (L.endHeight b) with h | h | h
      · rw [if_neg h.ne, sign_neg (sub_neg.2 h : L.height _ _ - L.height _ _ < 0)]
        simp [CharTwo.neg_eq]
      · rw [if_pos h, show L.height a.1.1 _ - L.height b.1.1 _ = 0 from sub_eq_zero.2 h, sign_zero]
        simp
      · rw [if_neg h.ne', sign_pos (sub_pos.2 h : 0 < L.height _ _ - L.height _ _)]
        simp
    · rw [if_neg fun h => hp h.1]
      simp [hp]
  · rw [if_neg fun h => hf h.2]
    simp [hf]

/-- A homotopy keeps the parity of the simultaneous pairs. -/
lemma IsHomotopic.tieParity_eq (h : L.IsHomotopic L') : L.tieParity = L'.tieParity := by
  induction h with
  | rel L L' hstep =>
    obtain ⟨Φ, e, hA, hc, -, hcmp, h0, -, h1, hover⟩ := hstep
    let E : L.ends ≃ (Φ 1).ends :=
      ((e 1).prodCongr (Equiv.refl Bool)).subtypeEquiv fun a => by
        simp [CurveDiagram.ends, hA 1 a.1]
    have hE : ∀ a : L.ends, (Φ 1).endPoint (E a) = L.endPoint a := fun a =>
      Link.family_apply_endParam hA hc h0 (CurveDiagram.isArc_of_mem_ends a) a.1.2 1
    rw [tieParity_eq_of_equiv E hE fun a b hp => (hcmp 1 a.1 a.2 b.1 b.2 hp).symm]
    obtain ⟨E', hE'⟩ := CurveDiagram.exists_endEquiv (D := L'.toCurveDiagram)
      (D' := (Φ 1).toCurveDiagram) isClosed_empty (fun _ _ => id) (by rw [h1])
    refine tieParity_eq_of_equiv E' (fun a => (hE' a).1) fun a b hp => ?_
    obtain ⟨ha, r, hr, hra⟩ := hE' a
    obtain ⟨hb, s, hs, hsb⟩ := hE' b
    rw [← isOver_end_iff hp.symm one_pos one_pos, one_smul, one_smul,
      ← isOver_end_iff (hb.trans (hp.symm.trans ha.symm)) hs hr, hra, hsb, hb, hover]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Crossing data that agree at the marked points give the same parity. -/
lemma tieParity_eq_of_isOver {W : Set S.carrier} (hW : IsClosed W)
    (hWm : ∀ x ∈ S.marked, x ∉ W) (h : L'.image \ W = L.image \ W)
    (ho : ∀ x ∈ S.marked, L'.IsOver x = L.IsOver x) : L'.tieParity = L.tieParity := by
  obtain ⟨E, hE⟩ := CurveDiagram.exists_endEquiv (D := L.toCurveDiagram)
    (D' := L'.toCurveDiagram) hW hWm h
  refine tieParity_eq_of_equiv E (fun a => (hE a).1) fun a b hp => ?_
  obtain ⟨ha, r, hr, hra⟩ := hE a
  obtain ⟨hb, s, hs, hsb⟩ := hE b
  rw [← isOver_end_iff hp.symm one_pos one_pos, one_smul, one_smul,
    ← isOver_end_iff (hb.trans (hp.symm.trans ha.symm)) hs hr, hra, hsb, hb,
    ho _ (CurveDiagram.endPoint_mem_marked b)]

/-- The parity of the simultaneous pairs is additive under superposition. -/
lemma IsSuperposition.tieParity {X Y : Link S} (hS : S.BoundaryMarked)
    (h : IsSuperposition X Y L) : L.tieParity = X.tieParity + Y.tieParity := by
  classical
  obtain ⟨⟨himg, hdis⟩, ho⟩ := h
  obtain ⟨E, hgp, hgv'⟩ := CurveDiagram.IsUnion.exists_endEquiv ⟨himg, hdis⟩
  choose r hr hgv using hgv'
  let g : X.ends ⊕ Y.ends → L.ends := E
  replace hgp : ∀ c, L.endPoint (g c) = Sum.elim X.endPoint Y.endPoint c := hgp
  replace hgv : ∀ c, Sum.elim X.endVec Y.endVec c = r c • L.endVec (g c) := hgv
  have hmemdir : ∀ (M : Link S) (c : M.ends) (r : ℝ), 0 < r →
      r • M.endVec c ∈ M.directions (M.endPoint c) := fun M c r hr =>
    M.toCurveDiagram.endVelocity_mem_directions (CurveDiagram.isArc_of_mem_ends c) c.1.2 hr
  -- the comparisons of heights at the ends of the superposition
  have hover : ∀ c d, L.endPoint (g c) = L.endPoint (g d) →
      (L.endHeight (g d) < L.endHeight (g c) ↔
        L.IsOver (L.endPoint (g c)) (Sum.elim X.endVec Y.endVec c)
          (Sum.elim X.endVec Y.endVec d)) := fun c d hp => by
    rw [hgv c, hgv d]; exact (isOver_end_iff hp (hr c) (hr d)).symm
  have hdir : ∀ (M : Link S) x u w, M.IsOver x u w → u ∈ M.directions x ∧ w ∈ M.directions x := by
    rintro M x u w ⟨i, s, hs, j, t, ht, his, hjt, -, hsi, htj⟩
    exact ⟨⟨i, s, hs, his, hsi⟩, ⟨j, t, ht, hjt, htj⟩⟩
  have hmem : ∀ (M : Link S) (c : M.ends), M.endVec c ∈ M.directions (M.endPoint c) := fun M c => by
    simpa using hmemdir M c 1 one_pos
  have hltX : ∀ c d : X.ends, X.endPoint c = X.endPoint d →
      (L.endHeight (g (.inl c)) < L.endHeight (g (.inl d)) ↔ X.endHeight c < X.endHeight d) := by
    intro c d hp
    have hc := hgp (.inl c); have hd := hgp (.inl d)
    simp only [Sum.elim_inl] at hc hd
    rw [hover _ _ (hd.trans (hp.symm.trans hc.symm)), hd, ho,
      ← isOver_end_iff hp.symm one_pos one_pos, one_smul, one_smul]
    refine ⟨fun h => h.resolve_right ?_, .inl⟩
    rintro (h | h)
    · exact (hdis _).notMem_of_mem_left (hmem X d) (hdir Y _ _ _ h).1
    · exact (hdis _).notMem_of_mem_left (hp ▸ hmem X c) h.2
  have hltY : ∀ c d : Y.ends, Y.endPoint c = Y.endPoint d →
      (L.endHeight (g (.inr c)) < L.endHeight (g (.inr d)) ↔ Y.endHeight c < Y.endHeight d) := by
    intro c d hp
    have hc := hgp (.inr c); have hd := hgp (.inr d)
    simp only [Sum.elim_inr] at hc hd
    rw [hover _ _ (hd.trans (hp.symm.trans hc.symm)), hd, ho,
      ← isOver_end_iff hp.symm one_pos one_pos, one_smul, one_smul]
    refine ⟨?_, fun h => .inr (.inl h)⟩
    rintro (h | h | h)
    · exact ((hdis _).notMem_of_mem_right (hmem Y d) (hdir X _ _ _ h).1).elim
    · exact h
    · exact ((hdis _).notMem_of_mem_right (hmem Y d) h.1).elim
  have hcross : ∀ (c : X.ends) (d : Y.ends), X.endPoint c = Y.endPoint d →
      L.endHeight (g (.inr d)) < L.endHeight (g (.inl c)) := by
    intro c d hp
    have hc := hgp (.inl c); have hd := hgp (.inr d)
    simp only [Sum.elim_inl, Sum.elim_inr] at hc hd
    rw [hover _ _ (hc.trans (hp.trans hd.symm)), hc, ho]
    exact .inr (.inr ⟨hmem X c, hp ▸ hmem Y d⟩)
  -- count the pairs
  let P : X.ends ⊕ Y.ends → X.ends ⊕ Y.ends → Prop := fun c d =>
    c ≠ d ∧ L.endPoint (g c) = L.endPoint (g d) ∧ L.endHeight (g c) = L.endHeight (g d)
  have key : (L.endPairsWith fun a b => L.endHeight a = L.endHeight b).card =
      (X.endPairsWith fun a b => X.endHeight a = X.endHeight b).card +
        (Y.endPairsWith fun a b => Y.endHeight a = Y.endHeight b).card := by
    rw [← Finset.card_equiv (E.prodCongr E) (s := Finset.univ.filter fun p => P p.1 p.2)
      fun p => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, endPairsWith,
          Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, ne_eq, E.injective.eq_iff]
        rfl]
    unfold endPairsWith
    simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_sum_type]
    have h₁ : ∀ c d, ¬P (.inl c) (.inr d) := fun c d ⟨_, hp, he⟩ => by
      rw [hgp, hgp] at hp; exact (hcross c d hp).ne' he
    have h₂ : ∀ c d, ¬P (.inr d) (.inl c) := fun c d ⟨_, hp, he⟩ => by
      rw [hgp, hgp] at hp; exact (hcross c d hp.symm).ne he
    have h₃ : ∀ c d, P (.inl c) (.inl d) ↔
        c ≠ d ∧ X.endPoint c = X.endPoint d ∧ X.endHeight c = X.endHeight d := fun c d => by
      simp only [P, ne_eq, Sum.inl.injEq, hgp, Sum.elim_inl]
      refine and_congr_right fun _ => and_congr_right fun hp => ?_
      simp only [le_antisymm_iff, ← not_lt, hltX c d hp, hltX d c hp.symm]
    have h₄ : ∀ c d, P (.inr c) (.inr d) ↔
        c ≠ d ∧ Y.endPoint c = Y.endPoint d ∧ Y.endHeight c = Y.endHeight d := fun c d => by
      simp only [P, ne_eq, Sum.inr.injEq, hgp, Sum.elim_inr]
      refine and_congr_right fun _ => and_congr_right fun hp => ?_
      simp only [le_antisymm_iff, ← not_lt, hltY c d hp, hltY d c hp.symm]
    simp only [h₁, h₂, h₃, h₄, if_false, Finset.sum_const_zero, add_zero, zero_add]
  rw [Link.tieParity, Link.tieParity, Link.tieParity, key,
    card_endPairsWith hS fun a b h => h.symm, card_endPairsWith hS fun a b h => h.symm,
    ← mul_add, Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos,
    Nat.mul_div_cancel_left _ two_pos, Nat.cast_add]

end Link

namespace MullerAlgebra

open TrivSqZeroExt

/-- `1 + t ε` in the dual numbers modulo two. -/
def dualPower (t : ZMod 2) : DualNumber (ZMod 2) := inl 1 + inr t

lemma dualPower_zero : dualPower 0 = 1 := by simp [dualPower]

lemma dualPower_add (s t : ZMod 2) : dualPower (s + t) = dualPower s * dualPower t := by
  ext <;> simp [dualPower, add_comm]

/-- Where `v` is `1 + ε` modulo two and the marked points are on the boundary, the state sum times
`v` to the number of pairs of simultaneous ends is a character of the Muller algebra. -/
theorem exists_orderCharacter (hS : S.BoundaryMarked) (z : Bool → S.carrier → ZMod 2)
    {R : Type*} [CommRing R] (v : Rˣ) (χ : R →+* DualNumber (ZMod 2))
    (hv : χ v = dualPower 1) :
    ∃ ψ : MullerAlgebra S R v →+* DualNumber (ZMod 2), (∀ r, ψ (algebraMap R _ r) = χ r) ∧
      ∀ L, ψ (mk R v L) = inl (CurveDiagram.stateSum z L.toCurveDiagram) *
        dualPower L.tieParity := by
  let _ : Algebra R (DualNumber (ZMod 2)) := χ.toAlgebra
  have hsq : dualPower 1 * dualPower 1 = 1 := by
    rw [← dualPower_add, CharTwo.add_self_eq_zero, dualPower_zero]
  let u : (DualNumber (ZMod 2))ˣ := ⟨dualPower 1, dualPower 1, hsq, hsq⟩
  have hpow : ∀ n : ℤ, algebraMap R (DualNumber (ZMod 2)) ((v ^ n : Rˣ) : R) =
      dualPower (n : ZMod 2) := by
    intro n
    show χ _ = _
    rw [show χ ((v ^ n : Rˣ) : R) = ((u ^ n : _ˣ) : DualNumber (ZMod 2)) by
      rw [show u = Units.map (χ : R →* DualNumber (ZMod 2)) v from Units.ext hv.symm, ← map_zpow]
      rfl]
    induction n using Int.induction_on with
    | zero => simp [dualPower_zero]
    | succ k ih =>
      rw [zpow_add_one, Units.val_mul, ih, Int.cast_add, Int.cast_one, dualPower_add]
    | pred k ih =>
      rw [zpow_sub_one, Units.val_mul, ih, Int.cast_sub, Int.cast_one, CharTwo.sub_eq_add,
        dualPower_add]
      rfl
  let F : Link S → DualNumber (ZMod 2) := fun L =>
    inl (CurveDiagram.stateSum z L.toCurveDiagram) * dualPower L.tieParity
  let g : FreeAlgebra R (Link S) →ₐ[R] DualNumber (ZMod 2) := FreeAlgebra.lift R F
  have hr : ∀ a b, mullerRelation S R v a b → g a = g b := by
    rintro a b (⟨L, L', h, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨X, Y, L, h, rfl, rfl⟩ |
      ⟨L, L', h, rfl, rfl⟩ | ⟨L, LA, LB, ⟨φ, h, -, hov⟩, rfl, rfl⟩ | ⟨L, L', h, rfl, rfl⟩ |
      ⟨L, h, rfl, rfl⟩) <;>
      simp only [g, F, map_mul, map_add, map_one, map_zero, FreeAlgebra.lift_ι_apply,
        Algebra.smul_def, AlgHom.commutes]
    · rw [h.stateSum_eq z, h.tieParity_eq]
    · have he : (Link.empty S).tieParity = 0 := by
        have : (Link.empty S).endPairsWith (fun a b =>
            (Link.empty S).endHeight a = (Link.empty S).endHeight b) = ∅ :=
          Finset.eq_empty_of_forall_notMem fun p _ => p.1.1.1.elim0
        simp [Link.tieParity, this]
      rw [he, dualPower_zero, mul_one, CurveDiagram.stateSum_eq_prod,
        Finset.prod_eq_one fun i _ => i.elim0, inl_one]
    · rw [h.tieParity hS, dualPower_add, h.1.stateSum z, inl_mul]
      ring
    · obtain ⟨E, hE⟩ := CurveDiagram.exists_endEquiv (D := L.toCurveDiagram)
        (D' := L'.toCurveDiagram) isClosed_empty (fun _ _ => id) (by rw [h.1])
      have hsum : (L.endpointTwist : ZMod 2) + L.tieParity =
          (L'.endpointTwist : ZMod 2) + L'.tieParity := by
        rw [Link.twist_add_tieParity hS, Link.twist_add_tieParity hS,
          Link.card_endPairsWith_of_equiv E (P := fun _ _ => True) (P' := fun _ _ => True)
            (fun a => (hE a).1) fun _ _ _ => Iff.rfl]
      rw [hpow, CurveDiagram.stateSum_eq_of_image_eq z h.1,
        show L.tieParity = ((L.endpointTwist - L'.endpointTwist : ℤ) : ZMod 2) + L'.tieParity by
          push_cast
          revert hsum
          generalize (L.endpointTwist : ZMod 2) = a, (L'.endpointTwist : ZMod 2) = c,
            L.tieParity = b, L'.tieParity = d
          revert a b c d
          decide,
        dualPower_add]
      ring
    · obtain ⟨W, hW, hsub, hWm⟩ := h.1.exists_isClosed
      have hmk : ∀ x ∈ S.marked, x ∉ φ '' modelSquare := fun x hx hx' => hWm x hx (hsub hx')
      have hA := Link.tieParity_eq_of_isOver (L := L) (L' := LA) hW hWm (by
        ext x
        have := Set.ext_iff.1 h.2.2.2.2.1 x
        simp only [Set.mem_sdiff] at this ⊢
        exact ⟨fun hx => ⟨(this.1 ⟨hx.1, fun h' => hx.2 (hsub h')⟩).1, hx.2⟩,
          fun hx => ⟨(this.2 ⟨hx.1, fun h' => hx.2 (hsub h')⟩).1, hx.2⟩⟩)
        fun x hx => (hov x (hmk x hx)).1
      have hB := Link.tieParity_eq_of_isOver (L := L) (L' := LB) hW hWm (by
        ext x
        have := Set.ext_iff.1 h.2.2.2.2.2 x
        simp only [Set.mem_sdiff] at this ⊢
        exact ⟨fun hx => ⟨(this.1 ⟨hx.1, fun h' => hx.2 (hsub h')⟩).1, hx.2⟩,
          fun hx => ⟨(this.2 ⟨hx.1, fun h' => hx.2 (hsub h')⟩).1, hx.2⟩⟩)
        fun x hx => (hov x (hmk x hx)).2
      rw [h.stateSum z, hA, hB, hpow, hpow, inl_add, add_mul]
      simp [dualPower_zero, show (2 : ZMod 2) = 0 from rfl]
    · rw [map_sub, map_neg, hpow, hpow]
      have h2 : (-1 - 1 : DualNumber (ZMod 2)) = 0 := by ext <;> simp
      obtain ⟨i, hi⟩ := h.1.exists_loop
      simp [dualPower_zero, show (4 : ZMod 2) = 0 from rfl, h2,
        CurveDiagram.stateSum_eq_zero_of_loop z hi]
    · rw [h.stateSum_eq_zero z, inl_zero, zero_mul]
  refine ⟨(RingQuot.liftAlgHom R ⟨g, fun a b h => hr a b h⟩).toRingHom, fun r => ?_, fun L => ?_⟩
  · exact AlgHom.commutes (RingQuot.liftAlgHom R ⟨g, fun a b h => hr a b h⟩) r
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

end MullerAlgebra

end Canon.MarkedSurface
