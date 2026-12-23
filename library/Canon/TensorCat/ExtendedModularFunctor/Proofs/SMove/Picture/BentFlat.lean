/-
Flattening the square of a bent coupon.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal
import Canon.Lemmas.RibbonGraph.EvalLaws.Prolongation
import Canon.Lemmas.RibbonGraph.PlanarDrawing
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.BentCoupon

/-!
# Bent coupons with level bases

The square of a bent coupon is shrunk towards its middle column until it is to the right of the
turn, and then flattened to level bases, while the framings turn to the viewer.  The value stays.

## Main definitions

* `BordismPresentation.ModularFunctor.flatCurves`: the drawing after the two moves.

## Main results

* `BordismPresentation.ModularFunctor.IsBentCoupon.exists_flatCurves`: it has the same value.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The parameters of a square squeezed by `d` towards its middle column. -/
def shrinkAcross (d : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (1 / 2 + d * (q.1 - 1 / 2), q.2)

/-- A square in the plane of the centres shrunk by `d` and flattened by `v`. -/
def flatSquare (κ : ℝ × ℝ → ℝ × ℝ × ℝ) (d v : ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, (κ (shrinkAcross d q)).2.1, flatHeight κ v (shrinkAcross d q))

/-- The drawing of a diagram in the plane of the centres with squares shrunk by `d` and level
bases at the heights of the middles of their bases. -/
def flatCurves (D : Diagram A B) (d : ℝ) : PlanarCurves D.graph where
  curve r s := (D.strand r s).2
  across c q := (D.plaque c (shrinkAcross d q)).2.1
  low c := (D.plaque c (1 / 2, 0)).2.2
  high c := (D.plaque c (1 / 2, 1)).2.2 - (D.plaque c (1 / 2, 0)).2.2

theorem shrinkAcross_mem {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    shrinkAcross d q ∈ unitSquare := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hq
  refine ⟨⟨?_, ?_⟩, h3⟩ <;> simp only [shrinkAcross] <;>
    nlinarith [mul_nonneg hd.1 h1, mul_nonneg hd.1 (sub_nonneg.2 h2), hd.1, hd.2]

theorem shrinkAcross_half (d t : ℝ) : shrinkAcross d (1 / 2, t) = (1 / 2, t) := by
  simp [shrinkAcross]

/-- The derivative of a flattened square. -/
theorem fderiv_flatSquare {κ : ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : ContDiff ℝ ∞ κ) (d v : ℝ)
    (q w : ℝ × ℝ) :
    fderiv ℝ (flatSquare κ d v) q w =
      (0, d * w.1 * (fderiv ℝ κ (shrinkAcross d q) (1, 0)).2.1 +
          w.2 * (fderiv ℝ κ (shrinkAcross d q) (0, 1)).2.1,
        d * w.1 * ((1 - v) * (fderiv ℝ κ (shrinkAcross d q) (1, 0)).2.2) +
          w.2 * ((1 - v) * (fderiv ℝ κ (shrinkAcross d q) (0, 1)).2.2 +
            v * ((κ (1 / 2, 1)).2.2 - (κ (1 / 2, 0)).2.2))) := by
  have hsh : HasFDerivAt (shrinkAcross d)
      ((d • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    (((hasFDerivAt_fst.sub_const (1 / 2)).const_mul d).const_add (1 / 2)).prodMk hasFDerivAt_snd
  have hg := ((hκ.differentiable (by simp)) (shrinkAcross d q)).hasFDerivAt.comp q hsh
  have hy := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp q hg
  have hz := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp q hg
  have hb : HasFDerivAt (fun q : ℝ × ℝ => (shrinkAcross d q).2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd
  have h : HasFDerivAt (flatSquare κ d v) _ q := (hasFDerivAt_const (1 / 2 : ℝ) q).prodMk
    (hy.prodMk ((hz.const_mul (1 - v)).add (((hb.const_mul
      ((κ (1 / 2, 1)).2.2 - (κ (1 / 2, 0)).2.2)).const_add (κ (1 / 2, 0)).2.2).const_mul v)))
  rw [h.fderiv]
  have e : ((d * w.1, w.2) : ℝ × ℝ) =
      (d * w.1) • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by simp
  simp only [ContinuousLinearMap.prod_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', zero_apply, smul_eq_mul]
  rw [e, map_add, map_smul, map_smul]
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ring

/-- A value near the end `level (!top)` not below its neighbours gives a sign of the
derivative. -/
theorem outward_mul_deriv_nonpos {top : Bool} {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivAt f f' (level (!top)))
    (h : ∀ᶠ s in 𝓝[Icc 0 1] (level (!top)), f s ≤ f (level (!top))) :
    outward top * f' ≤ 0 := by
  cases top <;> simp only [level, outward, Bool.not_true, Bool.not_false, if_true, if_false,
    Bool.false_eq_true] at hf h ⊢
  · have h' : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 ≤ slope f 1 s := by
      filter_upwards [nhdsWithin_le_iff.2 (Icc_mem_nhdsLT zero_lt_one) h,
        self_mem_nhdsWithin] with s h1 (h2 : s < 1)
      rw [slope_def_field]
      exact div_nonneg_of_nonpos (sub_nonpos.2 h1) (by linarith)
    linarith [ge_of_tendsto (hf.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _)) h']
  · have h' : ∀ᶠ s in 𝓝[>] (0 : ℝ), slope f 0 s ≤ 0 := by
      filter_upwards [nhdsWithin_le_iff.2 (Icc_mem_nhdsGT zero_lt_one) h,
        self_mem_nhdsWithin] with s h1 (h2 : 0 < s)
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h1) (by linarith)
    linarith [le_of_tendsto (hf.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _)) h']

namespace IsBentCoupon

variable {D : Diagram A B} {top : Bool} {c : Fin D.graph.coupons}
  {r₀ r₁ : Fin D.graph.ribbons} {μ : ℝ} (h : IsBentCoupon D top c r₀ r₁ μ)

include h

/-- The determinant of a flattened square is positive. -/
theorem flat_det_pos {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    0 < (1 - v) * (fderiv ℝ (D.plaque c) p (0, 1)).2.2 +
        v * ((D.plaque c (1 / 2, 1)).2.2 - (D.plaque c (1 / 2, 0)).2.2) ∧
      0 < (fderiv ℝ (D.plaque c) p (1, 0)).2.1 * ((1 - v) * (fderiv ℝ (D.plaque c) p (0, 1)).2.2 +
          v * ((D.plaque c (1 / 2, 1)).2.2 - (D.plaque c (1 / 2, 0)).2.2)) -
        (1 - v) * (fderiv ℝ (D.plaque c) p (1, 0)).2.2 *
          (fderiv ℝ (D.plaque c) p (0, 1)).2.1 := by
  obtain ⟨hx, hy, hz⟩ := h.square p hp
  have hup := D.plaque_upward c p hp
  have hΔ : flatHeight (D.plaque c) 0 (1 / 2, 0) < flatHeight (D.plaque c) 0 (1 / 2, 1) :=
    flatHeight_lt D (left_mem_Icc.2 zero_le_one) ⟨by norm_num, by norm_num⟩
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  simp only [flatHeight, sub_zero, one_mul, zero_mul, add_zero] at hΔ
  set Tb := (fderiv ℝ (D.plaque c) p (0, 1)).2.2
  set Ta := (fderiv ℝ (D.plaque c) p (1, 0)).2.2
  set Yb := (fderiv ℝ (D.plaque c) p (0, 1)).2.1
  have hH : 0 < (1 - v) * Tb + v * ((D.plaque c (1 / 2, 1)).2.2 - (D.plaque c (1 / 2, 0)).2.2) := by
    rcases hv.1.eq_or_lt with h0 | h0
    · subst h0
      simpa using hup
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hv.2) hup.le)
        (mul_pos h0 (sub_pos.2 hΔ))
  refine ⟨hH, ?_⟩
  have hTY : Ta * Yb ≤ 0 := by
    cases top <;> simp only [outward, if_true, if_false, Bool.false_eq_true] at hy hz <;>
      nlinarith
  nlinarith [mul_pos hx hH, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hv.2) hTY]

/-- The velocity at the coupon of either ribbon leaves its base, also after flattening. -/
theorem leg_velocity {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    0 < (fderiv ℝ (D.plaque c) (1 / 2, level (!top)) (1, 0)).2.1 *
          -(deriv (D.strand r₀) (level (!top))).2.2 +
        (1 - v) * (fderiv ℝ (D.plaque c) (1 / 2, level (!top)) (1, 0)).2.2 *
          (deriv (D.strand r₀) (level (!top))).2.1 ∧
      0 < (fderiv ℝ (D.plaque c) (1 / 2, level top) (1, 0)).2.1 *
          (deriv (D.strand r₁) (level (!top))).2.2 -
        (1 - v) * (fderiv ℝ (D.plaque c) (1 / 2, level top) (1, 0)).2.2 *
          (deriv (D.strand r₁) (level (!top))).2.1 := by
  have hd := fun r => (hasDerivAt_coords
    ((D.strand_contDiff r).differentiable (by simp) (level (!top))).hasDerivAt).1
  obtain ⟨h0, h1⟩ := h.turn_mem
  have e₀ := outward_mul_deriv_nonpos (hd r₀) (by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.eventually_lt
        continuousAt_const (show outward top * (level (!top) - μ) < 0 by
          cases top <;> simp [outward, level] <;> linarith))] with s hs hs'
    exact h.before₀ s hs hs'.le)
  have e₁ := outward_mul_deriv_nonpos (hd r₁).neg (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact neg_le_neg (h.after₁ s hs))
  obtain ⟨x₀, -, z₀⟩ := h.square (1 / 2, level (!top))
    (middle_mem_unitSquare (level_mem_Icc _))
  obtain ⟨x₁, -, z₁⟩ := h.square (1 / 2, level top) (middle_mem_unitSquare (level_mem_Icc _))
  have t₀ := h.turns _ (level_mem_Icc (!top)) (h.turn_ne _)
  have t₁ := h.rises₁ _ (level_mem_Icc (!top))
  have hT₀ : (deriv (D.strand r₀) (level (!top))).2.2 < 0 := by
    cases top <;> simp only [outward, level, Bool.not_true, Bool.not_false, if_true, if_false,
      Bool.false_eq_true] at t₀ ⊢ <;> exact neg_of_mul_pos_right t₀ (by linarith)
  have p₀ : 0 ≤ (fderiv ℝ (D.plaque c) (1 / 2, level (!top)) (1, 0)).2.2 *
      (deriv (D.strand r₀) (level (!top))).2.1 := by
    cases top <;> simp only [outward, if_true, if_false, Bool.false_eq_true] at z₀ e₀ <;> nlinarith
  have p₁ : (fderiv ℝ (D.plaque c) (1 / 2, level top) (1, 0)).2.2 *
      (deriv (D.strand r₁) (level (!top))).2.1 ≤ 0 := by
    cases top <;> simp only [outward, if_true, if_false, Bool.false_eq_true] at z₁ e₁ <;> nlinarith
  constructor
  · nlinarith [mul_pos x₀ (neg_pos.2 hT₀), mul_nonneg (sub_nonneg.2 hv.2) p₀]
  · nlinarith [mul_pos x₁ t₁, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hv.2) p₁]

/-- **One diagram of the flattening.** -/
theorem exists_flat_diagram (hA : A.IsCentred) (hB : B.IsCentred) {d v u : ℝ}
    (hd : d ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (hside : v = 0 ∨ ∀ q ∈ unitSquare,
      (D.strand r₀ μ).2.1 < (D.plaque c (shrinkAcross d q)).2.1) :
    ∃ S : Diagram A B, S.shape = Shape.mk D.graph D.colouring
      (fun r s => (1 / 2, (D.strand r s).2))
      (fun r s => (1 - u) • D.framing r s + u • ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
      (fun c' q => flatSquare (D.plaque c') d v q) := by
  have hd' : d ∈ Icc (0 : ℝ) 1 := ⟨hd.1.le, hd.2⟩
  have hfd := fderiv_flatSquare (D.plaque_contDiff c) d v
  have hpos : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      0 < ((1 - u) • D.framing r s + u • ((1 : ℝ), (0 : ℝ), (0 : ℝ))).1 := by
    intro r s hs
    have hf := h.framed r s hs
    simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, mul_one]
    rcases hu.1.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · nlinarith [hu.2]
  have hstrand : ∀ r s, deriv (fun s => ((1 / 2 : ℝ), (D.strand r s).2)) s =
      (0, (deriv (D.strand r) s).2) := fun r s =>
    ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk (hasFDerivAt_snd.comp_hasDerivAt s
      ((D.strand_contDiff r).differentiable (by simp) s).hasDerivAt)).deriv
  refine ⟨{
    graph := D.graph
    colouring := D.colouring
    strand := fun r s => (1 / 2, (D.strand r s).2)
    framing := fun r s => (1 - u) • D.framing r s + u • ((1 : ℝ), (0 : ℝ), (0 : ℝ))
    plaque := fun c' q => flatSquare (D.plaque c') d v q
    boundary_covered := fun t a ha => ?_
    plaque_upward := fun c' q hq => ?_
    strand_contDiff := fun r => contDiff_const.prodMk (D.strand_contDiff r).snd
    framing_contDiff := fun r => ((D.framing_contDiff r).const_smul (1 - u)).add
      (contDiff_const (c := u • ((1 : ℝ), (0 : ℝ), (0 : ℝ))))
    plaque_contDiff := fun c' => ?_
    framing_independent := fun r s hs => ?_
    plaque_immersion := fun c' q hq => ?_
    annular_periodic := fun r hr => by simp [h.annular r] at hr
    strand_injective := fun r r' s s' hs hs' e => ?_
    plaque_injective := fun c' c'' q q' hq hq' e => ?_
    strand_plaque := fun r c' s q hs hq e => ?_
    legs_attached := fun c' t => ?_
    strand_mem_openCube := fun r s hs hf => ?_
    plaque_mem_openCube := fun c' q hq => ?_
    free_end := fun b hb => ?_ }, rfl⟩
  · obtain ⟨b, hb, e⟩ := D.boundary_covered t a ha
    refine ⟨b, hb, ?_⟩
    show ((1 / 2 : ℝ), (D.strand b.1 (level b.2)).2) = _
    rw [← e, ← h.strand_centred b.1 _ (level_mem_Icc b.2)]
  · obtain rfl := h.coupon_eq c'
    rw [hfd]
    simpa using (h.flat_det_pos hv (shrinkAcross_mem hd' hq)).1
  · have hs : ContDiff ℝ ∞ (fun q => D.plaque c' (shrinkAcross d q)) :=
      (D.plaque_contDiff c').comp ((contDiff_const.add (contDiff_const.mul
        (contDiff_fst.sub contDiff_const))).prodMk contDiff_snd)
    exact contDiff_const.prodMk (hs.snd.fst.prodMk ((contDiff_const.mul hs.snd.snd).add
      (contDiff_const.mul (contDiff_const.add (contDiff_const.mul contDiff_snd)))))
  · have hne : (deriv (D.strand r) s).2 ≠ 0 := fun e0 => by
      rcases h.ribbon_eq r with rfl | rfl
      · rcases eq_or_ne s μ with rfl | hs'
        · simpa [congrArg Prod.fst e0] using h.across_turn
        · simpa [congrArg Prod.snd e0] using h.turns s hs hs'
      · simpa [congrArg Prod.snd e0] using h.rises₁ s hs
    rw [LinearIndependent.pair_iff]
    intro a b hab
    rw [hstrand] at hab
    have h1 := congrArg Prod.fst hab
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, zero_add, Prod.fst_zero] at h1
    obtain rfl : b = 0 := (mul_eq_zero.1 h1).resolve_right (hpos r s hs).ne'
    rw [zero_smul, add_zero] at hab
    exact ⟨(smul_eq_zero.1 hab).resolve_right fun e0 => hne (Prod.mk.inj e0).2, rfl⟩
  · obtain rfl := h.coupon_eq c'
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    rw [hfd] at hw
    obtain ⟨-, hw2, hw3⟩ := by simpa only [Prod.mk_eq_zero] using hw
    obtain ⟨hH, hdet⟩ := h.flat_det_pos hv (shrinkAcross_mem hd' hq)
    have hw1 : d * w.1 = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right hdet.ne'
      linear_combination ((1 - v) * (fderiv ℝ (D.plaque c') (shrinkAcross d q) (0, 1)).2.2 +
        v * ((D.plaque c' (1 / 2, 1)).2.2 - (D.plaque c' (1 / 2, 0)).2.2)) * hw2 -
        (fderiv ℝ (D.plaque c') (shrinkAcross d q) (0, 1)).2.1 * hw3
    refine Prod.ext ((mul_eq_zero.1 hw1).resolve_left hd.1.ne') ?_
    rw [hw1, zero_mul, zero_add] at hw3
    exact (mul_eq_zero.1 hw3).resolve_right hH.ne'
  · refine D.strand_injective r r' s s' hs hs' (Prod.ext ?_ (Prod.mk.inj e).2)
    rw [h.strand_centred r s hs, h.strand_centred r' s' hs']
  · obtain rfl := h.coupon_eq c'
    obtain rfl := h.coupon_eq c''
    refine ⟨rfl, ?_⟩
    have e' := h.flat_injOn hv (shrinkAcross_mem hd' hq) (shrinkAcross_mem hd' hq')
      (Prod.mk.inj e).2
    obtain ⟨e1, e2⟩ := Prod.mk.inj e'
    exact Prod.ext (by simpa [hd.1.ne'] using e1) e2
  · obtain rfl := h.coupon_eq c'
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Prod.mk.inj e).2
    have hp := shrinkAcross_mem hd' hq
    rcases hside with h0 | hside
    · refine D.strand_plaque r c' s (shrinkAcross d q) hs hp (Prod.ext ?_ (Prod.ext e1 ?_))
      · rw [h.strand_centred r s hs, h.plaque_centred _ hp]
      · simpa [flatHeight, h0] using e2
    · exact h.eq_base_of_flatHeight (p := shrinkAcross d q) hv hs hp (hside q hq) e1 e2
  · obtain rfl := h.coupon_eq c'
    have key : ∀ (t' : Bool) (r : Fin D.graph.ribbons),
        D.strand r (level (!top)) = D.plaque c' (1 / 2, level t') →
        0 < outward t' * outward top * ((fderiv ℝ (D.plaque c') (1 / 2, level t') (1, 0)).2.1 *
            (deriv (D.strand r) (level (!top))).2.2 -
          (1 - v) * (fderiv ℝ (D.plaque c') (1 / 2, level t') (1, 0)).2.2 *
            (deriv (D.strand r) (level (!top))).2.1) →
        IsLegAt (fun s => ((1 / 2 : ℝ), (D.strand r s).2))
          (fun s => (1 - u) • D.framing r s + u • ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
          (flatSquare (D.plaque c') d v) (!top) t' (1 / 2) := by
      intro t' r hatt hout
      have hp := middle_mem_unitSquare (level_mem_Icc t')
      obtain ⟨hH, hdet⟩ := h.flat_det_pos hv hp
      refine ⟨Prod.ext rfl ?_, ?_, ?_⟩
      · show (D.strand r (level (!top))).2 = _
        rw [hatt]
        simp only [flatSquare, shrinkAcross_half, flatHeight_base]
      · rw [hstrand, hfd, hfd]
        simp only [shrinkAcross_half, mul_one, mul_zero, one_mul, zero_mul, zero_add, add_zero]
        set X := (fderiv ℝ (D.plaque c') (1 / 2, level t') (1, 0)).2.1
        set Y := (fderiv ℝ (D.plaque c') (1 / 2, level t') (0, 1)).2.1
        set Z := (1 - v) * (fderiv ℝ (D.plaque c') (1 / 2, level t') (1, 0)).2.2
        set W := (1 - v) * (fderiv ℝ (D.plaque c') (1 / 2, level t') (0, 1)).2.2 +
          v * ((D.plaque c' (1 / 2, 1)).2.2 - (D.plaque c' (1 / 2, 0)).2.2)
        set p := deriv (D.strand r) (level (!top))
        refine ⟨-outward (!top) * (p.2.1 * W - p.2.2 * Y) / (d * (X * W - Z * Y)),
          outward t' * outward top * (X * p.2.2 - Z * p.2.1) / (X * W - Z * Y),
          div_pos hout hdet, ?_⟩
        have hsq : ∀ e : Bool, outward e * outward e = 1 := fun e => by cases e <;> simp [outward]
        have ho : -outward (!top) = outward top := by cases top <;> simp [outward]
        have hd0 := hd.1.ne'
        have hdet0 := hdet.ne'
        rw [ho]
        have hb : outward t' * outward top * (X * p.2.2 - Z * p.2.1) / (X * W - Z * Y) *
            outward t' = outward top * (X * p.2.2 - Z * p.2.1) / (X * W - Z * Y) := by
          rw [div_mul_eq_mul_div]
          congr 1
          linear_combination (outward top * (X * p.2.2 - Z * p.2.1)) * hsq t'
        rw [hb]
        refine Prod.ext (by simp) (Prod.ext ?_ ?_) <;>
          simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] <;>
          generalize hD : X * W - Z * Y = D₀ at hdet0 ⊢ <;>
          field_simp <;> subst hD <;> ring
      · rw [hfd, hfd]
        simp only [shrinkAcross_half, det3, mul_one, mul_zero, one_mul, zero_mul, zero_add,
          add_zero, zero_sub]
        nlinarith [mul_pos (mul_pos hd.1 hdet) (hpos r _ (level_mem_Icc (!top)))]
    obtain ⟨hl₀, hl₁⟩ := h.leg_velocity hv
    refine ⟨[1 / 2], List.sortedLT_iff_pairwise.2 (List.pairwise_singleton _ _),
      fun x hx => by rw [List.mem_singleton.1 hx]; norm_num, ?_⟩
    rcases (show t = top ∨ t = !top by cases t <;> cases top <;> simp) with rfl | rfl
    · rw [h.legs₁]
      refine List.Forall₂.cons (key _ r₁ h.attached₁ ?_) List.Forall₂.nil
      rw [show outward t * outward t = 1 by cases t <;> simp [outward], one_mul]
      exact hl₁
    · rw [h.legs₀]
      refine List.Forall₂.cons (key _ r₀ h.attached₀ ?_) List.Forall₂.nil
      rw [show outward (!top) * outward top = -1 by cases top <;> simp [outward]]
      linarith
  · obtain ⟨⟨-, h2⟩, h3⟩ := D.strand_mem_openCube r s hs hf
    exact ⟨⟨⟨by norm_num, by norm_num⟩, h2⟩, h3⟩
  · obtain rfl := h.coupon_eq c'
    obtain ⟨⟨-, h2⟩, h3⟩ := D.plaque_mem_openCube c' _ (shrinkAcross_mem hd' hq)
    have hT0 := (D.plaque_mem_openCube c' _ (middle_mem_unitSquare (left_mem_Icc.2 zero_le_one))).2
    have hT1 := (D.plaque_mem_openCube c' _ (middle_mem_unitSquare (right_mem_Icc.2 zero_le_one))).2
    refine ⟨⟨(by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1), h2⟩, ?_⟩
    set T := (D.plaque c' (shrinkAcross d q)).2.2
    have hb := hq.2
    show (1 - v) * T + v * _ ∈ Ioo (0 : ℝ) 1
    have hmid : (D.plaque c' (1 / 2, 0)).2.2 + ((D.plaque c' (1 / 2, 1)).2.2 -
        (D.plaque c' (1 / 2, 0)).2.2) * q.2 ∈ Ioo (0 : ℝ) 1 := by
      constructor <;> nlinarith [mul_nonneg hb.1 hT1.1.le, mul_nonneg (sub_nonneg.2 hb.2) hT0.1.le,
        mul_nonneg hb.1 (sub_pos.2 hT1.2).le, mul_nonneg (sub_nonneg.2 hb.2) (sub_pos.2 hT0.2).le,
        hT0.1, hT0.2, hT1.1, hT1.2]
    exact (convex_Ioo (0 : ℝ) 1) h3 hmid (sub_nonneg.2 hv.2) hv.1 (by ring)
  · obtain ⟨t, a, ha, hc, hdir, h1, h2, h3⟩ := D.free_end b hb
    have hv' : a.2.1 = (1, 0) := by
      cases t
      exacts [(hA a ha).2, (hB a ha).2]
    have hx : a.1.1 = 1 / 2 := by
      cases t
      exacts [(hA a ha).1, (hB a ha).1]
    have hone : D.framing b.1 (level b.2) = (1, 0, 0) := by rw [h2, hv']
    refine ⟨t, a, ha, hc, hdir, ?_, ?_, ?_⟩
    · show ((1 / 2 : ℝ), (D.strand b.1 (level b.2)).2) = _
      rw [h1, hx]
    · show (1 - u) • D.framing b.1 (level b.2) + _ = _
      rw [hone, hv', ← add_smul, sub_add_cancel, one_smul]
    · filter_upwards [h3] with s e
      refine ⟨hx.symm, e.2.1, ?_⟩
      show (1 - u) • D.framing b.1 s + _ = (1 - u) • D.framing b.1 (level b.2) + _
      rw [e.2.2]

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **A bent coupon may be drawn with level bases.**  The drawing has the value of the diagram,
and its squares are to the right of the turn. -/
theorem exists_flatCurves (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ d ∈ Ioc (0 : ℝ) 1,
      (∀ q ∈ unitSquare, (D.strand r₀ μ).2.1 < (D.plaque c (shrinkAcross d q)).2.1) ∧
      ∃ E : Diagram A B, E.shape = (flatCurves D d).shape D.colouring ∧
        E.presentedVal hθ hA hB = D.presentedVal hθ hA hB := by
  have hY : Continuous fun z : ℝ × ℝ × ℝ => (D.plaque c (shrinkAcross z.1 z.2)).2.1 :=
    (D.plaque_contDiff c).continuous.snd.fst.comp (by unfold shrinkAcross; fun_prop)
  have hev : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ q ∈ unitSquare,
      (D.strand r₀ μ).2.1 < (D.plaque c (shrinkAcross d q)).2.1 :=
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q hq =>
      hY.continuousAt.eventually_const_lt (by simpa [shrinkAcross] using h.turn_lt_column hq.2)
  obtain ⟨d, ⟨hd, hd1⟩, hd0 : 0 < d⟩ :=
    (((hev.and (eventually_le_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨d, ⟨hd0, hd1⟩, hd, ?_⟩
  set a : ℝ → ℝ := smoothStep 0 (1 / 2)
  set b : ℝ → ℝ := smoothStep (1 / 2) 1
  have ha : ∀ t, a t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  have hb : ∀ t, b t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  have hac : ContDiff ℝ ∞ a := contDiff_smoothStep _ _
  have hbc : ContDiff ℝ ∞ b := contDiff_smoothStep _ _
  let F : Diagram.Family A B univ :=
    { graph := D.graph
      colouring := D.colouring
      strand := fun r z => (1 / 2, (D.strand r z.2).2)
      framing := fun r z => (1 - a z.1) • D.framing r z.2 + a z.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ))
      plaque := fun c z => flatSquare (D.plaque c) (1 - a z.1 * (1 - d)) (b z.1) z.2
      strand_contDiffOn := fun r =>
        (contDiff_const.prodMk ((D.strand_contDiff r).comp contDiff_snd).snd).contDiffOn
      framing_contDiffOn := fun r => (((contDiff_const.sub (hac.comp contDiff_fst)).smul
        ((D.framing_contDiff r).comp contDiff_snd)).add
          ((hac.comp contDiff_fst).smul contDiff_const)).contDiffOn
      plaque_contDiffOn := fun c => by
        have hb' : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => b z.1 := hbc.comp contDiff_fst
        have hsh : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ =>
            D.plaque c (shrinkAcross (1 - a z.1 * (1 - d)) z.2) :=
          (D.plaque_contDiff c).comp ((contDiff_const.add ((contDiff_const.sub
            ((hac.comp contDiff_fst).mul contDiff_const)).mul (contDiff_snd.fst.sub
              contDiff_const))).prodMk contDiff_snd.snd)
        exact (contDiff_const.prodMk (hsh.snd.fst.prodMk (((contDiff_const.sub hb').mul
          hsh.snd.snd).add (hb'.mul (contDiff_const.add
            (contDiff_const.mul contDiff_snd.snd)))))).contDiffOn
      exists_diagram := fun t _ => by
        have hdt : 1 - a t * (1 - d) ∈ Ioc (0 : ℝ) 1 := by
          constructor <;> nlinarith [(ha t).1, (ha t).2]
        refine h.exists_flat_diagram hA hB hdt (hb t) (ha t) ?_
        rcases le_or_gt t (1 / 2) with ht | ht
        · exact Or.inl (smoothStep_of_le (by norm_num) ht)
        · refine Or.inr ?_
          rw [show a t = 1 from smoothStep_of_ge (by norm_num) ht.le, one_mul, sub_sub_cancel]
          exact hd }
  let P : D.Prolongation :=
    { strand := fun r s => (1 / 2, (D.strand r s).2)
      framing := D.framing
      plaque := fun c q => (1 / 2, (D.plaque c q).2)
      strand_contDiff := fun r => contDiff_const.prodMk (D.strand_contDiff r).snd
      framing_contDiff := D.framing_contDiff
      plaque_contDiff := fun c => contDiff_const.prodMk (D.plaque_contDiff c).snd
      strand_eq := fun r s hs => Prod.ext (h.strand_centred r s hs).symm rfl
      framing_eq := fun _ _ _ => rfl
      plaque_eq := fun c' q hq => by
        rw [h.coupon_eq c']
        exact Prod.ext (h.plaque_centred q hq).symm rfl
      periodic := fun r hr => by simp [h.annular r] at hr }
  have ha0 : a 0 = 0 := smoothStep_of_le (by norm_num) le_rfl
  have hb0 : b 0 = 0 := smoothStep_of_le (by norm_num) (by norm_num)
  have ha1 : a 1 = 1 := smoothStep_of_ge (by norm_num) (by norm_num)
  have hb1 : b 1 = 1 := smoothStep_of_ge (by norm_num) le_rfl
  have e0 : P.diagram = F.diagram 0 (mem_univ _) := F.eq_diagram _ (by
    simp [F, P, Diagram.Family.shapeAt, Diagram.shape, Diagram.Prolongation.diagram, ha0, hb0,
      flatSquare, flatHeight, shrinkAcross, Prod.mk_zero_zero])
  obtain ⟨E, hE⟩ := F.exists_diagram 1 (mem_univ _)
  refine ⟨E, hE.trans ?_, ?_⟩
  · simp [F, ha1, hb1, PlanarCurves.shape, PlanarCurves.square, flatCurves, flatSquare,
      flatHeight, shrinkAcross, Prod.mk_zero_zero]
  · rw [F.eq_diagram (D := E) (mem_univ _) hE,
      ← Diagram.Family.presentedVal_eq hθ hA hB univ F isOpen_univ ordConnected_univ h.annular 0 1
        (mem_univ _) (mem_univ _), ← e0]
    exact Diagram.presentedVal_eq_of_figure_eq hθ hA hB P.figure_diagram

end IsBentCoupon

end BordismPresentation.ModularFunctor

end
