import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SmoothingSystem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The ends of the pieces of a smoothing

At an end of an axis segment both the outer interval and the path of the shape are read off the
strand at the parameter `a ± coreWidth ρ`; at a base both outer intervals are read off the curve
there. So the pieces move smoothly and mated ends are joined by changes of parameter that do not
depend on the time.

## Main results

* `Canon.MarkedSurface.FrameCut.exists_germ_pieces`;
* `Canon.MarkedSurface.FrameCut.contMDiffOn_pieces`,
  `Canon.MarkedSurface.FrameCut.smooth_end_pieces`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

namespace PieceFamily

variable {ι : Type} {n : ℕ} {F : PieceFamily S ι} {Φ : Fin n → ℝ → ℝ → S.carrier} {e : ι × Bool}
  {i : Fin n} {c : ℝ → ℝ} {v : ℝ} {σ : Bool}

/-- A path that near an end is a curve read through a smooth parameter is smooth there. -/
lemma IsAnchored.smooth_end (h : F.IsAnchored Φ e i c v σ) (hc : ContDiff ℝ ∞ c) {A : Bool}
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun z : ℝ × ℝ => Φ i z.1 z.2)
      (univ ×ˢ paramDomain A))
    (hin : ∀ s, c s + v ∈ innerDomain A) (s₀ : ℝ) :
    ∀ᶠ z in 𝓝 (s₀, endParam e.2), ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
      (fun y : ℝ × ℝ => F.path y.1 e.1 y.2) z := by
  obtain ⟨g, -, hg, hgv, -, -, -, -, -, hev⟩ := h
  have hg2 := (continuous_snd.tendsto (s₀, endParam e.2)).eventually hg
  have hcont : ContinuousAt (fun z : ℝ × ℝ => c z.1 + g z.2) (s₀, endParam e.2) :=
    (hc.continuous.continuousAt.comp' continuousAt_fst).add
      (hg.self_of_nhds.continuousAt.comp_of_eq continuousAt_snd rfl)
  filter_upwards [hg2, eventually_eventually_nhds.2 (hev s₀),
    hcont.eventually_mem ((isOpen_innerDomain A).mem_nhds (by simpa [hgv] using hin s₀))]
    with z hz he hd
  have hn : univ ×ˢ paramDomain A ∈ 𝓝 (z.1, c z.1 + g z.2) :=
    prod_mem_nhds univ_mem
      (mem_of_superset ((isOpen_innerDomain A).mem_nhds hd) (innerDomain_subset A))
  refine (ContMDiffAt.comp (f := fun y : ℝ × ℝ => (y.1, c y.1 + g y.2)) z
    ((hΦ _ ⟨trivial, innerDomain_subset A hd⟩).contMDiffAt hn) ?_).congr_of_eventuallyEq he
  exact contMDiffAt_fst.prodMk ((hc.contMDiff.contMDiffAt.comp z contMDiffAt_fst).add
    (ContMDiffAt.comp (f := Prod.snd) z hz.contMDiffAt contMDiffAt_snd))

/-- The parameters of a loop may be shifted by an integer. -/
lemma IsAnchored.add_period (h : F.IsAnchored Φ e i c v σ)
    (hper : ∀ s, Function.Periodic (Φ i s) 1) (z : ℤ) :
    F.IsAnchored Φ e i (fun s => c s + z) v σ := by
  obtain ⟨g, g', h1, h2, h3, h4, h5, h6, h7, hev⟩ := h
  refine ⟨g, g', h1, h2, h3, h4, h5, h6, h7, fun s₀ => (hev s₀).mono fun y hy => hy.trans ?_⟩
  rw [show c y.1 + (z : ℝ) + g y.2 = c y.1 + g y.2 + z by ring]
  simpa using ((hper y.1).int_mul z (c y.1 + g y.2)).symm

end PieceFamily

namespace FrameCut

open CutLayout (curveOf)

variable {n : ℕ} {isArc : Fin n → Bool} {k : Fin 2 → Fin n} {a : Fin 2 → ℝ → ℝ} {ρ : ℝ}
  (C : FrameCut isArc k a ρ) {Φ : Fin n → ℝ → ℝ → S.carrier}
  {φ : ℝ → EuclideanSpace ℝ (Fin 2) → S.carrier} (P : PairShape)
  (hF : IsCrossingFrame isArc Φ univ φ k a ρ)

include hF

omit C in
lemma coreWidth_lt : 0 < coreWidth ρ ∧ coreWidth ρ < 2 * ρ := by
  have h := hF.radius_pos
  refine ⟨mul_pos h (by rw [← Real.arctan_zero]; exact Real.arctan_strictMono (by norm_num)), ?_⟩
  rw [coreWidth, mul_comm 2 ρ]
  exact mul_lt_mul_of_pos_left
    ((Real.arctan_lt_pi_div_two _).trans_le (by linarith [Real.pi_le_four])) h

omit C in
lemma contDiff_centre (m : Fin 2) : ContDiff ℝ ∞ (a m) := contDiffOn_univ.1 (hF.contDiffOn m)

omit C in
lemma exit_mem_innerDomain (s : ℝ) (e : Fin 4) :
    a (axisIndex e) s + signOf (axisSign e) * coreWidth ρ ∈
      innerDomain (isArc (k (axisIndex e))) := by
  refine hF.mem_innerDomain s trivial _ _ ?_
  rw [add_sub_cancel_left, abs_signOf_mul, abs_of_pos (coreWidth_lt hF).1]
  exact (coreWidth_lt hF).2

omit hF in
/-- The outer interval at an end of an axis segment is anchored there. -/
lemma isAnchored_exitEnd (e : Fin 4) :
    (C.pieces Φ φ P).IsAnchored Φ ((C.layout 0).exitEnd e) (k (axisIndex e)) (a (axisIndex e))
      (signOf (axisSign e) * coreWidth ρ) (!axisSign e) := by
  cases he : axisSign e
  · have hm := (C.layout 0).mark_pred (axisIndex e)
    simp only [CutLayout.exitEnd, he, cond_false, Bool.not_false]
    rw [← (C.layout 0).curveOf_eq_of_mark hm]
    exact C.isAnchored_stop _ fun s => by
      rw [C.layout_stop, hm, Option.elim_some]; simp [signOf]; ring
  · simp only [CutLayout.exitEnd, he, cond_true, Bool.not_true]
    exact C.isAnchored_start (.inr (axisIndex e)) fun s => by
      rw [C.layout_start_inr]; simp [signOf]

/-- The path of the shape at an end of an axis segment is anchored there. -/
lemma isAnchored_shapeEnd (e : Fin 4) :
    (C.pieces Φ φ P).IsAnchored Φ (CutLayout.shapeEnd P e) (k (axisIndex e)) (a (axisIndex e))
      (signOf (axisSign e) * coreWidth ρ) (axisSign e) := by
  obtain ⟨⟨m, b⟩, rfl⟩ := P.endEquiv.surjective e
  rw [CutLayout.shapeEnd, Equiv.symm_apply_apply]
  set e := P.endEquiv (m, b) with he
  set κ := signOf (axisSign e) with hκ
  have hρ := hF.radius_pos
  have hκ2 : κ * κ = 1 := signOf_mul_self _
  have hb2 : signOf b * signOf b = 1 := signOf_mul_self _
  have hend : signOf b * pieceParam (endParam b) = 19 / 20 := by
    cases b <;> norm_num [signOf, pieceParam, endParam]
  let g : ℝ → ℝ := fun x => ρ * Real.arctan (κ * (signOf b * pieceParam x))
  let g' : ℝ → ℝ := fun y => (20 / 19 * (signOf b * (κ * Real.tan (y / ρ))) + 1) / 2
  have hgd : ∀ x, HasDerivAt g (ρ * (1 / (1 + (κ * (signOf b * pieceParam x)) ^ 2) *
      (κ * (signOf b * (19 / 10))))) x := fun x =>
    (((hasDerivAt_pieceParam x).const_mul (signOf b)).const_mul κ).arctan.const_mul ρ
  have hv : Real.arctan (κ * (19 / 20)) = κ * Real.arctan (19 / 20) := by
    cases hs : axisSign e <;> simp [hκ, hs, signOf, Real.arctan_neg]
  have hgv : g (endParam b) = κ * coreWidth ρ := by
    simp only [g, hend, hv, coreWidth]; ring
  have hvρ : κ * coreWidth ρ / ρ = Real.arctan (κ * (19 / 20)) := by
    rw [hv, coreWidth]; field_simp
  have hg'v : g' (κ * coreWidth ρ) = endParam b := by
    simp only [g', hvρ, Real.tan_arctan]
    rw [← mul_assoc κ κ, hκ2, one_mul]
    cases b <;> norm_num [signOf, endParam]
  have hcos : Real.cos (κ * coreWidth ρ / ρ) ≠ 0 := by
    rw [hvρ]; exact (Real.cos_arctan_pos _).ne'
  have hg'd : HasDerivAt g' ((20 / 19 * (signOf b * (κ *
      (1 / Real.cos (κ * coreWidth ρ / ρ) ^ 2 * (1 / ρ))))) / 2) (κ * coreWidth ρ) :=
    ((((((Real.hasDerivAt_tan hcos).comp (h := fun y => y / ρ) (κ * coreWidth ρ)
      ((hasDerivAt_id' _).div_const ρ)).const_mul κ).const_mul
      (signOf b)).const_mul (20 / 19 : ℝ)).add_const 1).div_const 2
  refine ⟨g, g', .of_forall fun x => contDiffAt_const.mul ((Real.contDiff_arctan.comp
    (contDiff_const.mul (contDiff_const.mul contDiff_pieceParam))).contDiffAt), hgv, ?_, hg'v,
    ?_, ?_, ?_, fun s₀ => ?_⟩
  · have hcont : Tendsto (fun y => y / ρ) (𝓝 (κ * coreWidth ρ)) (𝓝 (κ * coreWidth ρ / ρ)) :=
      (continuous_id.div_const ρ).tendsto _
    filter_upwards [hcont.eventually (Real.continuous_cos.continuousAt.eventually_ne hcos)]
      with y hy
    exact (((contDiffAt_const.mul (contDiffAt_const.mul (contDiffAt_const.mul
      ((Real.contDiffAt_tan.2 hy).comp y (contDiffAt_id.div_const ρ))))).add
        contDiffAt_const).div_const 2)
  · have hcont : Tendsto (fun y => y / ρ) (𝓝 (κ * coreWidth ρ)) (𝓝 (κ * coreWidth ρ / ρ)) :=
      (continuous_id.div_const ρ).tendsto _
    rw [hvρ] at hcont
    filter_upwards [hcont.eventually (Ioo_mem_nhds (Real.neg_pi_div_two_lt_arctan _)
      (Real.arctan_lt_pi_div_two _))] with y hy
    simp only [g, g', pieceParam]
    have h1 : κ * (signOf b * (19 / 20 * (2 * ((20 / 19 * (signOf b * (κ * Real.tan (y / ρ))) + 1)
        / 2) - 1))) = (κ * κ) * ((signOf b * signOf b) * Real.tan (y / ρ)) := by ring
    rw [h1, hκ2, hb2, one_mul, one_mul, Real.arctan_tan hy.1 hy.2]
    field_simp
  · rw [(hgd _).deriv, hend, show ρ * (1 / (1 + (κ * (19 / 20)) ^ 2) * (κ * (signOf b * (19 / 10))))
      * (signOf b * κ) = (κ * κ) * (signOf b * signOf b) *
        (ρ * (19 / 10) / (1 + (κ * (19 / 20)) ^ 2)) by ring, hκ2, hb2]
    positivity
  · rw [hg'd.deriv, show (20 / 19 * (signOf b * (κ * (1 / Real.cos (κ * coreWidth ρ / ρ) ^ 2 *
      (1 / ρ))))) / 2 * (signOf b * κ) = (κ * κ) * (signOf b * signOf b) *
        (10 / 19 / (Real.cos (κ * coreWidth ρ / ρ) ^ 2 * ρ)) by ring, hκ2, hb2]
    positivity
  · have hc : Tendsto (fun z : ℝ × ℝ => signOf b * pieceParam z.2) (𝓝 (s₀, endParam b))
        (𝓝 (19 / 20)) :=
      ((continuous_const.mul (contDiff_pieceParam.continuous.comp continuous_snd))).tendsto' _ _
        hend
    filter_upwards [hc.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 19 / 20 by norm_num))] with z hz
    show piecePath (φ z.1) P m z.2 = _
    rw [piecePath, Function.comp_apply, Function.comp_apply,
      P.piece_eq_axisPoint (m, b) hz.le, hF.axis_eq z.1 trivial]
    rfl

variable (hT : ∀ s, IsTransverseMulticurve S isArc fun i => Φ i s)
include hT

omit hF in
/-- The base of a loop anchors its first and its last outer interval. -/
lemma isAnchored_base (i : Fin n) (hi : isArc i = false) :
    (C.pieces Φ φ P).IsAnchored Φ (.inl (.inl i), false) i (fun _ => (C.layout 0).base i) 0 false ∧
    (C.pieces Φ φ P).IsAnchored Φ (.inl ((C.layout 0).last i), true) i
      (fun _ => (C.layout 0).base i) 0 true := by
  refine ⟨C.isAnchored_start (.inl i) fun s => by simp [CutLayout.start, C.base_eq s], ?_⟩
  obtain ⟨hm, hk⟩ := (C.layout 0).mark_last i
  have h := (C.isAnchored_stop (Φ := Φ) (φ := φ) (P := P) ((C.layout 0).last i)
    (c := fun _ => (C.layout 0).base i + 1) (v := 0)
    fun s => by rw [C.layout_stop, hm, Option.elim_none, hk, add_zero]).add_period
      (fun s => (hT s).periodic (by rwa [hk])) (-1)
  rw [hk] at h
  simpa using h

/-- Mated ends are joined by changes of parameter independent of the time. -/
lemma exists_germ_pieces {x y : CutPiece n × Bool}
    (h : (C.pieces Φ φ P).mate x = some y) : ∃ u, (C.pieces Φ φ P).IsGerm x y u := by
  rcases (C.layout 0).cutMate_cases P h with
    ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
  · exact (C.isAnchored_exitEnd P e).exists_germ (by simpa using C.isAnchored_shapeEnd P hF e)
  · exact (C.isAnchored_shapeEnd P hF e).exists_germ (C.isAnchored_exitEnd P e)
  · exact (C.isAnchored_base P hT i hi).1.exists_germ (C.isAnchored_base P hT i hi).2
  · exact (C.isAnchored_base P hT i hi).2.exists_germ (C.isAnchored_base P hT i hi).1

variable (hΦ : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
      (fun z : ℝ × ℝ => Φ i z.1 z.2) (univ ×ˢ paramDomain (isArc i)))
include hΦ

/-- The paths are smooth up to a neighbourhood of each mated end. -/
lemma smooth_end_pieces {x y : CutPiece n × Bool} (h : (C.pieces Φ φ P).mate x = some y)
    (s₀ : ℝ) : ∀ᶠ z in 𝓝 (s₀, endParam x.2), ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
      (fun y : ℝ × ℝ => (C.pieces Φ φ P).path y.1 x.1 y.2) z := by
  rcases (C.layout 0).cutMate_cases P h with
    ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
  · exact (C.isAnchored_exitEnd P e).smooth_end (contDiff_centre hF _) (hΦ _)
      (fun s => exit_mem_innerDomain hF s e) s₀
  · exact (C.isAnchored_shapeEnd P hF e).smooth_end (contDiff_centre hF _) (hΦ _)
      (fun s => exit_mem_innerDomain hF s e) s₀
  · exact (C.isAnchored_base P hT i hi).1.smooth_end contDiff_const (hΦ _)
      (fun s => by rw [hi]; trivial) s₀
  · exact (C.isAnchored_base P hT i hi).2.smooth_end contDiff_const (hΦ _)
      (fun s => by rw [hi]; trivial) s₀

omit hT in
/-- The pieces move smoothly. -/
lemma contMDiffOn_pieces (x : CutPiece n) : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
    (fun z : ℝ × ℝ => (C.pieces Φ φ P).path z.1 x z.2) (univ ×ˢ Icc 0 1) := by
  rcases x with o | m
  · have hstart : ContDiff ℝ ∞ fun s => (C.layout s).start o := by
      rcases o with i | m
      · simp only [CutLayout.start, C.base_eq]; exact contDiff_const
      · simp only [C.layout_start_inr]; exact (contDiff_centre hF m).add contDiff_const
    have hstop : ContDiff ℝ ∞ fun s => (C.layout s).stop o := by
      simp only [C.layout_stop]
      rcases (C.layout 0).mark o with _ | m <;>
        simp only [Option.elim_none, Option.elim_some]
      · exact contDiff_const
      · exact (contDiff_centre hF m).sub contDiff_const
    have hparam : ContDiff ℝ ∞ fun z : ℝ × ℝ => C.param z.1 o z.2 :=
      (Canon.contDiff_slide _ _).comp ((hstart.comp contDiff_fst).prodMk
        ((hstop.comp contDiff_fst).prodMk contDiff_snd))
    have hp := hparam.contMDiff
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hp
    exact (hΦ (curveOf k o)).comp (contMDiff_fst.prodMk hp).contMDiffOn
      fun z hz => ⟨trivial, C.param_mem_domain z.1 o hz.2⟩
  · have hp := (((P.contDiff m).comp contDiff_pieceParam).contMDiff (n := ∞))
    exact hF.contMDiffOn.comp (contMDiff_fst.prodMk (hp.comp contMDiff_snd)).contMDiffOn
      fun z _ => ⟨trivial, trivial⟩

end FrameCut

end Canon.MarkedSurface

end
