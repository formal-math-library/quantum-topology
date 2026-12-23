import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.AdmissibleStep
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.Slab
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.NormalMulticurves.Transversality
import Canon.Other.Proofs.Lemmas.Skein.Reduced.CornerChord
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Slot

/-!
# Small corner arcs transverse to bands

A corner arc is isotopic to the rising half circle of its chart, and this one to the rising half
circles of all radii. By Sard's theorem some of these of small radius cross the zero lines of given
bands transversally.

## Main definitions

* `Canon.Skein.IsCornerChart.shrunkArc`

## Main results

* `Canon.Skein.IsCornerArc.exists_isIsotopic_cornerArc`
* `Canon.Skein.IsCornerChart.isIsotopic_cornerArc_shrunkArc`
* `Canon.Skein.IsCornerChart.exists_isAdmissible_shrunkArc`
-/

noncomputable section

open Set Real Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open Bigon (chordCurve IsProfile lateRamp isProfile_lateRamp)

variable {S : MarkedSurface} {p : S.carrier} {ε ε' : ℤˣ}

/-- A corner arc is isotopic to the rising half circle of its chart. -/
theorem IsCornerArc.exists_isIsotopic_cornerArc {α : StatedTangle S.punctured}
    (h : IsCornerArc S p ε ε' α) :
    ∃ ψ, ∃ hψ : IsCornerChart S p ψ, α.IsIsotopic (hψ.cornerArc ε ε') := by
  obtain ⟨hp, ψ, hc, h0, hm, hsupp, hends⟩ := h
  have hψ : IsCornerChart S p ψ := ⟨hp, hc, h0, hm⟩
  refine ⟨ψ, hψ, StatedTangle.isIsotopic_of_support_eq ?_ fun q q' he => ?_⟩
  · have hinj : Injective (framedPointInSurface S) := fun x y e =>
      framedPoint_ext (Prod.ext (Subtype.ext (congrArg (fun v => v.1.1) e))
        (congrArg (fun v => v.1.2) e :)) (congrArg Prod.snd e :)
    exact hinj.image_injective (hsupp.trans (hψ.image_support_cornerArc ε ε').symm)
  · set f := fun e : (S.punctured × ℝ) × ℤˣ => (((e.1.1 : S.carrier), e.1.2), e.2)
    have h₁ : f ((α.endPoint q).proj, α.state q) ∈ _ :=
      hends.subset (mem_image_of_mem f ⟨q, rfl⟩)
    have h₂ : f (((hψ.cornerArc ε ε').endPoint q').proj, (hψ.cornerArc ε ε').state q') ∈ _ :=
      (hψ.image_statedEnds_cornerArc ε ε').subset (mem_image_of_mem f ⟨q', rfl⟩)
    rw [← he] at h₂
    rcases h₁ with e₁ | e₁ <;> rcases h₂ with e₂ | e₂ <;>
      first
      | exact (congrArg Prod.snd e₂).trans (congrArg Prod.snd e₁).symm
      | exact absurd ((congrArg (fun v => v.1.2) e₁).symm.trans (congrArg (fun v => v.1.2) e₂))
          (by norm_num)

namespace IsCornerChart

variable {ψ : EuclideanHalfSpace 2 → S.carrier} (hψ : IsCornerChart S p ψ)

private lemma isWedgeTangle_rising (y : ℝ) :
    IsWedgeTangle fun _ : Fin 1 => chordCurve (fun t => (1 - cos (π * t)) / 2) y (3 / 4) (1 / 4) :=
  isWedgeTangle_chord isProfile_cosRamp y (by norm_num) (by norm_num) (by norm_num)

/-- The rising half circle of radius `r` with sign `ε` at its lower end. -/
@[reducible] def shrunkArc (r : ℝ) (ε ε' : ℤˣ) : StatedTangle S.punctured :=
  hψ.wedgeStated (isWedgeTangle_rising (Real.log r)) one_pos (fun _ => ε') fun _ => ε

/-- The rising half circles of all radii are isotopic to the corner arc. -/
theorem isIsotopic_cornerArc_shrunkArc (r : ℝ) (ε ε' : ℤˣ) :
    (hψ.cornerArc ε ε').IsIsotopic (hψ.shrunkArc r ε ε') := by
  have h34 : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h14 : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  refine .trans _ _ _ (hψ.isIsotopic_cornerArc_chordArc (Real.log r) h34 h14 (by norm_num) ε ε') ?_
  refine hψ.isIsotopic_wedgeStated _ _ one_pos one_pos _ _ fun s hs => ?_
  simp only [Bigon.mix_chordCurve_profile]
  exact isWedgeTangle_chord (isProfile_lateRamp.mix isProfile_cosRamp hs) _ h34 h14 (by norm_num)

lemma shrunkArc_apply {r t : ℝ} (hr : 0 < r) (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin 1) :
    (((hψ.shrunkArc r ε ε').arc i t).proj.1 : S.carrier) =
        ψ (planeCoords (r * sin (π * t)) (r * cos (π * t))) ∧
      ((hψ.shrunkArc r ε ε').arc i t).proj.2 = 1 / 2 + cos (π * t) / 4 ∧
      ((hψ.shrunkArc r ε ε').arc i t).vector = (0, 1) := by
  refine ⟨?_, ?_, rfl⟩
  · show (hψ.wedgePoint t (Real.log r) : S.carrier) = _
    rw [hψ.val_wedgePoint ht, wedgeX, wedgeY, exp_log hr]
  · show 3 / 4 + (1 - cos (π * t)) / 2 * (1 / 4 - 3 / 4) = _
    ring

/-- Along the rising half circle the height falls strictly from the first time to the last. -/
lemma strictAntiOn_height_shrunkArc {r : ℝ} (hr : 0 < r) (i : Fin 1) :
    StrictAntiOn (fun t => ((hψ.shrunkArc r ε ε').arc i t).proj.2) (Icc 0 1) := by
  intro s hs t ht hst
  show ((hψ.shrunkArc r ε ε').arc i t).proj.2 < ((hψ.shrunkArc r ε ε').arc i s).proj.2
  rw [(hψ.shrunkArc_apply hr hs i).2.1, (hψ.shrunkArc_apply hr ht i).2.1]
  have := cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hs.1)
    (by nlinarith [ht.2, pi_pos] : π * t ≤ π) (mul_lt_mul_of_pos_left hst pi_pos)
  linarith

/-- The rising half circle has no double point in the surface. -/
lemma injOn_proj_shrunkArc {r : ℝ} (hr : 0 < r) (i : Fin 1) :
    InjOn (fun t => ((hψ.shrunkArc r ε ε').arc i t).proj.1) (Icc 0 1) := by
  intro s hs t ht e
  have e' := hψ.chart.1.injective (((hψ.shrunkArc_apply hr hs i).1).symm.trans
    ((congrArg Subtype.val e).trans (hψ.shrunkArc_apply hr ht i).1))
  have hsin : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ r * sin (π * u) := fun u hu => mul_nonneg hr.le
    (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hu.1) (by nlinarith [hu.2, pi_pos]))
  obtain ⟨-, e₂⟩ := planeCoords_inj (hsin s hs) (hsin t ht) e'
  refine mul_left_cancel₀ pi_ne_zero (injOn_cos ⟨mul_nonneg pi_pos.le hs.1, ?_⟩
    ⟨mul_nonneg pi_pos.le ht.1, ?_⟩ (mul_left_cancel₀ hr.ne' e₂))
  · nlinarith [hs.2, pi_pos]
  · nlinarith [ht.2, pi_pos]

/-- Arbitrarily small rising half circles cross the zero lines of given bands transversally,
upright and at different heights. -/
theorem exists_isAdmissible_shrunkArc {ι : Type*} [Finite ι] (b : ι → LevelBand S.punctured)
    (ε ε' : ℤˣ) {P : ℝ → Prop} (hP : ∀ᶠ r in 𝓝[>] (0 : ℝ), P r) :
    ∃ r, 0 < r ∧ P r ∧ IsAdmissible b (fun _ => 0) (hψ.shrunkArc r ε ε').strands := by
  obtain ⟨r₀, hr₀ : (0 : ℝ) < r₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hP
  -- the coordinates of the bands in the chart and the squared radius there
  set Q : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun e z => (invFun ψ ((b e).toFun z : S.carrier)).1 with hQ
  have hQs : ∀ e z, ((b e).toFun z : S.carrier) ∈ range ψ → ContDiffAt ℝ ∞ (Q e) z := by
    rintro e z ⟨q, hq⟩
    have h₁ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun z => ((b e).toFun z : S.carrier)) z :=
      contMDiff_subtype_val.contMDiffAt.comp z ((b e).contMDiff z)
    exact contMDiffAt_iff_contDiffAt.1 ((𝓡∂ 2).contMDiff.contMDiffAt.comp z
      ((hq ▸ hψ.chart.contMDiffAt_invFun q :
        ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (invFun ψ) ((b e).toFun z : S.carrier)).comp z h₁))
  set R : ι → ℝ × ℝ → ℝ := fun e z => Q e z 0 ^ 2 + Q e z 1 ^ 2
  have hRs : ∀ e z, ((b e).toFun z : S.carrier) ∈ range ψ → ContDiffAt ℝ ∞ (R e) z := fun e z hz =>
    ((contDiffAt_euclidean.1 (hQs e z hz) 0).pow 2).add
      ((contDiffAt_euclidean.1 (hQs e z hz) 1).pow 2)
  set U : ι → Set ℝ := fun e => {s | ((b e).toFun (0, s) : S.carrier) ∈ range ψ}
  have hU : ∀ e, IsOpen (U e) := fun e =>
    hψ.chart.1.isOpen_range.preimage (continuous_subtype_val.comp
      ((b e).contMDiff.continuous.comp (continuous_const.prodMk continuous_id)))
  obtain ⟨c, hc, hcr, hreg⟩ := IdealTriangulation.exists_level_forall_deriv_ne_zero (U := U) hU
    (f := fun e s => -R e (0, s)) (fun e s hs => (((hRs e (0, s) hs).comp s
      (contDiffAt_const.prodMk contDiffAt_id)).neg.of_le (by simp)).contDiffWithinAt)
    (pow_pos hr₀ 2)
  set r := √c
  have hr : 0 < r := sqrt_pos.2 hc
  have hr2 : r ^ 2 = c := sq_sqrt hc.le
  refine ⟨r, hr, hsub ⟨hr, ?_⟩, fun e => ?_⟩
  · calc r < √(r₀ ^ 2) := sqrt_lt_sqrt hc.le hcr
      _ = r₀ := sqrt_sq hr₀.le
  set γ := hψ.shrunkArc r ε ε'
  refine ⟨fun d t ht hd => ?_, fun d t ht hd => ?_, fun d d' t ht t' ht' _ _ he => ?_⟩
  · rcases d with i | i
    · exact i.elim0
    have ht' : t ∈ Ioo (0 : ℝ) 1 := γ.isTangle_strands.mem_innerTimes (c := .inr i) ht
      ((b e).isInteriorPoint ((b e).strip_subset_range _ _ hd))
    have hrange := (b e).strip_subset_range _ _ hd
    intro hv
    set z : ℝ → ℝ × ℝ := fun u => LevelBand.planePart ((b e).coords (γ.arc i u)).1 with hz
    have hzd : HasDerivAt z (LevelBand.planePart (coordVelocity (b e) (γ.arc i) t)) t :=
      LevelBand.planePart.hasFDerivAt.comp_hasDerivAt t
        (((b e).contDiffAt_coords_comp (γ.isTangle_strands.contMDiffAt (c := .inr i) ht')
          hrange).fst.differentiableAt (by simp)).hasDerivAt
    have hnear : ∀ᶠ u in 𝓝 t, u ∈ Icc (0 : ℝ) 1 ∧ (γ.arc i u).proj.1 ∈ (b e).range := by
      refine (show ∀ᶠ u in 𝓝 t, u ∈ Icc (0 : ℝ) 1 from Icc_mem_nhds ht'.1 ht'.2).and ?_
      exact ((continuous_fst.continuousAt).comp (contMDiffAt_proj_comp
        (γ.isTangle_strands.contMDiffAt (c := .inr i) ht')).continuousAt).eventually
          ((b e).isOpen_range.mem_nhds hrange)
    have hband : ∀ᶠ u in 𝓝 t, (b e).toFun (z u) = (γ.arc i u).proj.1 :=
      hnear.mono fun u hu => congrArg Prod.fst ((b e).thick_thickInv (z := (γ.arc i u).proj) hu.2)
    have hzψ : ((b e).toFun (z t) : S.carrier) ∈ range ψ := by
      rw [hband.self_of_nhds, (hψ.shrunkArc_apply hr ht i).1]
      exact mem_range_self _
    have hcirc : ∀ᶠ u in 𝓝 t, Q e (z u) = !₂[r * sin (π * u), r * cos (π * u)] :=
      (hband.and hnear).mono fun u hu => by
        have hsin : 0 ≤ r * sin (π * u) := mul_nonneg hr.le (sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg pi_pos.le hu.2.1.1) (by nlinarith [hu.2.1.2, pi_pos]))
        simp only [hQ]
        rw [hu.1, (hψ.shrunkArc_apply hr hu.2.1 i).1,
          leftInverse_invFun hψ.chart.1.injective]
        ext j
        fin_cases j
        · simpa using planeCoords_zero hsin
        · simpa using planeCoords_one hsin
    have hz1 : (z t).1 = 0 := le_antisymm ((b e).mem_strip.1 hd).2.2 ((b e).mem_strip.1 hd).2.1
    -- the velocity of the place
    set P := (LevelBand.planePart (coordVelocity (b e) (γ.arc i) t)).2
    have hzv : LevelBand.planePart (coordVelocity (b e) (γ.arc i) t) = P • ((0, 1) : ℝ × ℝ) :=
      Prod.ext ((show (coordVelocity (b e) (γ.arc i) t).1 = 0 from hv).trans (mul_zero P).symm)
        (mul_one P).symm
    rw [hzv] at hzd
    have hQz := ((hQs e (z t) hzψ).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hzd
    have hP0 : P ≠ 0 := fun h0 => by
      rw [h0, zero_smul, map_zero] at hQz
      have hd : ∀ j : Fin 2, HasDerivAt (fun u => (!₂[r * sin (π * u), r * cos (π * u)]) j) 0 t :=
        fun j => by
          have hj := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
            (hQz.congr_of_eventuallyEq (hcirc.mono fun u hu => hu.symm))
          rw [map_zero] at hj
          exact hj
      have hs := (((hasDerivAt_id t).const_mul π).sin).const_mul r
      have hco := (((hasDerivAt_id t).const_mul π).cos).const_mul r
      have e₀ := hs.unique (hd 0)
      have e₁ := hco.unique (hd 1)
      simp [hr.ne', pi_ne_zero] at e₀ e₁
      nlinarith [sin_sq_add_cos_sq (π * t)]
    -- the squared radius is constant
    have hRz := ((hRs e (z t) hzψ).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hzd
    have hconst : HasDerivAt (R e ∘ z) 0 t :=
      (hasDerivAt_const t c).congr_of_eventuallyEq <| hcirc.mono fun u hu => by
        simp only [R, comp_apply, hu]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination hr2 + r ^ 2 * sin_sq_add_cos_sq (π * u)
    have h0 := hRz.unique hconst
    rw [map_smul, smul_eq_mul, mul_eq_zero] at h0
    have hline : HasDerivAt (fun s => R e (0, s)) (fderiv ℝ (R e) (z t) (0, 1)) (z t).2 := by
      have hzt : ((0 : ℝ), (z t).2) = z t := Prod.ext hz1.symm rfl
      exact (hzt.symm ▸ ((hRs e (z t) hzψ).differentiableAt (by simp)).hasFDerivAt :
        HasFDerivAt (R e) (fderiv ℝ (R e) (z t)) ((0 : ℝ), (z t).2)).comp_hasDerivAt (z t).2
          ((hasDerivAt_const _ 0).prodMk (hasDerivAt_id _))
    have hzU : (z t).2 ∈ U e := by
      show ((b e).toFun (0, (z t).2) : S.carrier) ∈ range ψ
      rwa [show ((0 : ℝ), (z t).2) = z t from Prod.ext hz1.symm rfl]
    refine hreg e (z t).2 hzU ?_ ?_
    · have := hcirc.self_of_nhds
      simp only [R, show ((0 : ℝ), (z t).2) = z t from Prod.ext hz1.symm rfl, this,
        Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply]
      linear_combination -hr2 - r ^ 2 * sin_sq_add_cos_sq (π * t)
    · exact hline.neg.deriv.trans (neg_eq_zero.2 (h0.resolve_left hP0))
  · rcases d with i | i
    · exact i.elim0
    exact ⟨1, one_pos, (hψ.shrunkArc_apply hr ht i).2.2⟩
  · rcases d with i | i
    · exact i.elim0
    rcases d' with j | j
    · exact j.elim0
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl := (hψ.strictAntiOn_height_shrunkArc hr i).injOn ht ht' he
    exact .refl _ _

end IsCornerChart

end Canon.Skein
