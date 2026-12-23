import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification
import Canon.Other.Proofs.Lemmas.Skein.Curve.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.RoundLoop
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ChordCurve
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SideEmbedding
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.UprightOval

/-!
# The sections next to the chords

Over the abscissae near the chord behind a hole the upright planes cut the standard surface in
ovals, which are isotopic to the chord curve. On the surface without its point furthest to the left,
embedded right of the first chord, such an oval bounds a disc round the missing point.

## Main definitions

* `Canon.StandardSurface.chordSectionPoint`, `Canon.StandardSurface.chordSectionOval`: the ovals.

## Main results

* `Canon.StandardSurface.exists_isPeripheralAt_sideEmbedding`: a loop round the missing point
  whose image is isotopic to the chord curve.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction QuantumRep
open Skein.Closure (cn sn)

variable {g i : ℕ} {x : ℝ}

/-- The height of a section next to the chord over a cosine, per sine. -/
def chordSectionStretch (g : ℕ) (x a : ℝ) : ℝ :=
  rim g x * √(collarRatio (rim g x ^ 2 * (1 - a ^ 2)))

/-- The point of a section next to the chord with given cosine and sine. -/
def chordSectionPoint (g : ℕ) (x : ℝ) (u : ℂ) : Space :=
  !₂[x, rim g x * u.re, u.im * chordSectionStretch g x u.re]

/-- The height per sine is positive. -/
theorem chordSectionStretch_pos (hi : i < g) (hx : |x - chordAbscissa i| ≤ 1 / 5) (a : ℝ) :
    0 < chordSectionStretch g x a :=
  mul_pos (rim_chordStrip hi hx).1 (Real.sqrt_pos.2 (collarRatio_spec.2.1 _))

/-- The section is smooth in the abscissa, the cosine and the sine together. -/
theorem contDiffAt_chordSectionPoint (hi : i < g) (hx : |x - chordAbscissa i| ≤ 1 / 5) (u : ℂ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => chordSectionPoint g p.1 p.2) (x, u) := by
  have hR : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => rim g p.1) (x, u) :=
    (contDiffAt_const.sub (contDiffAt_fst.pow 2)).sqrt
      (Real.sqrt_pos.1 (rim_chordStrip hi hx).1).ne'
  have hre : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => p.2.re) (x, u) :=
    Complex.reCLM.contDiff.contDiffAt.comp _ contDiffAt_snd
  have him : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => p.2.im) (x, u) :=
    Complex.imCLM.contDiff.contDiffAt.comp _ contDiffAt_snd
  refine (contDiffAt_piLp 2).2 fun i => ?_
  fin_cases i
  · exact contDiffAt_fst
  · exact hR.mul hre
  · exact him.mul (hR.mul ((collarRatio_spec.1.contDiffAt.comp _
      ((hR.pow 2).mul (contDiffAt_const.sub (hre.pow 2)))).sqrt (collarRatio_spec.2.1 _).ne'))

/-- The oval over an abscissa next to the chord. -/
def chordSectionOval (hi : i < g) (hx : |x - chordAbscissa i| ≤ 1 / 5) : UprightOval g where
  abscissa := x
  ordinate a := rim g x * a
  stretch := chordSectionStretch g x
  contDiff_ordinate := contDiff_const.mul contDiff_id
  deriv_ordinate_pos a _ := by simpa using (rim_chordStrip hi hx).1
  contDiffAt_stretch a _ := contDiffAt_const.mul
    ((collarRatio_spec.1.comp (contDiff_const.mul (contDiff_const.sub
      (contDiff_id.pow 2)))).contDiffAt.sqrt (collarRatio_spec.2.1 _).ne')
  stretch_pos a _ := chordSectionStretch_pos hi hx a
  profile_eq a _ := by
    have h := (rim_chordStrip hi hx).2
    rw [profile_chordStrip (i := i) g (by simpa using hx), chordSectionStretch, mul_pow _ (√_),
      Real.sq_sqrt (collarRatio_spec.2.1 _).le]
    have e : (3 * (g : ℝ) + 2) ^ 2 - (x ^ 2 + (rim g x * a) ^ 2) = rim g x ^ 2 * (1 - a ^ 2) := by
      linear_combination -h
    simp [e]
    ring

/-- The chord curve is the oval over the chord. -/
theorem incl_chordCurve_eq_section (hi : i < g) (t : ℝ) :
    incl (chordCurve g hi t) = (chordSectionOval hi (x := chordAbscissa i) (by simp)).point t := by
  rw [incl_chordCurve]
  have h : rim g (chordAbscissa i) ^ 2 * (1 - cn t ^ 2) =
      (rim g (chordAbscissa i) * sn t) ^ 2 := by
    linear_combination (-rim g (chordAbscissa i) ^ 2) * Skein.Closure.sn_sq_add_cn_sq t
  ext l
  fin_cases l <;>
    simp [chordPoint, UprightOval.point, chordSectionOval, chordSectionStretch, h]
  · simp [cn]
  · simp [sn]; ring_nf

/-- The point of the circle at a parameter. -/
theorem unitCircle_apply (t : ℝ) : SimpleClosedCurve.unitCircle t = ⟨cn t, sn t⟩ := by
  apply Complex.ext <;>
    simp [SimpleClosedCurve.unitCircle, cn, sn, Complex.exp_re, Complex.exp_im, mul_comm]

/-- The curve over an abscissa next to the chord. -/
theorem exists_chordSection (hi : i < g) (hx : |x - chordAbscissa i| ≤ 1 / 5) :
    ∃ κ : SimpleClosedCurve (𝓡 2) (Surface g),
      ∀ t, incl (κ t) = chordSectionPoint g x (SimpleClosedCurve.unitCircle t) := by
  obtain ⟨κ, hκ⟩ := (chordSectionOval hi hx).exists_curve
  refine ⟨κ, fun t => (hκ t).trans ?_⟩
  rw [unitCircle_apply]
  rfl

/-- The curves next to the chord are isotopic to it. -/
theorem isIsotopic_chordCurve_of_section (hi : i < g) (hx : |x - chordAbscissa i| ≤ 1 / 5)
    {κ : SimpleClosedCurve (𝓡 2) (Surface g)}
    (hκ : ∀ t, incl (κ t) = chordSectionPoint g x (SimpleClosedCurve.unitCircle t)) :
    κ.IsIsotopic (chordCurve g hi) := by
  set X : ℝ → ℝ := fun s => x + Real.smoothTransition s * (chordAbscissa i - x) with hXdef
  have hX : ∀ s, |X s - chordAbscissa i| ≤ 1 / 5 := fun s => by
    rw [show X s - chordAbscissa i =
      (1 - Real.smoothTransition s) * (x - chordAbscissa i) by simp only [hXdef]; ring, abs_mul]
    refine le_trans ?_ hx
    refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s]
  choose Φ hΦ using fun s => exists_chordSection hi (hX s)
  refine ⟨Φ, contMDiff_of_incl fun p => ?_, funext fun t => isEmbedding_incl.injective ?_, ?_⟩
  · rw [show (incl ∘ fun p : ℝ × ℝ => Φ p.1 p.2) = fun p : ℝ × ℝ =>
      chordSectionPoint g (X p.1) (SimpleClosedCurve.unitCircle p.2) from
      funext fun q => hΦ q.1 q.2]
    exact (contDiffAt_chordSectionPoint hi (hX p.1) _).contMDiffAt.comp
      (g := fun q : ℝ × ℂ => chordSectionPoint g q.1 q.2) p
      (((contMDiff_const.add ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).mul
        contMDiff_const)).prodMk_space
          (SimpleClosedCurve.unitCircle.contMDiff_toFun.comp contMDiff_snd)) p)
  · show incl (Φ 0 t) = incl (κ t)
    rw [hΦ, hκ]
    simp [hXdef]
  · refine congrArg range (funext fun t => isEmbedding_incl.injective ?_)
    show incl (Φ 1 t) = incl (chordCurve g hi t)
    rw [hΦ, incl_chordCurve_eq_section, show X 1 = chordAbscissa i by simp [hXdef],
      unitCircle_apply]
    rfl

/-- Some loop round the missing point goes under the embedding to a curve isotopic to the chord
curve. -/
theorem exists_isPeripheralAt_sideEmbedding (hg : 0 < g) :
    ∃ (δ : SimpleClosedCurve (𝓡 2) (puncturedOpens ({base g} : Finset (Surface g))))
      (κ : SimpleClosedCurve (𝓡 2) (Surface (g + 1))),
      δ.IsPeripheralAt (base g) ∧ (∀ t, sideEmbedding g (δ t) = κ t) ∧
        κ.IsIsotopic (chordCurve (g + 1) g.succ_pos) := by
  classical
  have hG : 0 < g + 1 := g.succ_pos
  have hc : |(47 / 10 : ℝ) - chordAbscissa 0| ≤ 1 / 5 := by norm_num
  have hsm := contMDiff_sideEmbedding hg
  have hloc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (sideEmbedding g) :=
    isLocalDiffeomorph_of_bijective_mfderiv hsm fun p => bijective_differential_sideEmbedding hg p
  have hoe : IsOpenEmbedding (sideEmbedding g) :=
    .of_continuous_injective_isOpenMap hsm.continuous (injective_sideEmbedding hg) hloc.isOpenMap
  obtain ⟨κ, hκ⟩ := exists_chordSection hG hc
  obtain ⟨δ, hδ⟩ := SimpleClosedCurve.exists_preimage hloc (injective_sideEmbedding hg) κ (by
    rintro _ ⟨t, rfl⟩
    rw [range_sideEmbedding hg]
    show (9 / 2 : ℝ) < incl (κ t) 0
    rw [hκ]
    simp [chordSectionPoint]
    norm_num)
  refine ⟨δ, κ, ?_, hδ, isIsotopic_chordCurve_of_section hG hc hκ⟩
  -- the points of the disc but its centre
  set X : ℂ → ℝ := fun z => 9 / 2 + ‖z‖ / 5 with hXdef
  set q : ℂ → Space := fun z => chordSectionPoint (g + 1) (X z) (‖z‖⁻¹ • z)
  set S : Set (Metric.closedBall (0 : ℂ) 1) := {z | (z : ℂ) ≠ 0} with hS
  have hXmem : ∀ z ∈ S, |X z - chordAbscissa 0| ≤ 1 / 5 ∧ 9 / 2 < X z := fun z hz => by
    have h0 : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 hz
    have h1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    simp only [hXdef, chordAbscissa_zero, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have hpre : ∀ z : Metric.closedBall (0 : ℂ) 1, ∃ p, z ∈ S →
      incl (sideEmbedding g p) = q z := fun z => by
    by_cases hz : z ∈ S
    · obtain ⟨t, ht⟩ := Skein.exists_unitCircle_eq (w := ‖(z : ℂ)‖⁻¹ • (z : ℂ)) (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)])
      obtain ⟨c, hc⟩ := exists_chordSection hG (hXmem z hz).1
      obtain ⟨p, hp⟩ : c t ∈ range (sideEmbedding g) := by
        rw [range_sideEmbedding hg]
        show (9 / 2 : ℝ) < incl (c t) 0
        rw [hc]
        simpa [chordSectionPoint] using (hXmem z hz).2
      exact ⟨p, fun _ => by rw [hp, hc, ht]⟩
    · exact ⟨δ 0, fun h => absurd h hz⟩
  choose p hp using hpre
  set f : Metric.closedBall (0 : ℂ) 1 → Surface g :=
    fun z => if z ∈ S then (p z).1 else base g with hf
  have hfS : ∀ z ∈ S, f z = (p z).1 := fun z hz => if_pos hz
  have hS0 : IsOpen S := isOpen_ne.preimage continuous_subtype_val
  have hqc : ∀ z ∈ S, ContinuousAt (fun w : Metric.closedBall (0 : ℂ) 1 => q w) z :=
      fun z hz => by
    refine ContinuousAt.comp (g := fun a : ℝ × ℂ => chordSectionPoint (g + 1) a.1 a.2)
      (f := fun w : Metric.closedBall (0 : ℂ) 1 => (X w, ‖(w : ℂ)‖⁻¹ • (w : ℂ)))
      (contDiffAt_chordSectionPoint hG (hXmem z hz).1 _).continuousAt
      (ContinuousAt.prodMk (Continuous.continuousAt (by fun_prop)) ?_)
    exact (continuous_subtype_val.norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hz)).smul
      continuous_subtype_val.continuousAt
  have hpc : ∀ z ∈ S, ContinuousAt p z := fun z hz => by
    refine (hoe.isInducing.continuousAt_iff).2 (isEmbedding_incl.isInducing.continuousAt_iff.2 ?_)
    refine (hqc z hz).congr (eventually_of_mem (hS0.mem_nhds hz) fun w hw => ?_)
    exact (hp w hw).symm
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun z => by
    by_cases hz : z ∈ S
    · exact (continuous_subtype_val.continuousAt.comp (hpc z hz)).congr
        (eventually_of_mem (hS0.mem_nhds hz) fun w hw => (hfS w hw).symm)
    rw [ContinuousAt, show f z = base g from if_neg hz, tendsto_iff_ultrafilter]
    intro F hF
    obtain ⟨a, -, ha⟩ := isCompact_univ.ultrafilter_le_nhds (F.map f) (by simp)
    suffices a = base g from this ▸ ha
    rcases F.mem_or_compl_mem S with hFS | hFS
    · by_contra hne
      have hmem : a ∈ puncturedOpens ({base g} : Finset (Surface g)) := by
        simpa [puncturedOpens] using hne
      have hlim : Tendsto p F (𝓝 ⟨a, hmem⟩) := IsInducing.subtypeVal.tendsto_nhds_iff.2
        ((show Tendsto f F (𝓝 a) from ha).congr' (eventually_of_mem hFS hfS))
      have h1 : Tendsto (fun w => incl (sideEmbedding g (p w)) 0) F
          (𝓝 (incl (sideEmbedding g ⟨a, hmem⟩) 0)) :=
        (((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous.comp
          isEmbedding_incl.continuous).comp hsm.continuous).continuousAt.tendsto.comp hlim
      have h2 : Tendsto (fun w => incl (sideEmbedding g (p w)) 0) F (𝓝 (9 / 2)) := by
        have hz0 : (z : ℂ) = 0 := not_not.1 hz
        have hl : Tendsto (fun w : Metric.closedBall (0 : ℂ) 1 => X w) F (𝓝 (X z)) :=
          ((Continuous.continuousAt (by fun_prop)).tendsto).mono_left hF
        rw [show X z = 9 / 2 by simp [hXdef, hz0]] at hl
        refine hl.congr' (eventually_of_mem hFS fun w hw => ?_)
        show X w = incl (sideEmbedding g (p w)) 0
        rw [hp w hw]
        simp [q, chordSectionPoint]
      have h3 : sideEmbedding g ⟨a, hmem⟩ ∈ range (sideEmbedding g) := mem_range_self _
      rw [range_sideEmbedding hg] at h3
      exact h3.ne (tendsto_nhds_unique h2 h1)
    · exact tendsto_nhds_unique (show Tendsto f F (𝓝 a) from ha)
        (tendsto_const_nhds.congr' (eventually_of_mem hFS fun w hw => (if_neg hw).symm))
  have hinj : Injective f := fun z w h => by
    have hne : ∀ v, (p v).1 ≠ base g := fun v => ne_base (p v)
    by_cases hz : z ∈ S <;> by_cases hw : w ∈ S
    · have e : p z = p w := Subtype.ext (by rwa [hfS z hz, hfS w hw] at h)
      have e' : q z = q w := by rw [← hp z hz, ← hp w hw, e]
      have e0 : ‖(z : ℂ)‖ = ‖(w : ℂ)‖ := by
        have := congrArg (fun v : Space => v 0) e'
        simpa [q, chordSectionPoint, hXdef] using this
      have eX : X w = X z := by simp only [hXdef, e0]
      have e1 := congrArg (fun v : Space => v 1) e'
      have e2 := congrArg (fun v : Space => v 2) e'
      have hR := (rim_chordStrip hG (hXmem z hz).1).1
      simp [q, chordSectionPoint, eX, e0, hR.ne', norm_ne_zero_iff.2 hw] at e1 e2
      refine Subtype.ext (Complex.ext e1 ?_)
      rw [e1] at e2
      simp [(chordSectionStretch_pos hG (hXmem z hz).1 _).ne'] at e2
      exact e2.resolve_right fun h0 => hw (congrArg Subtype.val h0)
    · exact absurd ((hfS z hz).symm.trans (h.trans (if_neg hw))) (hne z)
    · exact absurd ((hfS w hw).symm.trans (h.symm.trans (if_neg hz))) (hne w)
    · exact Subtype.ext ((not_not.1 hz).trans (not_not.1 hw).symm)
  refine ⟨f, (hcont.isClosedEmbedding hinj).isEmbedding, ?_, ?_⟩
  · ext a
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzS : z ∈ S := fun h0 => by simp [h0] at hz
      obtain ⟨t, ht⟩ := Skein.exists_unitCircle_eq (w := (z : ℂ)) hz
      refine ⟨δ t, mem_range_self t, ?_⟩
      rw [hfS z hzS]
      refine congrArg Subtype.val (injective_sideEmbedding hg (isEmbedding_incl.injective ?_))
      rw [hδ, hκ, hp z hzS, ht]
      simp only [q, hXdef, show ‖(z : ℂ)‖ = 1 from hz, inv_one, one_smul]
      norm_num
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      have hn := Skein.norm_unitCircle t
      set z : Metric.closedBall (0 : ℂ) 1 :=
        ⟨SimpleClosedCurve.unitCircle t, mem_closedBall_zero_iff.2 hn.le⟩
      have hzS : z ∈ S := fun h0 => by
        rw [show SimpleClosedCurve.unitCircle t = 0 from h0, norm_zero] at hn
        exact zero_ne_one hn
      refine ⟨z, hn, ?_⟩
      rw [hfS z hzS]
      refine congrArg Subtype.val (injective_sideEmbedding hg (isEmbedding_incl.injective ?_))
      rw [hp z hzS, hδ, hκ]
      simp only [q, hXdef, z, hn, inv_one, one_smul]
      norm_num
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ?_)
    · rintro _ ⟨⟨z, rfl⟩, hz⟩
      by_cases hzS : z ∈ S
      · exact absurd ((hfS z hzS) ▸ (p z).2) hz
      · exact if_neg hzS
    · exact ⟨⟨⟨0, by simp⟩, if_neg fun h => h rfl⟩, by simp [puncturedOpens]⟩

end Canon.StandardSurface

end
