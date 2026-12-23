import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.TorusChart
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Seam

/-!
# The region off a pants decomposition with one curve

In periodic coordinates standard about the curve the band is a strip about the axis and the seam
is the middle vertical of the open square over it, so that the complement of the curve and of the
seam is an open square in which straight strands are verticals.

## Main definitions

* `Canon.IsTorusChart.band`: the band about the axis of periodic coordinates.

## Main results

* `Canon.IsTorusChart.exists_seam`: the seam.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {K : ℝ × ℝ → F}

namespace IsTorusChart

/-- Integer translations do not move the values. -/
lemma apply_add (hK : IsTorusChart K) (m n : ℤ) (x u : ℝ) : K (x + m, u + n) = K (x, u) := by
  rw [apply_add_int_of_periodic hK.periodic_fst x (u + n) m]
  have hp : Periodic (fun v => K (x, v)) 1 := fun v => hK.periodic_snd x v
  simpa using hp.int_mul n u

/-- Points of one period apart by less than one are equal. -/
lemma eq_of_apply_eq (hK : IsTorusChart K) {p q : ℝ × ℝ} (h : K p = K q)
    (h1 : |p.1 - q.1| < 1) (h2 : |p.2 - q.2| < 1) : p = q := by
  obtain ⟨m, n, rfl⟩ := hK.injective_mod p q h
  obtain rfl : m = 0 := int_eq_zero_of_abs_lt (by simpa using h1)
  obtain rfl : n = 0 := int_eq_zero_of_abs_lt (by simpa using h2)
  simp

/-- Periodic coordinates are a local diffeomorphism. -/
lemma isLocalDiffeomorph [IsManifold (𝓡 2) ∞ F] (hK : IsTorusChart K) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ K :=
  isLocalDiffeomorph_of_bijective_mfderiv hK.contMDiff hK.bijective_mfderiv

end IsTorusChart

/-- The band about the axis of periodic coordinates, reaching halfway to the next copy. -/
def IsTorusChart.band (K : ℝ × ℝ → F) (q : ℝ × ℝ) : F := K (q.1, Real.arctan q.2 / π)

namespace IsTorusChart

variable (hK : IsTorusChart K)
include hK

omit hK in
/-- A height of the band lies in the middle period. -/
lemma abs_arctan_div_pi_lt (s : ℝ) : |Real.arctan s / π| < 1 / 2 := by
  rw [abs_div, abs_of_pos Real.pi_pos, div_lt_iff₀ Real.pi_pos]
  exact (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan s, Real.arctan_lt_pi_div_two s⟩).trans_le
    (by linarith)

/-- The band is an annular band. -/
theorem isAnnularBand_band : IsAnnularBand (𝓡 2) (band K) := by
  have hd : ∀ q : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ => (q.1, Real.arctan q.2 / π))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((1 / (1 + q.2 ^ 2) / π) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := fun q =>
    hasFDerivAt_fst.prodMk
      (((Real.hasDerivAt_arctan q.2).div_const π).comp_hasFDerivAt q hasFDerivAt_snd)
  refine ⟨hK.contMDiff.comp (contDiff_fst.prodMk
    ((Real.contDiff_arctan.comp contDiff_snd).div_const π)).contMDiff,
    fun x s => hK.periodic_fst _ _, fun p q h => ?_, fun q => ?_⟩
  · obtain ⟨m, n, hmn⟩ := hK.injective_mod _ _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj hmn
    obtain rfl : n = 0 := int_eq_zero_of_abs_lt (by
      have a := abs_lt.1 (abs_arctan_div_pi_lt p.2)
      have b := abs_lt.1 (abs_arctan_div_pi_lt q.2)
      rw [abs_lt]; constructor <;> linarith)
    refine ⟨Real.arctan_injective ?_, m, h1⟩
    simpa [Real.pi_ne_zero] using h2.symm
  · show Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (K ∘ fun q : ℝ × ℝ => (q.1, Real.arctan q.2 / π)) q)
    rw [mfderiv_comp q (hK.contMDiff.mdifferentiableAt (by simp))
      (hd q).differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv (f := fun q : ℝ × ℝ => (q.1, Real.arctan q.2 / π)), (hd q).fderiv]
    have hk : 1 / (1 + q.2 ^ 2) / π ≠ 0 := by positivity
    refine (hK.bijective_mfderiv _).comp ⟨fun a b h => ?_, fun b =>
      ⟨(b.1, (1 / (1 + q.2 ^ 2) / π)⁻¹ * b.2), Prod.ext rfl (mul_inv_cancel_left₀ hk _)⟩⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (mul_left_cancel₀ hk h2)

omit hK [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- The core of the band is the axis. -/
lemma band_zero (t : ℝ) : band K (t, 0) = K (t, 0) := by simp [band]

omit hK in
/-- The heights of the seam: all of the open period, decreasing, radial near the last end. -/
lemma exists_seamHeight :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ X, deriv h X < 0) ∧ range h = Ioo 0 1 ∧
      ∀ X, 0 ≤ X → h X = Real.arctan (Real.exp (-X)) / π := by
  set h : ℝ → ℝ := fun X => Real.arctan (Real.exp (-X)) / π + Real.smoothTransition (-X) / 2
  have hpi := Real.pi_pos
  have hd : ∀ X, HasDerivAt h (1 / (1 + Real.exp (-X) ^ 2) * (Real.exp (-X) * -1) / π +
      deriv Real.smoothTransition (-X) * -1 / 2) X := fun X =>
    (((Real.hasDerivAt_exp _).comp X (hasDerivAt_neg X)).arctan.div_const π).fun_add
      ((((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp X
        (hasDerivAt_neg X)).div_const 2)
  have hneg : ∀ X, deriv h X < 0 := fun X => by
    rw [(hd X).deriv]
    have h1 : 0 ≤ deriv Real.smoothTransition (-X) := Real.smoothTransition.monotone.deriv_nonneg
    have h2 : 0 < 1 / (1 + Real.exp (-X) ^ 2) * Real.exp (-X) / π :=
      div_pos (mul_pos (by positivity) (Real.exp_pos _)) hpi
    have h3 : 1 / (1 + Real.exp (-X) ^ 2) * (Real.exp (-X) * -1) / π =
        -(1 / (1 + Real.exp (-X) ^ 2) * Real.exp (-X) / π) := by ring
    rw [h3]
    linarith
  have hb : ∀ X, h X ∈ Ioo (0 : ℝ) 1 := fun X => by
    have a1 := Real.arctan_pos.2 (Real.exp_pos (-X))
    have a2 : Real.arctan (Real.exp (-X)) / π < 1 / 2 := by
      rw [div_lt_iff₀ hpi]; linarith [Real.arctan_lt_pi_div_two (Real.exp (-X))]
    have a3 := Real.smoothTransition.nonneg (-X)
    have a4 := Real.smoothTransition.le_one (-X)
    have := div_pos a1 hpi
    simp only [h]
    constructor <;> linarith
  have hc : Continuous h :=
    (((Real.continuous_arctan.comp (Real.continuous_exp.comp continuous_neg)).div_const π).add
      ((Real.smoothTransition.continuous.comp continuous_neg).div_const 2))
  have ht : Tendsto h atTop (𝓝 0) := by
    have := (((Real.continuous_arctan.tendsto 0).comp
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)).div_const π)
    rw [Real.arctan_zero, zero_div] at this
    exact this.congr' ((eventually_ge_atTop 0).mono fun X hX => by
      simp [h, Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 hX)])
  have hbot : Tendsto h atBot (𝓝 1) := by
    have := ((((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)).div_const π).add_const (1 / 2 : ℝ))
    rw [show π / 2 / π + 1 / 2 = (1 : ℝ) by field_simp; ring] at this
    exact this.congr' ((eventually_le_atBot (-1)).mono fun X hX => by
      simp [h, Real.smoothTransition.one_of_one_le (show 1 ≤ -X by linarith)])
  refine ⟨h, ((Real.contDiff_arctan.comp (Real.contDiff_exp.comp contDiff_neg)).div_const π).add
    ((Real.smoothTransition.contDiff.comp contDiff_neg).div_const 2), hneg,
    (range_subset_iff.2 hb).antisymm fun y hy => ?_, fun X hX => by
      simp [h, Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 hX)]⟩
  exact mem_range_of_exists_le_of_exists_ge hc
    ((ht.eventually (gt_mem_nhds hy.1)).exists.imp fun X hX => hX.le)
    ((hbot.eventually (lt_mem_nhds hy.2)).exists.imp fun X hX => hX.le)

variable [T2Space F] {P : SimpleDiagram (𝓡 2) F} {b : Fin P.numComponents → ℝ × ℝ → F}

/-- **The seam.** For a diagram of one curve along the axis of periodic coordinates and the band
about this axis, the middle vertical of the square is a seam. -/
theorem exists_seam (hn : P.numComponents = 1) (hb : ∀ i, b i = band K)
    (hcore : ∀ i t, P.component i t = K (t, 0)) :
    ∃ S : Fin 1 → Seam P b, IsSeamFamily S ∧ ∀ k,
      (S k).axis = K '' ({1 / 2} ×ˢ Ioo 0 1) ∧
      range (S k).chart = K '' (Ioo (1 / 4) (3 / 4) ×ˢ Ioo 0 1) := by
  obtain ⟨h, hh, hh', hhr, hh0⟩ := exists_seamHeight
  have hpi := Real.pi_pos
  set a : ℝ → ℝ := fun Y => 1 / 2 + Real.arctan Y / (2 * π)
  have har : range a = Ioo (1 / 4 : ℝ) (3 / 4) := by
    ext y
    constructor
    · rintro ⟨Y, rfl⟩
      have := abs_lt.1 (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan Y, Real.arctan_lt_pi_div_two Y⟩)
      have e : Real.arctan Y / (2 * π) * (2 * π) = Real.arctan Y :=
        div_mul_cancel₀ _ (by positivity)
      simp only [a]
      constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      refine ⟨Real.tan ((y - 1 / 2) * (2 * π)), ?_⟩
      simp only [a]
      rw [Real.arctan_tan (by nlinarith) (by nlinarith)]
      field_simp
      ring
  set ψ : ℝ × ℝ → ℝ × ℝ := fun q => (a q.2, h q.1)
  have hψr : range ψ = Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ Ioo (0 : ℝ) 1 := by
    rw [← har, ← hhr]
    ext ⟨u, v⟩
    simp only [mem_range, mem_prod, ψ, Prod.mk.injEq, Prod.exists]
    exact ⟨fun ⟨X, Y, e1, e2⟩ => ⟨⟨Y, e1⟩, X, e2⟩, fun ⟨⟨Y, e1⟩, X, e2⟩ => ⟨X, Y, e1, e2⟩⟩
  have hψd : ∀ q, HasFDerivAt ψ (((1 / (1 + q.2 ^ 2) / (2 * π)) •
      ContinuousLinearMap.snd ℝ ℝ ℝ).prod (deriv h q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
    fun q => (((Real.hasDerivAt_arctan q.2).div_const (2 * π)).comp_hasFDerivAt q
      hasFDerivAt_snd |>.const_add (1 / 2)).prodMk
        ((hh.differentiable (by simp) q.1).hasDerivAt.comp_hasFDerivAt q hasFDerivAt_fst)
  have hψs : ContDiff ℝ ∞ ψ :=
    (contDiff_const.add ((Real.contDiff_arctan.comp contDiff_snd).div_const _)).prodMk
      (hh.comp contDiff_fst)
  have hanti : StrictAnti h := strictAnti_of_deriv_neg hh'
  have hψi : Injective ψ := fun p q e => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    refine Prod.ext (hanti.injective e2) (Real.arctan_injective ?_)
    have := add_left_cancel e1
    field_simp at this
    exact this
  set χ : ℝ × ℝ → F := K ∘ ψ
  have hχi : Injective χ := fun p q e => hψi (hK.eq_of_apply_eq e
    (by
      have hp := hψr.le (mem_range_self p)
      have hq := hψr.le (mem_range_self q)
      rw [abs_lt]; constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2])
    (by
      have hp := hψr.le (mem_range_self p)
      have hq := hψr.le (mem_range_self q)
      rw [abs_lt]; constructor <;> linarith [hp.2.1, hp.2.2, hq.2.1, hq.2.2]))
  have hχs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ χ := hK.contMDiff.comp hψs.contMDiff
  have hχd : ∀ q, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) χ q) := by
    intro q
    rw [mfderiv_comp q (hK.contMDiff.mdifferentiableAt (by simp))
      (hψd q).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv (f := ψ), (hψd q).fderiv]
    have h1 : 1 / (1 + q.2 ^ 2) / (2 * π) ≠ 0 := by positivity
    have h2 := (hh' q.1).ne
    refine (hK.bijective_mfderiv _).comp ⟨fun x y e => ?_, fun y =>
      ⟨((deriv h q.1)⁻¹ * y.2, (1 / (1 + q.2 ^ 2) / (2 * π))⁻¹ * y.1),
        Prod.ext (mul_inv_cancel_left₀ h1 _) (mul_inv_cancel_left₀ h2 _)⟩⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact Prod.ext (mul_left_cancel₀ h2 e2) (mul_left_cancel₀ h1 e1)
  have hχr : range χ = K '' (Ioo (1 / 4) (3 / 4) ×ˢ Ioo 0 1) := by rw [range_comp, hψr]
  have hχa : χ '' (univ ×ˢ {0}) = K '' ({1 / 2} ×ˢ Ioo 0 1) := by
    rw [image_comp, ← hhr]
    congr 1
    ext ⟨u, v⟩
    simp [ψ, a, eq_comm, and_comm]
  have hside : ∀ i t s, b i (t, s) = K (t, Real.arctan s / π) := fun i t s => by rw [hb]; rfl
  let i₀ : Fin P.numComponents := ⟨0, by omega⟩
  refine ⟨fun _ =>
    { chart := χ
      side := i₀
      sign := 1
      sign_eq := .inl rfl
      isOpenEmbedding := .of_continuous_injective_isOpenMap hχs.continuous hχi
        (isLocalDiffeomorph_of_bijective_mfderiv hχs hχd).isOpenMap
      contMDiff := hχs
      bijective_mfderiv := hχd
      disjoint_support := ?_
      apply_end := fun X Y hX => ?_
      closure_axis := ?_
      fract_mem := fun i t s hs e => ?_
      axis_radial := fun i t s s' _ _ hss e => ?_
      axis_end := fun t s _ e => ?_ }, ⟨?_, ?_⟩, fun _ => ⟨hχa, hχr⟩⟩
  · rw [hχr, disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ hs
    obtain ⟨i, t, e⟩ := mem_iUnion.1 hs
    rw [hcore] at e
    obtain ⟨m, n, hmn⟩ := hK.injective_mod _ _ e
    have hqn : q.2 = n := by simpa using congrArg Prod.snd hmn
    obtain rfl : n = 0 := int_eq_zero_of_abs_lt (by
      rw [abs_lt]; constructor <;> linarith [hq.2.1, hq.2.2])
    exact hq.2.1.ne' (by simpa using hqn)
  · simp [χ, ψ, a, hside, hh0 X hX]
  · rw [hχa]
    refine (closure_minimal ?_ ((isCompact_singleton.prod isCompact_Icc).image
      hK.contMDiff.continuous).isClosed).trans (?_ : K '' ({(1 / 2 : ℝ)} ×ˢ Icc (0 : ℝ) 1) ⊆ _)
    · exact image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)
    rintro _ ⟨⟨u, v⟩, ⟨rfl, hv⟩, rfl⟩
    rcases eq_or_lt_of_le hv.1 with rfl | h0
    · exact .inr (mem_iUnion.2 ⟨i₀, (1 / 2, 0), ⟨by norm_num, rfl⟩, by simp [hside]⟩)
    rcases eq_or_lt_of_le hv.2 with rfl | h1
    · refine .inr (mem_iUnion.2 ⟨i₀, (1 / 2, 0), ⟨by norm_num, rfl⟩, ?_⟩)
      rw [hside, Real.arctan_zero, zero_div, ← hK.periodic_snd, zero_add]
    · exact .inl ⟨(1 / 2, v), ⟨rfl, h0, h1⟩, rfl⟩
  · rw [hχr] at e
    obtain ⟨q, hq, e⟩ := e
    rw [hside] at e
    obtain ⟨m, n, hmn⟩ := hK.injective_mod _ _ e
    obtain ⟨ht, -⟩ := Prod.mk.inj hmn
    rw [ht, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩]
    exact ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
  · rw [hχa] at e ⊢
    obtain ⟨⟨u, v⟩, ⟨rfl, hv⟩, e⟩ := e
    rw [hside] at e ⊢
    obtain ⟨m, n, hmn⟩ := hK.injective_mod _ _ e
    obtain ⟨ht, hv'⟩ := Prod.mk.inj hmn
    have hs0 : Real.arctan s' / π ≠ 0 := by
      refine div_ne_zero (fun h0 => ?_) hpi.ne'
      rw [Real.arctan_eq_zero_iff] at h0
      simp [h0] at hss
    obtain ⟨n', hn'⟩ : ∃ n' : ℤ, Real.arctan s' / π + n' ∈ Ioo (0 : ℝ) 1 := by
      obtain ⟨h1, h2⟩ := abs_lt.1 (abs_arctan_div_pi_lt s')
      rcases lt_or_gt_of_ne hs0 with h' | h'
      · exact ⟨1, by push_cast; constructor <;> linarith⟩
      · exact ⟨0, by push_cast; constructor <;> linarith⟩
    refine ⟨(1 / 2, Real.arctan s' / π + n'), ⟨rfl, hn'⟩, ?_⟩
    rw [ht]
    have h1 := hK.apply_add 0 n' (1 / 2) (Real.arctan s' / π)
    have h2 := hK.apply_add m 0 (1 / 2) (Real.arctan s' / π)
    simp only [Int.cast_zero, add_zero] at h1 h2
    rw [h1, h2]
  · rw [hχa] at e
    obtain ⟨⟨u, v⟩, ⟨rfl, -⟩, e⟩ := e
    rw [hside] at e
    obtain ⟨m, n, hmn⟩ := hK.injective_mod _ _ e
    rw [(Prod.mk.inj hmn).1, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩]
  · intro k l hkl
    exact absurd (Subsingleton.elim k l) hkl
  · intro k l hkl
    exact absurd (Subsingleton.elim l k) hkl

end IsTorusChart

end Canon

end
