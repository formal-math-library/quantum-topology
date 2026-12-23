/-
The three curves of a block of a stabilising diagram in the chart of its annulus.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Trisection.Proofs.Loose.Chart
import Canon.Trisection.Proofs.Loose.SlideBand

/-!
# The curves of a block

A curve that meets an annulus in one arc across it crosses the two boundary circles, run in the
same direction, from the same side at one and the other: in one cyclic order of the two curves
at the first crossing and in the opposite one at the second, the frames are positive and negative.

## Main results

* `HandleCalculus.exists_blockCurves`.
-/

open Set Function Filter Module Metric Canon Canon.CodeValue
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace HandleCalculus

variable {F : Type} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {A : Circle × ℝ → F}

/-- The annulus read by the angle in turns and the height. -/
def turnChart (A : Circle × ℝ → F) (q : ℝ × ℝ) : F :=
  A (Circle.exp (2 * π * q.1), q.2)

omit [T2Space F] in
/-- It is a local diffeomorphism over the annulus. -/
theorem isLocalDiffeomorphAt_turnChart
    (hA : IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ A (univ ×ˢ Icc (0 : ℝ) 1)) {q : ℝ × ℝ}
    (hq : q.2 ∈ Icc (0 : ℝ) 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (turnChart A) q := by
  have h₁ : IsLocalDiffeomorph (𝓘(ℝ).prod 𝓘(ℝ)) ((𝓡 1).prod 𝓘(ℝ)) ∞
      (Prod.map (fun s => Circle.exp (2 * π * s)) id : ℝ × ℝ → Circle × ℝ) :=
    (Manifold.isLocalDiffeomorph_circleExp_mul (by positivity)).prodMap
      (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph
  have h := (h₁ q).comp (𝓡 2) F (hA ⟨(Circle.exp (2 * π * q.1), q.2), mem_univ _, hq⟩)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h

omit [T2Space F] in
/-- Its differential is bijective there. -/
theorem bijective_differential_turnChart
    (hA : IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ A (univ ×ˢ Icc (0 : ℝ) 1)) {q : ℝ × ℝ}
    (hq : q.2 ∈ Icc (0 : ℝ) 1) :
    Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (turnChart A) q) :=
  ((isLocalDiffeomorphAt_turnChart hA hq).mfderivToContinuousLinearEquiv (by simp)).bijective

omit [T2Space F] in
/-- The circle at one height, run once in either direction. -/
theorem exists_circleCurve
    (hA : IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ A (univ ×ˢ Icc (0 : ℝ) 1))
    (hAi : InjOn A (univ ×ˢ Icc (0 : ℝ) 1)) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) (σ : ℤˣ) :
    ∃ p : SimpleClosedCurve (𝓡 2) F, (∀ u, p u = turnChart A (((σ : ℤ) : ℝ) * u, h)) ∧
      p.range = range (fun w => A (w, h)) ∧
      p.velocity 0 = differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (turnChart A) (0, h) ((σ : ℤ), 0) := by
  have hσ : ((σ : ℤ) : ℝ) = 1 ∨ ((σ : ℤ) : ℝ) = -1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have hsq : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by rcases hσ with e | e <;> rw [e] <;> norm_num
  have hd : ∀ u : ℝ, HasFDerivAt (fun u : ℝ => (((σ : ℤ) : ℝ) * u, h))
      (ContinuousLinearMap.toSpanSingleton ℝ (((σ : ℤ) : ℝ), (0 : ℝ))) u := fun u =>
    (((hasDerivAt_id u).const_mul _).prodMk (hasDerivAt_const u h)).hasFDerivAt.congr_fderiv
      (by simp)
  have hv : ∀ u, (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun u => turnChart A (((σ : ℤ) : ℝ) * u, h)) u) 1 =
      differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (turnChart A) (((σ : ℤ) : ℝ) * u, h) ((σ : ℤ), 0) :=
    fun u => by
    have hc := mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) u (g := turnChart A)
      (f := fun u : ℝ => (((σ : ℤ) : ℝ) * u, h))
      ((isLocalDiffeomorphAt_turnChart hA (q := (((σ : ℤ) : ℝ) * u, h)) hh).mdifferentiableAt
        (by simp)) (hd u).differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, (hd u).fderiv] at hc
    refine (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) hc).trans ?_
    exact congrArg (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (turnChart A) (((σ : ℤ) : ℝ) * u, h))
      (one_smul ℝ _)
  refine ⟨{ toFun := fun u => turnChart A (((σ : ℤ) : ℝ) * u, h)
            contMDiff_toFun := fun u => ?_
            periodic := fun u => ?_
            injective_mod := fun s t e => ?_
            immersion := fun u e => ?_ }, fun _ => rfl, ?_, ?_⟩
  · have hlin : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun u : ℝ => (((σ : ℤ) : ℝ) * u, h) :=
      ((contDiff_const.mul contDiff_id).prodMk contDiff_const).contMDiff
    exact ContMDiffAt.comp (g := turnChart A) (f := fun u : ℝ => (((σ : ℤ) : ℝ) * u, h)) u
      (isLocalDiffeomorphAt_turnChart hA (q := (((σ : ℤ) : ℝ) * u, h)) hh).contMDiffAt
      hlin.contMDiffAt
  · show A (Circle.exp (2 * π * (((σ : ℤ) : ℝ) * (u + 1))), h) =
      A (Circle.exp (2 * π * (((σ : ℤ) : ℝ) * u)), h)
    congr 2
    rw [show 2 * π * (((σ : ℤ) : ℝ) * (u + 1)) =
      2 * π * (((σ : ℤ) : ℝ) * u) + ((σ : ℤ) : ℝ) * (2 * π) by ring]
    exact (Circle.periodic_exp.int_mul (σ : ℤ)) _
  · have := congrArg Prod.fst (hAi ⟨mem_univ _, hh⟩ ⟨mem_univ _, hh⟩ e)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 this
    refine ⟨-((σ : ℤ) * m), ?_⟩
    have hm' : ((σ : ℤ) : ℝ) * s = ((σ : ℤ) : ℝ) * t + m := by
      have h2 : (0 : ℝ) < 2 * π := by positivity
      nlinarith [hm, h2]
    push_cast
    linear_combination (-((σ : ℤ) : ℝ)) * hm' + (s - t) * hsq
  · have := congrArg Prod.fst ((bijective_differential_turnChart hA
      (q := (((σ : ℤ) : ℝ) * u, h)) hh).1 (((hv u).symm.trans e).trans (map_zero _).symm))
    simp at this
  · refine subset_antisymm (range_subset_iff.2 fun u => ⟨_, rfl⟩) (range_subset_iff.2 fun w => ?_)
    obtain ⟨x, rfl⟩ := Circle.exp_surjective w
    refine ⟨((σ : ℤ) : ℝ) * (x / (2 * π)), ?_⟩
    show A (Circle.exp (2 * π * (((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * (x / (2 * π))))), h) = _
    rw [← mul_assoc ((σ : ℤ) : ℝ), hsq, one_mul]
    congr 3
    field_simp
  · refine (hv 0).trans ?_
    rw [mul_zero]

omit [T2Space F] in
/-- At an end of an arc up the middle of the chart the velocity is vertical and points as the
arc goes. -/
theorem exists_velocity_of_segment
    (hA : IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ A (univ ×ˢ Icc (0 : ℝ) 1))
    (m : SimpleClosedCurve (𝓡 2) F) {t h : ℝ} {S : Set ℝ} {H : ℝ → ℝ}
    (hS : UniqueDiffWithinAt ℝ S t) (hHc : ContinuousWithinAt H S t) (hH : H t = h)
    (hh : h ∈ Icc (0 : ℝ) 1) (hseg : ∀ᶠ u in 𝓝[S] t, turnChart A (0, H u) = m u)
    (hmt : turnChart A (0, h) = m t) :
    ∃ c : ℝ, c ≠ 0 ∧ HasDerivWithinAt H c S t ∧
      m.velocity t = differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (turnChart A) (0, h) (0, c) := by
  have hψ := isLocalDiffeomorphAt_turnChart hA (q := (0, h)) hh
  set g := hψ.localInverse
  have hsrc : ∀ᶠ u in 𝓝 t, m u ∈ g.source :=
    m.contMDiff_toFun.continuous.continuousAt.preimage_mem_nhds
      (g.open_source.mem_nhds (hmt ▸ hψ.localInverse_mem_source))
  have hgm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun u => g (m u)) t :=
    ((hψ.contmdiffOn_localInverse (m t) (hmt ▸ hψ.localInverse_mem_source)).contMDiffAt
      (g.open_source.mem_nhds (hmt ▸ hψ.localInverse_mem_source))).comp t (m.contMDiff_toFun t)
  have hdiff : DifferentiableAt ℝ (fun u => g (m u)) t :=
    mdifferentiableAt_iff_differentiableAt.1 (hgm.mdifferentiableAt (by simp))
  have hgt : g (m t) = (0, h) := by
    rw [← hmt]
    exact hψ.localInverse_left_inv hψ.localInverse_mem_target
  have htarget : ∀ᶠ u in 𝓝[S] t, ((0 : ℝ), H u) ∈ g.target :=
    (continuousWithinAt_const.prodMk hHc).preimage_mem_nhdsWithin
      (g.open_target.mem_nhds (hH.symm ▸ hψ.localInverse_mem_target))
  have heq : ∀ᶠ u in 𝓝[S] t, g (m u) = (0, H u) := by
    filter_upwards [htarget, hseg] with u hu hum
    rw [← hum]
    exact hψ.localInverse_left_inv hu
  set d := deriv (fun u => g (m u)) t
  have hd : HasDerivWithinAt (fun u => ((0 : ℝ), H u)) d S t :=
    hdiff.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq (heq.mono fun u hu => hu.symm)
      (by rw [hgt, hH])
  have h1 : d.1 = 0 := hS.eq_deriv S
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd)
    (hasDerivWithinAt_const t S (0 : ℝ))
  have h2 : HasDerivWithinAt H d.2 S t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd
  have hvel : m.velocity t =
      differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (turnChart A) (0, h) (0, d.2) := by
    have hev : ∀ᶠ u in 𝓝 t, turnChart A ((g (m u)).1, (g (m u)).2) = m u :=
      hsrc.mono fun u hu => hψ.localInverse_right_inv hu
    have hfst : HasDerivAt (fun u => (g (m u)).1) d.1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
    have hsnd : HasDerivAt (fun u => (g (m u)).2) d.2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
    have := velocity_eq_of_chart (κ := turnChart A) hev hfst.differentiableAt
      hsnd.differentiableAt (by rw [hgt]; exact hψ.contMDiffAt)
    rw [hfst.deriv, hsnd.deriv, h1, hgt] at this
    exact this
  refine ⟨d.2, fun h0 => m.immersion t ?_, h2, hvel⟩
  rw [h0] at hvel
  exact hvel.trans (map_zero _)

/-- A function on the right of a point above its value there has no negative derivative. -/
theorem nonneg_of_hasDerivWithinAt_Ici {H : ℝ → ℝ} {t c : ℝ}
    (h : HasDerivWithinAt H c (Ici t) t) (hle : ∀ᶠ u in 𝓝[>] t, H t ≤ H u) : 0 ≤ c := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at h
  refine ge_of_tendsto h ?_
  filter_upwards [hle, self_mem_nhdsWithin] with u hu hut
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 (le_of_lt hut))

/-- A function on the left of a point below its value there has no negative derivative. -/
theorem nonneg_of_hasDerivWithinAt_Iic {H : ℝ → ℝ} {t c : ℝ}
    (h : HasDerivWithinAt H c (Iic t) t) (hle : ∀ᶠ u in 𝓝[<] t, H u ≤ H t) : 0 ≤ c := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_right] at h
  refine ge_of_tendsto h ?_
  filter_upwards [hle, self_mem_nhdsWithin] with u hu hut
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.2 hu) (sub_nonpos.2 (le_of_lt hut))

/-- The curve meets the annulus in one interval of times, at whose ends it is at the two
boundary circles. -/
theorem exists_arcTimes
    (hA : IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ A (univ ×ˢ Icc (0 : ℝ) 1))
    (hAi : InjOn A (univ ×ˢ Icc (0 : ℝ) 1)) (m : SimpleClosedCurve (𝓡 2) F)
    (hm : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ m.range = A '' ({1} ×ˢ Icc (0 : ℝ) 1)) :
    ∃ (t₀ t₁ : ℝ) (H : ℝ → ℝ), t₀ < t₁ ∧ t₁ < t₀ + 1 ∧ ContinuousOn H (Icc t₀ t₁) ∧
      MapsTo H (Icc t₀ t₁) (Icc 0 1) ∧ (∀ u ∈ Icc t₀ t₁, turnChart A (0, H u) = m u) ∧
      ((H t₀ = 0 ∧ H t₁ = 1) ∨ (H t₀ = 1 ∧ H t₁ = 0)) := by
  have hψ0 : ∀ h, turnChart A (0, h) = A (1, h) := fun h => by simp [turnChart]
  set e : Icc (0 : ℝ) 1 → F := fun h => turnChart A (0, h) with he
  have hec : Continuous e := continuous_iff_continuousAt.2 fun h =>
    (isLocalDiffeomorphAt_turnChart hA (q := (0, h.1)) h.2).contMDiffAt.continuousAt.comp
      (f := fun h : Icc (0 : ℝ) 1 => ((0 : ℝ), (h : ℝ)))
      (continuous_const.prodMk continuous_subtype_val).continuousAt
  have hei : Injective e := fun a b hab => by
    rw [he] at hab
    simp only [hψ0] at hab
    exact Subtype.ext (congrArg Prod.snd (hAi ⟨mem_univ _, a.2⟩ ⟨mem_univ _, b.2⟩ hab))
  have hseg : ∀ z, z ∈ range e ↔ z ∈ A '' ({1} ×ˢ Icc (0 : ℝ) 1) := fun z =>
    ⟨fun ⟨h, hh⟩ => ⟨(1, h), ⟨rfl, h.2⟩, by rw [← hh, he]; exact (hψ0 h).symm⟩,
      fun ⟨⟨w, h⟩, ⟨(hw : w = 1), hh⟩, hz⟩ => ⟨⟨h, hh⟩, by rw [← hz, hw, he]; exact hψ0 h⟩⟩
  classical
  set K : Set ℝ := {u | m u ∈ range e}
  let H₀ : ℝ → Icc (0 : ℝ) 1 := fun u =>
    if h : m u ∈ range e then h.choose else ⟨0, le_rfl, zero_le_one⟩
  have hH₀ : ∀ u ∈ K, e (H₀ u) = m u := fun u hu => by
    simp only [H₀, dif_pos (show m u ∈ range e from hu)]
    exact (show m u ∈ range e from hu).choose_spec
  let H : ℝ → ℝ := fun u => H₀ u
  have hHc : ContinuousOn H K := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_subtype_val.comp ((hec.isClosedEmbedding hei).isInducing.continuous_iff.2
      ((m.contMDiff_toFun.continuous.comp continuous_subtype_val).congr fun u => ?_))
    exact (hH₀ u.1 u.2).symm
  have hval : ∀ u ∈ K, turnChart A (0, H u) = m u := hH₀
  have hHmem : ∀ u, H u ∈ Icc (0 : ℝ) 1 := fun u => (H₀ u).2
  have hper : ∀ u, u + 1 ∈ K ↔ u ∈ K := fun u => by
    show m.toFun (u + 1) ∈ range e ↔ m.toFun u ∈ range e
    rw [m.periodic u]
  -- some time is off the annulus
  obtain ⟨a, ha⟩ : ∃ a, a ∉ K := by
    by_contra! hall
    have hc : Continuous H := continuousOn_univ.1 (hHc.mono fun u _ => hall u)
    have hp : Periodic H 1 := fun u => congrArg Subtype.val
      (hei ((hH₀ _ (hall (u + 1))).trans ((m.periodic u).trans (hH₀ _ (hall u)).symm)))
    obtain ⟨u, -, hu⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
      hc.continuousOn
    have hmin : IsLocalMin H u := Eventually.of_forall fun v => by
      obtain ⟨w, hw, e⟩ := hp.exists_mem_Ico₀ one_pos v
      exact e ▸ hu ⟨hw.1, hw.2.le⟩
    obtain ⟨c, hc0, hd, -⟩ := exists_velocity_of_segment hA m (t := u) (S := univ) (H := H)
      uniqueDiffWithinAt_univ hc.continuousWithinAt rfl (hHmem u)
      (Eventually.of_forall fun v => hval v (hall v)) (hval u (hall u))
    exact hc0 (hmin.hasDerivAt_eq_zero (hasDerivWithinAt_univ.1 hd))
  -- the times in one period
  set J : Set ℝ := Icc a (a + 1) ∩ K
  have hJI : J ⊆ Ioo a (a + 1) := fun u ⟨hu, hK⟩ =>
    ⟨hu.1.lt_of_ne fun e => ha (e ▸ hK), hu.2.lt_of_ne fun e => ha ((hper a).1 (e ▸ hK))⟩
  have hJc : IsCompact J := isCompact_Icc.inter_right
    ((hec.isClosedEmbedding hei).isClosed_range.preimage m.contMDiff_toFun.continuous)
  have hsurj : ∀ h : Icc (0 : ℝ) 1, ∃ u ∈ J, H₀ u = h := fun h => by
    obtain ⟨v, hv⟩ := (hm.ge ((hseg _).1 (mem_range_self h))).2
    obtain ⟨u, hu, e'⟩ := m.periodic.exists_mem_Ico one_pos v a
    have huK : u ∈ K := ⟨h, hv.symm.trans e'⟩
    exact ⟨u, ⟨⟨hu.1, hu.2.le⟩, huK⟩, hei ((hH₀ u huK).trans (e'.symm.trans hv))⟩
  have hbij : Bijective fun u : J => H₀ u.1 := by
    refine ⟨fun u v e' => Subtype.ext ?_, fun h => ?_⟩
    · refine m.injOn_Ico a ⟨(hJI u.2).1.le, (hJI u.2).2⟩ ⟨(hJI v.2).1.le, (hJI v.2).2⟩ ?_
      rw [← hH₀ _ u.2.2, ← hH₀ _ v.2.2]
      exact congrArg e e'
    · obtain ⟨u, hu, e'⟩ := hsurj h
      exact ⟨⟨u, hu⟩, e'⟩
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJc
  let Φ : J ≃ₜ Icc (0 : ℝ) 1 := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ hbij)
    (((hHc.mono inter_subset_right).domRestrict).subtype_mk fun u => hHmem u.1)
  have hJne : J.Nonempty := ⟨_, (hsurj ⟨0, le_rfl, zero_le_one⟩).choose_spec.1⟩
  have hJconn : IsConnected J := by
    have : ConnectedSpace (Icc (0 : ℝ) 1) :=
      Subtype.connectedSpace (isConnected_Icc zero_le_one)
    have : ConnectedSpace J := Φ.symm.surjective.connectedSpace Φ.symm.continuous
    exact isConnected_iff_connectedSpace.2 this
  set t₀ := sInf J
  set t₁ := sSup J
  have hJIcc : J = Icc t₀ t₁ := eq_Icc_of_connected_compact hJconn hJc
  have hle : t₀ ≤ t₁ := nonempty_Icc.1 (hJIcc ▸ hJne)
  have h₀ : t₀ ∈ J := hJIcc ▸ left_mem_Icc.2 hle
  have h₁ : t₁ ∈ J := hJIcc ▸ right_mem_Icc.2 hle
  -- at the ends the curve is at a boundary circle
  have hend : ∀ u ∈ J, H u ∈ Ioo (0 : ℝ) 1 → ∀ᶠ v in 𝓝 u, v ∈ J := fun u hu hHu => by
    have hψ := isLocalDiffeomorphAt_turnChart hA (q := (0, H u)) (Ioo_subset_Icc_self hHu)
    set g := hψ.localInverse
    have hmu : turnChart A (0, H u) = m u := hval u hu.2
    have hsrc : g.source ∈ 𝓝 (m u) :=
      g.open_source.mem_nhds (hmu ▸ hψ.localInverse_mem_source)
    have hgc : ContinuousAt (fun v => (g (m v)).2) u :=
      continuousAt_snd.comp (((hψ.contmdiffOn_localInverse.continuousOn).continuousAt hsrc).comp
        m.contMDiff_toFun.continuous.continuousAt)
    have hgu : (g (m u)).2 = H u := by
      rw [← hmu]
      exact congrArg Prod.snd (hψ.localInverse_left_inv hψ.localInverse_mem_target)
    filter_upwards [m.contMDiff_toFun.continuous.continuousAt.preimage_mem_nhds hsrc,
      hgc.preimage_mem_nhds (Icc_mem_nhds (hgu.symm ▸ hHu.1) (hgu.symm ▸ hHu.2)),
      Ioo_mem_nhds (hJI hu).1 (hJI hu).2] with v hv hv₂ hv₃
    refine ⟨Ioo_subset_Icc_self hv₃, (hseg _).2 ?_⟩
    rw [← hm]
    exact ⟨⟨(Circle.exp (2 * π * (g (m v)).1), (g (m v)).2), ⟨mem_univ _, hv₂⟩,
      hψ.localInverse_right_inv hv⟩, mem_range_self v⟩
  have hbd : ∀ u ∈ J, (u = t₀ ∨ u = t₁) → H u = 0 ∨ H u = 1 := fun u hu hut => by
    by_contra! hne
    have hev := hend u hu ⟨(hHmem u).1.lt_of_ne (Ne.symm hne.1), (hHmem u).2.lt_of_ne hne.2⟩
    rcases hut with rfl | rfl
    · obtain ⟨v, hv, hvt⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (a := t₀) (s := Iio t₀))).exists
      exact (hJIcc ▸ hv : v ∈ Icc t₀ t₁).1.not_gt hvt
    · obtain ⟨v, hv, hvt⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (a := t₁) (s := Ioi t₁))).exists
      exact (hJIcc ▸ hv : v ∈ Icc t₀ t₁).2.not_gt hvt
  have hHinj : ∀ u ∈ J, ∀ v ∈ J, H u = H v → u = v := fun u hu v hv e' =>
    congrArg Subtype.val (hbij.1 (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) (Subtype.ext e'))
  have hlt : t₀ < t₁ := hle.lt_of_ne fun e' => by
    obtain ⟨u, hu, hu0⟩ := hsurj ⟨0, le_rfl, zero_le_one⟩
    obtain ⟨v, hv, hv1⟩ := hsurj ⟨1, zero_le_one, le_rfl⟩
    rw [hJIcc, e', Icc_self, mem_singleton_iff] at hu hv
    exact zero_ne_one (congrArg Subtype.val (hu0.symm.trans ((congrArg H₀ (hu.trans hv.symm)).trans
      hv1)))
  refine ⟨t₀, t₁, H, hlt, ?_, hHc.mono (hJIcc ▸ inter_subset_right), fun u _ => hHmem u,
    fun u hu => hval u (hJIcc ▸ hu : u ∈ J).2, ?_⟩
  · have := (hJI h₀).1
    have := (hJI h₁).2
    linarith
  · rcases hbd t₀ h₀ (.inl rfl) with e₀ | e₀ <;> rcases hbd t₁ h₁ (.inr rfl) with e₁ | e₁
    exacts [absurd (hHinj _ h₀ _ h₁ (e₀.trans e₁.symm)) hlt.ne, .inl ⟨e₀, e₁⟩, .inr ⟨e₀, e₁⟩,
      absurd (hHinj _ h₀ _ h₁ (e₀.trans e₁.symm)) hlt.ne]

variable [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] in
/-- The sign of a product does not see a factor of one sign. -/
theorem mul_pos_iff_of_same_sign {x c c' : ℝ} (hc : c ≠ 0) (hc' : c' ≠ 0)
    (hs : (0 ≤ c ∧ 0 ≤ c') ∨ (c ≤ 0 ∧ c' ≤ 0)) : 0 < x * c ↔ 0 < x * c' := by
  rcases hs with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [mul_pos_iff_of_pos_right (h.lt_of_ne' hc), mul_pos_iff_of_pos_right (h'.lt_of_ne' hc')]
  · have hn := h.lt_of_ne hc
    have hn' := h'.lt_of_ne hc'
    constructor <;> intro hx <;> nlinarith [mul_pos_of_neg_of_neg hn hn']

/-- The curves of a block: the crossing curve and the two circles with their crossings and
signs. -/
theorem exists_blockCurves (o : ManifoldOrientation (𝓡 2) F)
    (hA : IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ A (univ ×ˢ Icc (0 : ℝ) 1))
    (hAi : InjOn A (univ ×ˢ Icc (0 : ℝ) 1)) (m : SimpleClosedCurve (𝓡 2) F)
    (hm : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ m.range = A '' ({1} ×ˢ Icc (0 : ℝ) 1)) :
    ∃ (p q : SimpleClosedCurve (𝓡 2) F) (t t' : ℝ), p.range = range (fun w => A (w, 0)) ∧
      q.range = range (fun w => A (w, 1)) ∧ |t - t'| < 1 ∧ p 0 = A (1, 0) ∧ q 0 = A (1, 1) ∧
      m t = A (1, 0) ∧ m t' = A (1, 1) ∧
      IsPositivePair o (A (1, 0)) (m.velocity t) (p.velocity 0) ∧
      ¬IsPositivePair o (A (1, 1)) (q.velocity 0) (m.velocity t') := by
  obtain ⟨t₀, t₁, H, hlt, hlt1, hHc, hmaps, hval, hends⟩ := exists_arcTimes hA hAi m hm
  have hψ0 : ∀ h, turnChart A (0, h) = A (1, h) := fun h => by simp [turnChart]
  have m0 := left_mem_Icc.2 hlt.le
  have m1 := right_mem_Icc.2 hlt.le
  have hr : Icc t₀ t₁ ∈ 𝓝[Ici t₀] t₀ := Icc_mem_nhdsGE hlt
  have hl : Icc t₀ t₁ ∈ 𝓝[Iic t₁] t₁ := Icc_mem_nhdsLE hlt
  obtain ⟨c₀, hc₀, hd₀, hv₀⟩ := exists_velocity_of_segment hA m (S := Ici t₀) (H := H)
    (uniqueDiffWithinAt_Ici t₀) ((hHc t₀ m0).mono_of_mem_nhdsWithin hr) rfl (hmaps m0)
    (eventually_of_mem hr hval) (hval t₀ m0)
  obtain ⟨c₁, hc₁, hd₁, hv₁⟩ := exists_velocity_of_segment hA m (S := Iic t₁) (H := H)
    (uniqueDiffWithinAt_Iic t₁) ((hHc t₁ m1).mono_of_mem_nhdsWithin hl) rfl (hmaps m1)
    (eventually_of_mem hl hval) (hval t₁ m1)
  have hr' : ∀ᶠ u in 𝓝[>] t₀, H u ∈ Icc (0 : ℝ) 1 :=
    eventually_of_mem (Icc_mem_nhdsGT hlt) fun u hu => hmaps hu
  have hl' : ∀ᶠ u in 𝓝[<] t₁, H u ∈ Icc (0 : ℝ) 1 :=
    eventually_of_mem (Icc_mem_nhdsLT hlt) fun u hu => hmaps hu
  have hsame : (0 ≤ c₀ ∧ 0 ≤ c₁) ∨ (c₀ ≤ 0 ∧ c₁ ≤ 0) := by
    rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
    · exact .inl ⟨nonneg_of_hasDerivWithinAt_Ici hd₀ (hr'.mono fun u hu => e₀ ▸ hu.1),
        nonneg_of_hasDerivWithinAt_Iic hd₁ (hl'.mono fun u hu => e₁ ▸ hu.2)⟩
    · exact .inr ⟨neg_nonneg.1 (nonneg_of_hasDerivWithinAt_Ici hd₀.neg
        (hr'.mono fun u hu => neg_le_neg (e₀ ▸ hu.2))),
        neg_nonneg.1 (nonneg_of_hasDerivWithinAt_Iic hd₁.neg
          (hl'.mono fun u hu => neg_le_neg (e₁ ▸ hu.1)))⟩
  -- the times at the two circles
  obtain ⟨t, t', c, c', hc, hc', hcc, htt, hv, hv', hmt, hmt'⟩ :
      ∃ t t' c c', c ≠ 0 ∧ c' ≠ 0 ∧ ((0 ≤ c ∧ 0 ≤ c') ∨ (c ≤ 0 ∧ c' ≤ 0)) ∧ |t - t'| < 1 ∧
        m.velocity t = differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (turnChart A) (0, 0) (0, c) ∧
        m.velocity t' = differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (turnChart A) (0, 1) (0, c') ∧
        m t = A (1, 0) ∧ m t' = A (1, 1) := by
    rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
    · exact ⟨t₀, t₁, c₀, c₁, hc₀, hc₁, hsame, abs_lt.2 ⟨by linarith, by linarith⟩,
        e₀ ▸ hv₀, e₁ ▸ hv₁, by rw [← hval t₀ m0, e₀, hψ0], by rw [← hval t₁ m1, e₁, hψ0]⟩
    · exact ⟨t₁, t₀, c₁, c₀, hc₁, hc₀, hsame.imp And.symm And.symm,
        abs_lt.2 ⟨by linarith, by linarith⟩, e₁ ▸ hv₁, e₀ ▸ hv₀,
        by rw [← hval t₁ m1, e₁, hψ0], by rw [← hval t₀ m0, e₀, hψ0]⟩
  obtain ⟨χ, hχ⟩ := exists_chartSign o (κ := turnChart A) (s := univ ×ˢ Icc (0 : ℝ) 1)
    (isPreconnected_univ.prod isPreconnected_Icc) ⟨(0, 0), mem_univ _, le_rfl, zero_le_one⟩
    (fun q hq => (isLocalDiffeomorphAt_turnChart hA hq.2).contMDiffAt)
    fun q hq => bijective_differential_turnChart hA hq.2
  let σ : ℤˣ := if 0 < ((χ : ℤ) : ℝ) * c then -1 else 1
  obtain ⟨p, hp, hpr, hpv⟩ := exists_circleCurve hA hAi (left_mem_Icc.2 zero_le_one) σ
  obtain ⟨q, hq, hqr, hqv⟩ := exists_circleCurve hA hAi (right_mem_Icc.2 zero_le_one) σ
  have hχ0 : ((χ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast χ.ne_zero
  have hσ : 0 < -(((χ : ℤ) : ℝ) * c * ((σ : ℤ) : ℝ)) := by
    simp only [σ]
    split_ifs with hpos
    · simpa using hpos
    · simpa using lt_of_le_of_ne (not_lt.1 hpos) (mul_ne_zero hχ0 hc)
  refine ⟨p, q, t, t', hpr, hqr, htt, by rw [hp, mul_zero, hψ0], by rw [hq, mul_zero, hψ0], hmt,
    hmt', ?_, ?_⟩
  · rw [← hψ0, hv, hpv, hχ (0, 0) ⟨mem_univ _, le_rfl, zero_le_one⟩]
    simp only [Link.planeCross]
    linarith
  · rw [← hψ0, hv', hqv, hχ (0, 1) ⟨mem_univ _, zero_le_one, le_rfl⟩]
    simp only [Link.planeCross, mul_zero, sub_zero]
    rw [← mul_assoc, ← mul_pos_iff_of_same_sign hc hc' hcc]
    linarith

end HandleCalculus

end
