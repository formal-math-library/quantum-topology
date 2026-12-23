import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PushFamily
import Canon.Other.Proofs.Lemmas.Skein.Positivity.SpiralBand
import Canon.Other.Proofs.Lemmas.Skein.Torus.Squash

/-!
# A band round a simple loop

A simple loop in the free points of a marked surface is the middle line of a band: a family that
leaves the loop transversely is, for small times, an immersion that is injective modulo the period.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- Independent vectors of the plane have non-zero determinant. -/
lemma frameDet_ne_zero_of_linearIndependent {v w : EuclideanSpace ℝ (Fin 2)}
    (h : LinearIndependent ℝ ![v, w]) : frameDet v w ≠ 0 := fun hd => by
  simp only [frameDet] at hd
  obtain ⟨-, hb⟩ := LinearIndependent.pair_iff.1 h (w 0) (-v 0)
    (plane_ext (by simp; ring) (by simp; linarith))
  obtain ⟨-, hb'⟩ := LinearIndependent.pair_iff.1 h (w 1) (-v 1)
    (plane_ext (by simp; linarith) (by simp; ring))
  exact h.ne_zero 0 (plane_ext (by simpa using hb) (by simpa using hb'))

/-- Near each of the parameters of a loop a family that leaves it transversely is an immersion
into the free points and is injective. -/
lemma IsPushFamily.exists_nhds_immersion {c : ℝ → S.carrier} {ρ : ℝ} {Φ : ℝ → ℝ → S.carrier}
    (h : IsPushFamily false c ρ Φ) (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c)
    (hfree : ∀ t, c t ∈ S.freePoints) {t₀ : ℝ}
    (hli : LinearIndependent ℝ ![curveVelocityWithin S false c t₀, sideVelocity S Φ t₀]) :
    ∃ U ∈ 𝓝 ((0 : ℝ), t₀), InjOn (fun z : ℝ × ℝ => Φ z.1 z.2) U ∧ ∀ z ∈ U,
      z.1 ∈ Ioo (-ρ) ρ ∧ Φ z.1 z.2 ∈ S.freePoints ∧ ∃ κ : PlaneCoords S, Φ z.1 z.2 ∈ κ.source ∧
        DifferentiableAt ℝ (fun z : ℝ × ℝ => κ (Φ z.1 z.2)) z ∧
        Injective (fderiv ℝ (fun z : ℝ × ℝ => κ (Φ z.1 z.2)) z) := by
  have hopen : IsOpen (Ioo (-ρ) ρ ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hsm : ∀ {z : ℝ × ℝ}, z.1 ∈ Ioo (-ρ) ρ →
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun z : ℝ × ℝ => Φ z.1 z.2) z := fun hz =>
    h.contMDiffOn.contMDiffAt (hopen.mem_nhds ⟨hz, trivial⟩)
  have hzero : ∀ t, Φ 0 t = c t := fun t => h.zero trivial
  set κ := chartCoords (c t₀)
  have hκ0 : Φ 0 t₀ ∈ κ.source := by rw [hzero]; exact mem_chartCoords_source _
  set F : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun z => κ (Φ z.1 z.2)
  have hΦ := hsm (z := ((0 : ℝ), t₀)) h.zero_mem
  have hF : ContDiffAt ℝ ∞ F (0, t₀) := by
    have := ((κ.contMDiffOn_toFun _ hκ0).contMDiffAt
      (κ.open_source.mem_nhds hκ0)).comp (0, t₀) hΦ
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
    exact this.contDiffAt
  have hd := (hF.differentiableAt (by simp)).hasFDerivAt
  have h01 : fderiv ℝ F (0, t₀) (0, 1) = curveVelocityWithin S false c t₀ := by
    rw [← chartCoords_differential_self (c t₀) (curveVelocityWithin S false c t₀)]
    refine (PlaneCoords.differential_velocity_eq
      (hc.contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain false)) trivial
      (mem_chartCoords_source _) ((hd.comp_hasDerivAt t₀ ((hasDerivAt_const t₀ (0 : ℝ)).prodMk
        (hasDerivAt_id t₀))).hasDerivWithinAt.congr (fun t _ => ?_) ?_)).symm <;>
      simp [F, κ, hzero]
  have h10 : fderiv ℝ F (0, t₀) (1, 0) = sideVelocity S Φ t₀ := by
    rw [← chartCoords_differential_self (c t₀) (sideVelocity S Φ t₀)]
    have := hd.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk
      (hasDerivAt_const (0 : ℝ) t₀))
    exact this.unique (h.hasDerivAt_sideVelocity (t := t₀) trivial (mem_chartCoords_source _))
  have hinj0 : ∀ z, frameDet (fderiv ℝ F z (0, 1)) (fderiv ℝ F z (1, 0)) ≠ 0 →
      Injective (fderiv ℝ F z) := fun z hne => by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [show v = v.2 • ((0 : ℝ), (1 : ℝ)) + v.1 • ((1 : ℝ), (0 : ℝ)) by ext <;> simp, map_add,
      map_smul, map_smul] at hv
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (linearIndependent_of_frameDet hne) _ _ hv
    exact Prod.ext h2 h1
  have hne : frameDet (fderiv ℝ F (0, t₀) (0, 1)) (fderiv ℝ F (0, t₀) (1, 0)) ≠ 0 := by
    rw [h01, h10]
    exact frameDet_ne_zero_of_linearIndependent hli
  let L : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.ofBijective (fderiv ℝ F (0, t₀)).toLinearMap ⟨hinj0 _ hne,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 (hinj0 _ hne)⟩
      ).toContinuousLinearEquiv
  have hL : HasStrictFDerivAt F (L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (0, t₀) :=
    hF.hasStrictFDerivAt' hd (by simp)
  have hderiv : ∀ᶠ z in 𝓝 ((0 : ℝ), t₀),
      frameDet (fderiv ℝ F z (0, 1)) (fderiv ℝ F z (1, 0)) ≠ 0 := by
    have hf := (hF.fderiv_right (m := 0) (by simp)).continuousAt
    have h1 := ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2))
      ((0 : ℝ), (1 : ℝ))).continuous.continuousAt.comp hf)
    have h2 := ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2))
      ((1 : ℝ), (0 : ℝ))).continuous.continuousAt.comp hf)
    exact ((by unfold frameDet; fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) => frameDet p.1 p.2).continuousAt.comp
        (h1.prodMk h2)).eventually_ne hne
  have hgood : ∀ᶠ z in 𝓝 ((0 : ℝ), t₀), z.1 ∈ Ioo (-ρ) ρ ∧ Φ z.1 z.2 ∈ κ.source ∧
      Φ z.1 z.2 ∈ S.freePoints ∧ DifferentiableAt ℝ F z := by
    filter_upwards [continuous_fst.continuousAt.eventually
        (Ioo_mem_nhds h.zero_mem.1 h.zero_mem.2),
      hΦ.continuousAt.eventually (κ.open_source.mem_nhds hκ0),
      hΦ.continuousAt.eventually (S.isOpen_freePoints.mem_nhds
        (show Φ 0 t₀ ∈ _ by rw [hzero]; exact hfree t₀)),
      (hF.of_le (m := 1) (by simp)).eventually (by simp)] with z h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4.differentiableAt one_ne_zero⟩
  refine ⟨_, hL.eventually_left_inverse.and (hgood.and hderiv),
    fun z hz w hw e => hz.1.symm.trans ((congrArg _ (congrArg κ e)).trans hw.1),
    fun z ⟨_, ⟨h1, h2, h3, h4⟩, h5⟩ => ⟨h1, h3, κ, h2, h4, hinj0 z h5⟩⟩

open Skein.Torus in
/-- A family of loops that leaves a simple loop transversely gives a band round it. -/
lemma IsPushFamily.exists_loopBand {c : ℝ → S.carrier} {ρ : ℝ} {Φ : ℝ → ℝ → S.carrier}
    (h : IsPushFamily false c ρ Φ) (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c)
    (hli : ∀ t, LinearIndependent ℝ ![curveVelocityWithin S false c t, sideVelocity S Φ t])
    (hfree : ∀ t, c t ∈ S.freePoints) (hinj : ∀ s t, c s = c t → ∃ m : ℤ, t = s + m) (φ : ℝ) :
    ∃ B : LoopBand S, ∀ X, B.toFun (planePoint X 0) = c (φ + X / 2) := by
  have hopen : IsOpen (Ioo (-ρ) ρ ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hsm : ∀ {z : ℝ × ℝ}, z.1 ∈ Ioo (-ρ) ρ →
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun z : ℝ × ℝ => Φ z.1 z.2) z := fun hz =>
    h.contMDiffOn.contMDiffAt (hopen.mem_nhds ⟨hz, trivial⟩)
  have hzero : ∀ t, Φ 0 t = c t := fun t => h.zero trivial
  have hper : ∀ θ t (k : ℤ), Φ θ (t + k) = Φ θ t := fun θ t k => by
    simpa using (h.periodic rfl θ).int_mul k t
  choose U hU hUinj hUgood using fun t₀ => h.exists_nhds_immersion hc hfree (hli t₀)
  -- for small times it is injective modulo the period
  have hsmall : ∀ᶠ θ in 𝓝 (0 : ℝ), (∀ t ∈ Icc (0 : ℝ) 1, ∃ t₀, (θ, t) ∈ U t₀) ∧
      ∀ θ' : ℝ, |θ'| ≤ |θ| → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        Φ θ p.1 = Φ θ' p.2 → θ = θ' ∧ ∃ m : ℤ, p.2 = p.1 + m := by
    refine (isCompact_Icc.eventually_forall_of_forall_eventually
      fun t _ => ?_).and ?_
    · filter_upwards [hU t] with z hz using ⟨t, hz⟩
    have key : ∀ᶠ w : ℝ × ℝ in 𝓝 (0 : ℝ × ℝ), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        Φ w.1 p.1 = Φ w.2 p.2 → w.1 = w.2 ∧ ∃ m : ℤ, p.2 = p.1 + m := by
      refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually ?_
      rintro ⟨t, u⟩ -
      have hp₁ : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.1, z.2.1))
          (𝓝 ((0 : ℝ × ℝ), t, u)) (𝓝 (0, t)) :=
        Continuous.tendsto' (by fun_prop) _ _ rfl
      have hp₂ : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.2, z.2.2))
          (𝓝 ((0 : ℝ × ℝ), t, u)) (𝓝 (0, u)) :=
        Continuous.tendsto' (by fun_prop) _ _ rfl
      by_cases e : c t = c u
      · obtain ⟨m, rfl⟩ := hinj t u e
        have hp₃ : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.2, z.2.2 - (m : ℝ)))
            (𝓝 ((0 : ℝ × ℝ), t, t + (m : ℝ))) (𝓝 (0, t)) :=
          Continuous.tendsto' (by fun_prop) _ _ (by simp)
        filter_upwards [hp₁.eventually (hU t), hp₃.eventually (hU t)] with z h1 h3 he
        have := hper z.1.2 (z.2.2 - m) m
        rw [sub_add_cancel] at this
        obtain ⟨h4, h5⟩ := Prod.ext_iff.1 (hUinj t h1 h3 (he.trans this))
        exact ⟨h4, m, by simp only at h5; linarith⟩
      · obtain ⟨O, O', hO, hO', hOm, hO'm, hdj⟩ := t2_separation e
        filter_upwards [hp₁.eventually ((hsm (z := (0, t)) h.zero_mem).continuousAt.eventually
            (hO.mem_nhds (show Φ 0 t ∈ O by rwa [hzero]))),
          hp₂.eventually ((hsm (z := (0, u)) h.zero_mem).continuousAt.eventually
            (hO'.mem_nhds (show Φ 0 u ∈ O' by rwa [hzero])))] with z h1 h2 he
        exact absurd he (hdj.ne_of_mem h1 h2)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 key
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with θ hθ θ' hθ' p hp
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hθ
    exact hball (y := (θ, θ')) (by
      rw [Prod.dist_eq, max_lt_iff]; simp [hθ, hθ'.trans_lt hθ]) p hp
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hsmall
  have hθ : ∀ Y, dist (ε / 4 * squash Y) 0 < ε := fun Y => by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (by linarith : 0 < ε / 4)]
    nlinarith [squash_abs_lt Y]
  set ψ : EuclideanSpace ℝ (Fin 2) → S.carrier := fun z =>
    Φ (ε / 4 * squash (z 1)) (φ + z 0 / 2)
  have hred : ∀ t : ℝ, ∃ k : ℤ, t + k ∈ Icc (0 : ℝ) 1 := fun t => ⟨-⌊t⌋,
    by push_cast; linarith [Int.floor_le t], by push_cast; linarith [Int.lt_floor_add_one t]⟩
  have hc' : ∀ k : Fin 2, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => z k := fun k =>
    contDiff_euclidean.1 contDiff_id k
  have hA : ∀ k : ℤ, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) =>
      ((ε / 4 * squash (z 1), φ + z 0 / 2 + k) : ℝ × ℝ) := fun k =>
    (contDiff_const.mul (contDiff_squash.comp (hc' 1))).prodMk
      ((contDiff_const.add ((hc' 0).div_const 2)).add contDiff_const)
  have hψA : ∀ (z : EuclideanSpace ℝ (Fin 2)) (k : ℤ),
      ψ z = Φ (ε / 4 * squash (z 1)) (φ + z 0 / 2 + k) := fun z k => (hper _ _ _).symm
  have hat : ∀ z : EuclideanSpace ℝ (Fin 2), ∃ k : ℤ, ∃ t₀,
      ((ε / 4 * squash (z 1), φ + z 0 / 2 + k) : ℝ × ℝ) ∈ U t₀ := fun z => by
    obtain ⟨k, hk⟩ := hred (φ + z 0 / 2)
    exact ⟨k, (hball (hθ (z 1))).1 _ hk⟩
  have hsmooth : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ ψ := fun z => by
    obtain ⟨k, t₀, hk⟩ := hat z
    have hA' : ContMDiff (𝓡 2) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ fun z : EuclideanSpace ℝ (Fin 2) =>
        ((ε / 4 * squash (z 1), φ + z 0 / 2 + k) : ℝ × ℝ) :=
      (contDiff_const.mul (contDiff_squash.comp (hc' 1))).contMDiff.prodMk
        ((contDiff_const.add ((hc' 0).div_const 2)).add contDiff_const).contMDiff
    refine ((hsm (hUgood t₀ _ hk).1).comp z (hA' z)).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun w => hψA w k
  refine ⟨⟨ψ, hsmooth, fun z w => ⟨fun e => ?_, ?_⟩, fun z => ?_, fun z => ?_⟩, fun X => ?_⟩
  · wlog hle : |ε / 4 * squash (w 1)| ≤ |ε / 4 * squash (z 1)| generalizing z w
    · obtain ⟨h1, k, hk⟩ := this w z e.symm (le_of_not_ge hle)
      exact ⟨h1.symm, -k, by push_cast; linarith⟩
    obtain ⟨k, hk⟩ := hred (φ + z 0 / 2)
    obtain ⟨l, hl⟩ := hred (φ + w 0 / 2)
    obtain ⟨h1, m, hm⟩ := (hball (hθ (z 1))).2 _ hle (_, _) ⟨hk, hl⟩
      ((hψA z k).symm.trans (e.trans (hψA w l)))
    exact ⟨squash_injective (mul_left_cancel₀ (by linarith : ε / 4 ≠ 0) h1),
      k + m - l, by push_cast; simp only at hm; linarith⟩
  · rintro ⟨h1, k, hk⟩
    simp only [ψ, h1, hk, show φ + (z 0 + 2 * k) / 2 = φ + z 0 / 2 + k by ring, hper]
  · obtain ⟨k, t₀, hk⟩ := hat z
    rw [hψA z k]
    exact (hUgood t₀ _ hk).2.1
  · obtain ⟨k, t₀, hk⟩ := hat z
    obtain ⟨-, -, κ, hκ, hFd, hFi⟩ := hUgood t₀ _ hk
    have hκ' : ψ z ∈ κ.source := by rw [hψA z k]; exact hκ
    have h1 := (κ.hasMFDerivAt hκ').comp z ((hsmooth z).mdifferentiableAt (by simp)).hasMFDerivAt
    have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) =>
        ((ε / 4 * squash (w 1), φ + w 0 / 2 + k) : ℝ × ℝ))
        (((ε / 4) • deriv squash (z 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).prod
          ((1 / 2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))) z := by
      refine HasFDerivAt.prodMk ?_ ?_
      · exact ((contDiff_squash.differentiable (by simp) (z 1)).hasDerivAt.comp_hasFDerivAt z
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).const_mul (ε / 4)
      · refine (((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).const_mul
          (1 / 2 : ℝ)).const_add φ).add_const (k : ℝ)).congr_of_eventuallyEq
            (Eventually.of_forall fun w => ?_)
        simp
        ring
    have hcomp : Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (κ ∘ ψ) z) := by
      rw [show κ ∘ ψ = (fun p : ℝ × ℝ => κ (Φ p.1 p.2)) ∘ fun w : EuclideanSpace ℝ (Fin 2) =>
        ((ε / 4 * squash (w 1), φ + w 0 / 2 + k) : ℝ × ℝ) from
          funext fun w => congrArg κ (hψA w k), mfderiv_eq_fderiv,
        (hFd.hasFDerivAt.comp z hd).fderiv]
      refine hFi.comp ((injective_iff_map_eq_zero _).2 fun (v : EuclideanSpace ℝ (Fin 2)) hv => ?_)
      have e0 : (1 / 2 : ℝ) * v 0 = 0 := congrArg Prod.snd hv
      have e1 : ε / 4 * (deriv squash (z 1) * v 1) = 0 := congrArg Prod.fst hv
      refine plane_ext ?_ ?_
      · exact (mul_eq_zero.1 e0).resolve_left (by norm_num)
      · exact (mul_eq_zero.1 ((mul_eq_zero.1 e1).resolve_left (by linarith))).resolve_left
          (deriv_squash_pos (z 1)).ne'
    rw [h1.mfderiv] at hcomp
    exact Injective.of_comp (f := κ.differential (ψ z)) hcomp
  · show Φ (ε / 4 * squash 0) (φ + X / 2) = _
    rw [squash_eq_self (by simp), mul_zero, hzero]

/-- A simple loop of a diagram is the middle line of a band. -/
theorem CurveDiagram.exists_loopBand (D : CurveDiagram S) (i : Fin D.numCurves)
    (hi : D.isArc i = false) (hinj : ∀ s t, D.curve i s = D.curve i t → ∃ m : ℤ, t = s + m)
    (φ : ℝ) : ∃ B : LoopBand S, ∀ X, B.toFun (planePoint X 0) = D.curve i (φ + X / 2) := by
  obtain ⟨hp, hc, hv, -, hfree, -⟩ := D.isTransverse
  have hc := hc i
  have hv := hv i
  have hfree := hfree i
  rw [hi] at hc hv hfree
  obtain ⟨ρ, Φ, h, hli, -⟩ := exists_pushFamily hc (fun _ => hp i hi) hv
    (fun t ht => (hfree t ht).1) (fun h => absurd h (by simp))
  exact h.exists_loopBand (contMDiffOn_univ.1 hc) (fun t => hli t trivial)
    (fun t => mem_freePoints.2 (hfree t trivial)) hinj φ

end Canon.MarkedSurface

end
