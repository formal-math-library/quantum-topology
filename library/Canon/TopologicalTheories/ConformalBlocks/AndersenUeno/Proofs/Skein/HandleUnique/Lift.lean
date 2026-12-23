/-
Motions along a glueing map lift to the glued surface.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.GlueingLift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.SeamLimit
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.GlueingMotion

/-!
# Lifting motions to a glued surface

A motion along a glueing map acts on the seam by its differential at the first point and off the
seam through the collapse.  In polar coordinates at the seam its difference quotients converge to
that differential, so the lift is continuous in time and point.

## Main definitions

* `FarTopology.ConformalBlocks.Skein.IsGlueingMotion.lift`: the lifted maps.

## Main results

* `FarTopology.ConformalBlocks.Skein.IsGlueingMotion.exists_lift`: the lifted path.
-/

open BordismB BordismB.MarkedSurface Filter Function Manifold Module Set
open scoped ContDiff Topology unitInterval

noncomputable section

namespace FarTopology.ConformalBlocks.Skein

/-- The plane of the charts of a surface. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {H K : ℝ → S.surface.carrier → S.surface.carrier}

namespace IsGlueingMotion

/-- The differential of a stage at the first point is bijective. -/
theorem bijective_pushAt (h : IsGlueingMotion c H) (t : ℝ) :
    Bijective (pushAt (H t) p) := by
  obtain ⟨K, hK, hinv⟩ := h.exists_symm
  exact bijective_iff_has_inverse.2 ⟨pushAt (K t) p,
    pushAt_leftInverse (h.contMDiff_stage t) (hK.contMDiff_stage t) (h.apply_left t)
      (fun y => (hinv t y).1),
    pushAt_leftInverse (hK.contMDiff_stage t) (h.contMDiff_stage t) (hK.apply_left t)
      (fun y => (hinv t y).2)⟩

/-- The differential of a stage at the first point. -/
def leftEquiv (h : IsGlueingMotion c H) (t : ℝ) :
    TangentSpace (𝓡 2) (p : S.surface.carrier) ≃ₗ[ℝ] TangentSpace (𝓡 2) (p : S.surface.carrier) :=
  LinearEquiv.ofBijective (pushAt (H t) p : E₂ →ₗ[ℝ] E₂) (h.bijective_pushAt t)

open Classical in
/-- The stage of a motion on the glued surface. -/
def lift (h : IsGlueingMotion c H) (G : S.Glueing p q c S') (t : ℝ) (y : S'.surface.carrier) :
    S'.surface.carrier :=
  haveI : Nonempty S'.surface.carrier := ⟨y⟩
  if hy : y ∈ range G.seam then G.seam (Ray.map (h.leftEquiv t) hy.choose)
  else invFunOn G.collapse (range G.seam)ᶜ (H t (G.collapse y))

variable (h : IsGlueingMotion c H) (G : S.Glueing p q c S')

/-- On the seam the lift is the action of the differential. -/
theorem lift_seam (t : ℝ) {v : E₂} (hv : v ≠ 0) :
    ∃ hv' : pushAt (H t) p v ≠ 0, h.lift G t (G.seam (rayOfNeZero ℝ (M := E₂) v hv)) =
      G.seam (rayOfNeZero ℝ (M := E₂) (pushAt (H t) p v) hv') := by
  refine ⟨fun e => hv ((h.bijective_pushAt t).1 (e.trans (map_zero _).symm)), ?_⟩
  have hy : G.seam (rayOfNeZero ℝ (M := E₂) v hv) ∈ range G.seam := mem_range_self _
  rw [IsGlueingMotion.lift, dif_pos hy, G.injective_seam hy.choose_spec]
  exact congrArg G.seam (Ray.map_apply (h.leftEquiv t) v hv)

/-- Off the seam the lift lies over the motion. -/
theorem lift_of_notMem (t : ℝ) {y : S'.surface.carrier} (hy : y ∉ range G.seam) :
    h.lift G t y ∉ range G.seam ∧ G.collapse (h.lift G t y) = H t (G.collapse y) := by
  have : Nonempty S'.surface.carrier := ⟨y⟩
  obtain ⟨K, -, hinv⟩ := h.exists_symm
  have hm : H t (G.collapse y) ∈
      ({(p : S.surface.carrier), (q : S.surface.carrier)}ᶜ : Set S.surface.carrier) := by
    intro hm
    refine G.bijOn_collapse.mapsTo hy ?_
    rcases hm with e | e
    · exact Or.inl (by
        rw [← (hinv t (G.collapse y)).1, e]
        conv_lhs => rw [← h.apply_left t]
        exact (hinv t p).1)
    · exact Or.inr (by
        rw [mem_singleton_iff] at e ⊢
        rw [← (hinv t (G.collapse y)).1, e]
        conv_lhs => rw [← h.apply_right t]
        exact (hinv t q).1)
  obtain ⟨z, hz, hze⟩ := G.bijOn_collapse.surjOn hm
  rw [IsGlueingMotion.lift, dif_neg hy]
  exact ⟨invFunOn_mem (⟨z, hz, hze⟩ : ∃ a ∈ (range G.seam)ᶜ, _ = _),
    invFunOn_eq (⟨z, hz, hze⟩ : ∃ a ∈ (range G.seam)ᶜ, _ = _)⟩

/-- Lifts of inverse motions are inverse. -/
theorem lift_leftInverse {hK : IsGlueingMotion c K} (hinv : ∀ t x, K t (H t x) = x) (t : ℝ)
    (y : S'.surface.carrier) : hK.lift G t (h.lift G t y) = y := by
  by_cases hy : y ∈ range G.seam
  · obtain ⟨u, rfl⟩ := hy
    induction u using Module.Ray.ind with
    | h v hv =>
      obtain ⟨hv', e⟩ := h.lift_seam G t hv
      obtain ⟨hv'', e'⟩ := hK.lift_seam G t hv'
      refine (congrArg (hK.lift G t) e).trans (e'.trans (congrArg G.seam
        ((ray_eq_iff hv'' hv).2 ?_)))
      exact Eq.subst (motive := fun w : E₂ => SameRay ℝ w v)
        (pushAt_leftInverse (h.contMDiff_stage t) (hK.contMDiff_stage t) (h.apply_left t)
          (hinv t) v).symm (SameRay.refl _)
  · obtain ⟨h₁, e₁⟩ := h.lift_of_notMem G t hy
    obtain ⟨h₂, e₂⟩ := hK.lift_of_notMem G t h₁
    exact G.bijOn_collapse.injOn h₂ hy (by rw [e₂, e₁, hinv])

/-- The motion starts at the identity on the glued surface. -/
theorem lift_zero (y : S'.surface.carrier) : h.lift G 0 y = y := by
  by_cases hy : y ∈ range G.seam
  · obtain ⟨u, rfl⟩ := hy
    induction u using Module.Ray.ind with
    | h v hv =>
      obtain ⟨hv', e⟩ := h.lift_seam G 0 hv
      refine e.trans (congrArg G.seam ((ray_eq_iff hv' hv).2 ?_))
      rw [show H 0 = id from funext h.zero]
      show SameRay ℝ (mfderiv (𝓡 2) (𝓡 2) id (p : S.surface.carrier) v : E₂) v
      rw [mfderiv_id]
      exact SameRay.refl _
  · obtain ⟨h₁, e₁⟩ := h.lift_of_notMem G 0 hy
    exact G.bijOn_collapse.injOn h₁ hy (by rw [e₁, h.zero])

include h in
/-- The motion read in coordinates at a fixed point: it is smooth, constant at the origin, and its
partial differentials there are those of the stages after the coordinates. -/
theorem exists_chart_derivative {x : S.points} (hx : ∀ t, H t x = x)
    {R : E₂ → S.surface.carrier} (hR : ContMDiff (𝓡 2) (𝓡 2) ∞ R) (hR0 : R 0 = x) (t₀ : ℝ) :
    ∃ L : ℝ × E₂ →L[ℝ] E₂,
      HasStrictFDerivAt
        (fun a : ℝ × E₂ => extChartAt (𝓡 2) (x : S.surface.carrier) (H a.1 (R a.2))) L (t₀, 0) ∧
      (∀ v, L (0, v) = pushAt (H t₀) x (mfderiv (𝓡 2) (𝓡 2) R 0 v : E₂)) ∧
      ∀ v : E₂, Tendsto
        (fun a : ℝ × E₂ => pushAt (H a.1) x (mfderiv (𝓡 2) (𝓡 2) R 0 a.2 : E₂)) (𝓝 (t₀, v))
        (𝓝 (pushAt (H t₀) x (mfderiv (𝓡 2) (𝓡 2) R 0 v : E₂))) := by
  set F : ℝ × E₂ → E₂ := fun a => extChartAt (𝓡 2) (x : S.surface.carrier) (H a.1 (R a.2))
  have hcd : ∀ t, ContDiffAt ℝ ∞ F (t, 0) := fun t => by
    have h₁ : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun a : ℝ × E₂ => H a.1 (R a.2)) (t, 0) :=
      (h.contMDiff.comp (contMDiff_fst.prodMk (hR.comp contMDiff_snd))).contMDiffAt
    have hx' : ContMDiffAt (𝓡 2) 𝓘(ℝ, E₂) ∞ (extChartAt (𝓡 2) (x : S.surface.carrier))
        (x : S.surface.carrier) := contMDiffAt_extChartAt
    have h₂ := hx'.comp_of_eq h₁ (by rw [hR0, hx])
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h₂
    exact h₂.contDiffAt
  have hpart : ∀ t v, fderiv ℝ F (t, 0) (0, v) =
      pushAt (H t) x (mfderiv (𝓡 2) (𝓡 2) R 0 v : E₂) := fun t v => by
    have hd : MDifferentiableAt (𝓡 2) (𝓡 2) (H t ∘ R) 0 :=
      ((h.contMDiff_stage t).comp hR).mdifferentiableAt (by simp)
    obtain ⟨D, hD, hDf⟩ := exists_hasFDerivAt_extChartAt_comp hd
    have hF := ((hcd t).differentiableAt (by simp)).hasFDerivAt.comp (0 : E₂)
      ((hasFDerivAt_const t (0 : E₂)).prodMk (hasFDerivAt_id (0 : E₂)))
    rw [Function.comp_apply, hR0, hx] at hDf
    have e := congrArg (fun T : E₂ →L[ℝ] E₂ => T v) (hF.unique hDf)
    refine (by simpa using e : _ = D v).trans ((hD v).trans ?_)
    rw [mfderiv_comp (0 : E₂) ((h.contMDiff_stage t).mdifferentiableAt (by simp))
      (hR.mdifferentiableAt (by simp)), hR0]
    rfl
  refine ⟨fderiv ℝ F (t₀, 0), (hcd t₀).hasStrictFDerivAt (by simp), hpart t₀, fun v => ?_⟩
  have hc : ContinuousAt (fun t => fderiv ℝ F (t, (0 : E₂))) t₀ :=
    (((hcd t₀).fderiv_right (m := 0) (by simp)).continuousAt).comp
      (f := fun t : ℝ => (t, (0 : E₂))) (continuous_id.prodMk continuous_const).continuousAt
  have h3 := (hc.comp' continuousAt_fst).clm_apply
    (g := fun a : ℝ × E₂ => ((0 : ℝ), a.2)) (x := (t₀, v))
    (continuousAt_const.prodMk continuousAt_snd)
  simp only [hpart] at h3
  exact h3

include h in
/-- Difference quotients of a motion read in coordinates converge to the differentials. -/
theorem tendsto_quotient {x : S.points} (hx : ∀ t, H t x = x) {R : E₂ → S.surface.carrier}
    (hR : ContMDiff (𝓡 2) (𝓡 2) ∞ R) (hR0 : R 0 = x) {α : Type*} {l : Filter α}
    {τ ρ ϑ : α → ℝ} {f : α → S.surface.carrier} {t₀ θ₀ : ℝ} (hτ : Tendsto τ l (𝓝 t₀))
    (hρ : Tendsto ρ l (𝓝[>] 0)) (hϑ : Tendsto ϑ l (𝓝 θ₀))
    (hf : ∀ᶠ a in l, f a = H (τ a) (R (polar (ρ a) (ϑ a)))) :
    Tendsto f l (𝓝 (x : S.surface.carrier)) ∧
      Tendsto (fun a => (ρ a)⁻¹ • (extChartAt (𝓡 2) (x : S.surface.carrier) (f a) -
          extChartAt (𝓡 2) (x : S.surface.carrier) x)) l
        (𝓝 (pushAt (H t₀) x (mfderiv (𝓡 2) (𝓡 2) R 0 (polar 1 θ₀) : E₂))) := by
  have hpol := tendsto_polar_zero (hρ.mono_right nhdsWithin_le_nhds) hϑ
  constructor
  · refine Tendsto.congr' (hf.mono fun a ha => ha.symm) ?_
    have hc : Continuous fun a : ℝ × E₂ => H a.1 (R a.2) :=
      h.contMDiff.continuous.comp (continuous_fst.prodMk (hR.continuous.comp continuous_snd))
    have := (hc.tendsto (t₀, 0)).comp (hτ.prodMk_nhds hpol)
    simpa only [Function.comp_def, hR0, hx] using this
  · obtain ⟨L, hL, hLv, -⟩ := h.exists_chart_derivative hx hR hR0 t₀
    rw [← hLv]
    have hne : ∀ᶠ a in l, 0 < ρ a := hρ.eventually self_mem_nhdsWithin
    have hL1 : Tendsto (fun a => L (0, polar 1 (ϑ a))) l (𝓝 (L (0, polar 1 θ₀))) :=
      (L.continuous.tendsto _).comp
        (tendsto_const_nhds.prodMk_nhds ((continuous_polar_one.tendsto θ₀).comp hϑ))
    have hpair : Tendsto (fun a => (((τ a, polar (ρ a) (ϑ a)) : ℝ × E₂), (τ a, (0 : E₂)))) l
        (𝓝 ((t₀, 0), (t₀, 0))) :=
      (hτ.prodMk_nhds hpol).prodMk_nhds (hτ.prodMk_nhds tendsto_const_nhds)
    have hn1 : Tendsto (fun a => ‖polar 1 (ϑ a)‖) l (𝓝 ‖polar 1 θ₀‖) :=
      (continuous_norm.tendsto _).comp ((continuous_polar_one.tendsto θ₀).comp hϑ)
    suffices hd : Tendsto (fun a => (ρ a)⁻¹ • (extChartAt (𝓡 2) (x : S.surface.carrier) (f a) -
        extChartAt (𝓡 2) (x : S.surface.carrier) x) - L (0, polar 1 (ϑ a))) l (𝓝 0) by
      simpa using hd.add hL1
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_)
    have hM : ∀ᶠ a in l, ‖polar 1 (ϑ a)‖ < ‖polar 1 θ₀‖ + 1 :=
      hn1.eventually (gt_mem_nhds (lt_add_one _))
    have hpos : 0 < ‖polar 1 θ₀‖ + 1 := by positivity
    have hlo := (hL.isLittleO.comp_tendsto hpair).def (div_pos hε (by linarith : 0 <
      2 * (‖polar 1 θ₀‖ + 1)))
    filter_upwards [hne, hf, hlo, hM] with a ha hfa hb hMa
    simp only [Function.comp_apply, Prod.mk_sub_mk, sub_self, sub_zero] at hb
    rw [hR0, hx] at hb
    have hsm : polar (ρ a) (ϑ a) = ρ a • polar 1 (ϑ a) := polar_eq_smul _ _
    have hl : L (0, polar (ρ a) (ϑ a)) = ρ a • L (0, polar 1 (ϑ a)) := by
      rw [← map_smul, Prod.smul_mk, smul_zero, hsm]
    rw [hl] at hb
    rw [hfa, norm_norm]
    have hnorm : ‖((0 : ℝ), polar (ρ a) (ϑ a))‖ = ρ a * ‖polar 1 (ϑ a)‖ := by
      rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), hsm, norm_smul,
        Real.norm_of_nonneg ha.le]
    rw [hnorm] at hb
    generalize extChartAt (𝓡 2) (x : S.surface.carrier) (H (τ a) (R (polar (ρ a) (ϑ a)))) -
      extChartAt (𝓡 2) (x : S.surface.carrier) x = d at hb ⊢
    have e : (ρ a)⁻¹ • d - L (0, polar 1 (ϑ a)) =
        (ρ a)⁻¹ • (d - ρ a • L (0, polar 1 (ϑ a))) := by
      rw [smul_sub, inv_smul_smul₀ ha.ne']
    rw [e, norm_smul, norm_inv, Real.norm_of_nonneg ha.le, inv_mul_lt_iff₀ ha]
    refine hb.trans_lt ?_
    rw [← mul_assoc, mul_comm _ (ρ a), mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ ha
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith [norm_nonneg (polar 1 (ϑ a))]

/-- **The lift is continuous in time and point.** -/
theorem continuous_lift : Continuous (uncurry (h.lift G)) := by
  refine continuous_iff_continuousAt.2 fun ⟨t₀, y⟩ => ?_
  have : Nonempty S'.surface.carrier := ⟨y⟩
  by_cases hy : y ∈ range G.seam
  swap
  · obtain ⟨hm, he⟩ := h.lift_of_notMem G t₀ hy
    have hinv := Manifold.isLocalDiffeomorphAt_invFunOn G.isClosed_range_seam.isOpen_compl
      G.bijOn_collapse.injOn hm (isLocalDiffeomorphAt_collapse G hm)
    rw [he] at hinv
    have hc : ContinuousAt (fun a : ℝ × S'.surface.carrier =>
        invFunOn G.collapse (range G.seam)ᶜ (H a.1 (G.collapse a.2))) (t₀, y) :=
      hinv.contMDiffAt.continuousAt.comp (f := fun a : ℝ × S'.surface.carrier =>
        H a.1 (G.collapse a.2)) (x := (t₀, y))
        (h.contMDiff.continuous.continuousAt.comp (x := (t₀, y))
          (continuousAt_fst.prodMk
            ((G.contMDiffAt_collapse hy).continuousAt.comp continuousAt_snd)))
    refine hc.congr ?_
    filter_upwards [(G.isClosed_range_seam.isOpen_compl.preimage continuous_snd).mem_nhds
      (show (t₀, y).2 ∈ (range G.seam)ᶜ from hy)] with a ha
    show _ = h.lift G a.1 a.2
    rw [IsGlueingMotion.lift, dif_neg (show a.2 ∉ range G.seam from ha)]
  obtain ⟨P, Q, A, B, Ψ, ε, hε, hP, hP0, hA, hQ, hQ0, hB, hcAB, hΨ, hΨ0, hpos, hneg⟩ :=
    G.exists_polar
  obtain ⟨u, rfl⟩ := hy
  obtain ⟨θ₀, rfl⟩ := exists_eq_map_planeRay A u
  rw [← hΨ0]
  have hA1 : ∀ θ, (A (polar 1 θ) : E₂) ≠ 0 := fun θ => A.map_ne_zero_iff.2 (polar_one_ne_zero θ)
  have hray : ∀ θ, Ray.map A (planeRay θ) = rayOfNeZero ℝ (M := E₂) (A (polar 1 θ)) (hA1 θ) :=
    fun θ => Ray.map_apply A _ _
  obtain ⟨hv₀, e₀⟩ := h.lift_seam G t₀ (hA1 θ₀)
  unfold ContinuousAt
  rw [show uncurry (h.lift G) (t₀, Ψ (0, θ₀)) =
    G.seam (rayOfNeZero ℝ (M := E₂) (pushAt (H t₀) p (A (polar 1 θ₀))) hv₀) by
      rw [uncurry_apply_pair, hΨ0, hray]; exact e₀]
  rw [nhds_prod_eq, ← (hΨ θ₀).map_nhds_eq', ← map_id (f := 𝓝 t₀), prod_map_map_eq, tendsto_map'_iff,
    ← nhds_prod_eq]
  set l := 𝓝 (t₀, ((0 : ℝ), θ₀)) with hl
  set target := G.seam (rayOfNeZero ℝ (M := E₂) (pushAt (H t₀) p (A (polar 1 θ₀))) hv₀)
  set g : ℝ × ℝ × ℝ → S'.surface.carrier := fun a => h.lift G a.1 (Ψ a.2) with hg
  show Tendsto g l (𝓝 target)
  have hτ : Tendsto (fun a : ℝ × ℝ × ℝ => a.1) l (𝓝 t₀) := continuous_fst.tendsto _
  have hr : Tendsto (fun a : ℝ × ℝ × ℝ => a.2.1) l (𝓝 0) :=
    (continuous_fst.comp continuous_snd).tendsto _
  have hθ : Tendsto (fun a : ℝ × ℝ × ℝ => a.2.2) l (𝓝 θ₀) :=
    (continuous_snd.comp continuous_snd).tendsto _
  have hsmall : ∀ᶠ a : ℝ × ℝ × ℝ in l, |a.2.1| < ε := by
    have := hr.abs
    rw [abs_zero] at this
    exact this.eventually (gt_mem_nhds hε)
  have hdP : (mfderiv (𝓡 2) (𝓡 2) P 0 : E₂ → E₂) = fun v => (A v : E₂) :=
    funext fun v => (hA v).symm
  -- beside the first point
  have case₁ : Tendsto g (l ⊓ 𝓟 {a | 0 < a.2.1}) (𝓝 target) := by
    have hl' : ∀ᶠ a : ℝ × ℝ × ℝ in l ⊓ 𝓟 {a | 0 < a.2.1}, 0 < a.2.1 :=
      eventually_inf_principal.2 (Eventually.of_forall fun _ ha => ha)
    have hρ : Tendsto (fun a : ℝ × ℝ × ℝ => a.2.1) (l ⊓ 𝓟 {a | 0 < a.2.1}) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hr.mono_left inf_le_left, hl'⟩
    have hlocal : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ P 0 :=
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hP y)
        (by rw [hdP]; exact A.bijective)
    have hoff : ∀ᶠ a : ℝ × ℝ × ℝ in l ⊓ 𝓟 {a | 0 < a.2.1}, Ψ a.2 ∉ range G.seam ∧
        G.collapse (Ψ a.2) = P (polar a.2.1 a.2.2) := by
      filter_upwards [hl', hsmall.filter_mono inf_le_left,
        (tendsto_polar_zero (hρ.mono_right nhdsWithin_le_nhds)
          (hθ.mono_left inf_le_left)).eventually
          hlocal.localInverse_eventuallyEq_left] with a ha ha' hinv
      have e := hpos a.2.1 a.2.2 ha (abs_lt.1 ha').2
      refine ⟨fun hs => ?_, e⟩
      have e' := (e.symm.trans ((G.mem_range_seam_iff _).1 hs)).trans hP0.symm
      have : polar a.2.1 a.2.2 = 0 := hinv.symm.trans ((congrArg hlocal.localInverse e').trans
        (hlocal.localInverse_left_inv hlocal.localInverse_mem_target))
      rw [polar_eq_smul] at this
      exact polar_one_ne_zero _ ((smul_eq_zero.1 this).resolve_left ha.ne')
    obtain ⟨h₁, h₂⟩ := h.tendsto_quotient (f := fun a => G.collapse (g a)) h.apply_left hP hP0
      (hτ.mono_left inf_le_left) hρ (hθ.mono_left inf_le_left) (hoff.mono fun a ha => by
        rw [← ha.2]
        exact (h.lift_of_notMem G a.1 ha.1).2)
    rw [← hA] at h₂
    exact G.tendsto_seam_left hl' hv₀ (hoff.mono fun a ha => (h.lift_of_notMem G a.1 ha.1).1)
      h₁ h₂
  -- beside the second point
  have case₂ : Tendsto g (l ⊓ 𝓟 {a | a.2.1 < 0}) (𝓝 target) := by
    have hl' : ∀ᶠ a : ℝ × ℝ × ℝ in l ⊓ 𝓟 {a | a.2.1 < 0}, 0 < -a.2.1 :=
      eventually_inf_principal.2 (Eventually.of_forall fun _ ha => neg_pos.2 ha)
    have hρ : Tendsto (fun a : ℝ × ℝ × ℝ => -a.2.1) (l ⊓ 𝓟 {a | a.2.1 < 0}) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using (hr.mono_left inf_le_left).neg, hl'⟩
    have hQp : ∀ᶠ v in 𝓝 (0 : E₂), Q v ≠ p := by
      refine hQ.continuous.continuousAt.eventually_ne ?_
      rw [hQ0]
      exact fun e => G.isGlueingMap.1 (Subtype.ext e.symm)
    have hoff : ∀ᶠ a : ℝ × ℝ × ℝ in l ⊓ 𝓟 {a | a.2.1 < 0}, Ψ a.2 ∉ range G.seam ∧
        G.collapse (Ψ a.2) = Q (polar (-a.2.1) (-a.2.2)) := by
      filter_upwards [hl', hsmall.filter_mono inf_le_left,
        (tendsto_polar_zero (hρ.mono_right nhdsWithin_le_nhds)
          (hθ.mono_left inf_le_left).neg).eventually hQp] with a ha ha' hne
      have e := hneg a.2.1 a.2.2 (abs_lt.1 ha').1 (neg_pos.1 ha)
      exact ⟨fun hs => hne (e.symm.trans ((G.mem_range_seam_iff _).1 hs)), e⟩
    obtain ⟨h₁, h₂⟩ := h.tendsto_quotient (f := fun a => G.collapse (g a)) h.apply_right hQ hQ0
      (hτ.mono_left inf_le_left) hρ (hθ.mono_left inf_le_left).neg (hoff.mono fun a ha => by
        rw [← ha.2]
        exact (h.lift_of_notMem G a.1 ha.1).2)
    rw [← hB] at h₂
    have hB1 : (B (polar 1 (-θ₀)) : E₂) ≠ 0 := B.map_ne_zero_iff.2 (polar_one_ne_zero _)
    obtain ⟨hp', hq', ec⟩ := h.map_glueing t₀ (A (polar 1 θ₀)) (B (polar 1 (-θ₀))) (hA1 θ₀) hB1
      (by rw [← hray, hcAB, planeRay, Ray.map_apply]; rfl)
    exact G.tendsto_seam_right hl' hq' ec
      (hoff.mono fun a ha => (h.lift_of_notMem G a.1 ha.1).1) h₁ h₂
  -- on the seam
  have case₀ : Tendsto g (l ⊓ 𝓟 {a | a.2.1 = 0}) (𝓝 target) := by
    obtain ⟨-, -, -, hcont⟩ := h.exists_chart_derivative h.apply_left hP hP0 t₀
    have hv := (hcont (polar 1 θ₀)).comp (((hτ.mono_left (inf_le_left :
      l ⊓ 𝓟 {a | a.2.1 = 0} ≤ l)).prodMk_nhds
      ((continuous_polar_one.tendsto θ₀).comp (hθ.mono_left inf_le_left))))
    simp only [Function.comp_def, ← hA] at hv
    refine G.tendsto_seam_rays hv₀ hv ?_
    refine eventually_inf_principal.2 (Eventually.of_forall fun a ha => ?_)
    obtain ⟨hv', e⟩ := h.lift_seam G a.1 (hA1 a.2.2)
    refine ⟨hv', ?_⟩
    have e₂ : Ψ a.2 = G.seam (rayOfNeZero ℝ (M := E₂) (A (polar 1 a.2.2)) (hA1 a.2.2)) := by
      rw [← hray, ← hΨ0]
      exact congrArg Ψ (Prod.ext ha rfl)
    exact (congrArg (h.lift G a.1) e₂).trans e
  intro U hU
  have hU₀ : g ⁻¹' U ∈ l ⊓ 𝓟 {a | a.2.1 = 0} := case₀ hU
  have hU₁ : g ⁻¹' U ∈ l ⊓ 𝓟 {a | 0 < a.2.1} := case₁ hU
  have hU₂ : g ⁻¹' U ∈ l ⊓ 𝓟 {a | a.2.1 < 0} := case₂ hU
  show g ⁻¹' U ∈ l
  filter_upwards [mem_inf_principal.1 hU₀, mem_inf_principal.1 hU₁, mem_inf_principal.1 hU₂]
    with a h₀ h₁ h₂
  rcases lt_trichotomy a.2.1 0 with ha | ha | ha
  exacts [h₂ ha, h₀ ha, h₁ ha]

include h in
/-- **A motion lifts to a path of bijections of the glued surface.** -/
theorem exists_lift : ∃ K : C(I × S'.surface.carrier, S'.surface.carrier),
    (∀ s, Bijective fun y => K (s, y)) ∧ (∀ y, K (0, y) = y) ∧
      ∀ (s : I), ∀ y ∉ range G.seam, K (s, y) ∉ range G.seam ∧
        G.collapse (K (s, y)) = H s (G.collapse y) := by
  obtain ⟨K', hK', hinv⟩ := h.exists_symm
  refine ⟨⟨fun a => h.lift G a.1 a.2, (h.continuous_lift G).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩,
    fun s => bijective_iff_has_inverse.2 ⟨hK'.lift G s,
      h.lift_leftInverse G (fun t x => (hinv t x).1) s,
      hK'.lift_leftInverse G (fun t x => (hinv t x).2) s⟩,
    h.lift_zero G, fun s y hy => h.lift_of_notMem G s hy⟩

end IsGlueingMotion

end FarTopology.ConformalBlocks.Skein

end
