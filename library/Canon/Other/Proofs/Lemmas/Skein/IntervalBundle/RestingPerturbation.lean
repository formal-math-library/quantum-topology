import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Interior
import Canon.Other.Proofs.Lemmas.Skein.GenericProjection.Weighted
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.PerturbedFamily
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.RestingParameters
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.VerticalLine
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Window

/-!
# Perturbing a family that rests outside an open set of the surface

In a family of framed links that rests near every parameter whose point starts outside an open
set `U`, and whose resting points there have an immersed shadow without double points, there are
small perturbations that rest outside `U` as well, move in one coordinate only over a window in
`U`, and are generic.
-/

noncomputable section

open Set Filter Bundle Function Topology MeasureTheory Module
open scoped Manifold ContDiff

namespace Canon.FramedLink

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {p : M → F}

/-- A perturbation `G`, defined for coefficients in the ball of radius `r`, of a family resting
outside `U`. -/
structure IsRestingPerturbation (o : ManifoldOrientation J M) (I : ModelWithCorners ℝ E H)
    [IsManifold I ∞ F] (p : M → F) (U : Set F) {n m : ℕ}
    (Φ : Fin n → ℝ × ℝ → TangentBundle J M)
    (G : Fin n → (ℝ × ℝ) × (Fin n → Fin 3 → Fin m → E') → TangentBundle J M) (r : ℝ) : Prop where
  radius : 0 < r
  smooth : ∀ i, ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin n → Fin 3 → Fin m → E')) J.tangent ∞ (G i)
    (univ ×ˢ Metric.ball 0 r)
  periodic : ∀ i a θ, Periodic (fun t => G i ((a, t), θ)) 1
  apply_zero : ∀ i q, G i (q, 0) = Φ i q
  interior : ∀ i q, ∀ θ ∈ Metric.ball 0 r, J.IsInteriorPoint (G i (q, θ)).proj
  rest : ∀ i t, p (Φ i (0, t)).proj ∉ U →
    ∀ᶠ t' in 𝓝 t, ∀ a θ, G i ((a, t'), θ) = Φ i (0, t')
  mem : ∀ i a t, a ∈ Icc (0 : ℝ) 1 → ∀ θ ∈ Metric.ball 0 r, p (G i ((a, t), θ)).proj ∉ U →
    p (Φ i (0, t)).proj ∉ U
  generic : ∀ σ : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (σ i) ∧ ∀ t, σ i t ∈ Icc (0 : ℝ) 1) →
    ∀ [MeasurableSpace (Fin n → Fin 3 → Fin m → E')] [BorelSpace (Fin n → Fin 3 → Fin m → E')]
      (μ : Measure (Fin n → Fin 3 → Fin m → E')) [μ.IsAddHaarMeasure],
      μ {θ | θ ∈ Metric.ball 0 r ∧ ∃ h : IsFramedLinkBand fun i t => G i ((σ i t, t), θ),
        ¬(⟨n, _, h⟩ : FramedLink J M).IsRegularShadow I p} = 0
  coordinate : ∀ l : Fin m,
    (∀ i a t, a ∈ Icc (0 : ℝ) 1 → ∀ θ θ', (∀ j l', l' ≠ l → θ i j l' = θ' i j l') →
      G i ((a, t), θ) = G i ((a, t), θ')) ∨
    ∃ (W : FibreWindow I o p) (K : Set F), range W.base ⊆ U ∧ IsCompact K ∧ K ⊆ range W.base ∧
      ∀ i a t, a ∈ Icc (0 : ℝ) 1 →
        (∀ θ θ', (∀ j l', l' ≠ l → θ i j l' = θ' i j l') → G i ((a, t), θ) = G i ((a, t), θ')) ∨
          ∀ θ ∈ Metric.ball 0 r, p (G i ((a, t), θ)).proj ∈ K

/-- A family that rests outside `U`, immersed and one to one there, has generic small
perturbations that rest there too. -/
theorem exists_isRestingPerturbation (hE : finrank ℝ E = 2) {s : F → M}
    (hps : IsIntervalBundleWithZeroSection I J p s) (o : ManifoldOrientation J M) {U : Set F}
    (hU : IsOpen U) {n : ℕ} {Φ : Fin n → ℝ × ℝ → TangentBundle J M} (hΦ : IsSmoothFamily Φ)
    (hint : ∀ i q, J.IsInteriorPoint (Φ i q).proj)
    (hrest : ∀ i t,
      (∀ a, p (Φ i (a, t)).proj ∈ U) ∨ ∀ᶠ t' in 𝓝 t, ∀ a, Φ i (a, t') = Φ i (0, t'))
    (himm : ∀ i t, p (Φ i (0, t)).proj ∉ U → (hΦ.member 0).shadowVelocity I p i t ≠ 0)
    (hone : ∀ i j s t, p (Φ i (0, s)).proj ∉ U → p (Φ i (0, s)).proj = p (Φ j (0, t)).proj →
      p (Φ j (0, t)).proj ∉ U → (Φ i (0, s)).proj = (Φ j (0, t)).proj) :
    ∃ (m : ℕ) (G : Fin n → (ℝ × ℝ) × (Fin n → Fin 3 → Fin m → E') → TangentBundle J M) (r : ℝ),
      IsRestingPerturbation o I p U Φ G r := by
  classical
  have hp : ContMDiff J I ∞ p := hps.1
  set L₀ : FramedLink J M := hΦ.member 0
  -- the parameters that start outside
  set R : Fin n → Set ℝ := fun i => {t | p (Φ i (0, t)).proj ∉ U}
  have hR : ∀ i, IsClosed (R i) := fun i => hU.isClosed_compl.preimage
    (hp.continuous.comp ((L₀.contMDiff_curve i).continuous))
  have hRper : ∀ i, Periodic (· ∈ R i) 1 := fun i t => by
    show (p (Φ i (0, t + 1)).proj ∉ U) = (p (Φ i (0, t)).proj ∉ U)
    rw [show Φ i (0, t + 1) = Φ i (0, t) from (hΦ.2 0).periodic i t]
  have hin : ∀ i t, t ∉ R i → ∀ a, p (Φ i (a, t)).proj ∈ U := fun i t ht a => by
    rcases hrest i t with h | h
    · exact h a
    · rw [h.self_of_nhds a]
      exact not_not.1 ht
  obtain ⟨O₁, hO₁, hO₁per, hRO₁, hO₁imm, hO₁one⟩ := exists_open_oneToOne hp L₀ hR hRper himm
    fun i j s hs t ht e => hone i j s t hs e ht
  set O : Fin n → Set ℝ := fun i => O₁ i ∩ interior {t | ∀ a, Φ i (a, t) = Φ i (0, t)}
  have hOper : ∀ i, Periodic (· ∈ O i) 1 := fun i t => by
    refine propext (and_congr (iff_of_eq (hO₁per i t)) ?_)
    have hset : (fun t : ℝ => t + 1) ⁻¹' {t | ∀ a, Φ i (a, t) = Φ i (0, t)} =
        {t | ∀ a, Φ i (a, t) = Φ i (0, t)} := ext fun u => forall_congr' fun a => by
      rw [show Φ i (a, u + 1) = Φ i (a, u) from (hΦ.2 a).periodic i u,
        show Φ i (0, u + 1) = Φ i (0, u) from (hΦ.2 0).periodic i u]
    have h := (Homeomorph.addRight (1 : ℝ)).preimage_interior
      {t | ∀ a, Φ i (a, t) = Φ i (0, t)}
    simp only [Homeomorph.coe_addRight, hset] at h
    exact (Set.ext_iff.1 h t).trans Iff.rfl
  have hRO : ∀ i, R i ⊆ O i := fun i t ht => ⟨hRO₁ i ht, mem_interior_iff_mem_nhds.2
    (by rcases hrest i t with h | h; exacts [absurd (h 0) ht, h])⟩
  choose ρ hρ hρper hρ01 hρ0 hρ1 using fun i => exists_periodic_cutoff (hR i)
    ((hO₁ i).inter isOpen_interior) (hRO i) (hRper i) (hOper i)
  -- the part that moves, over the times in `[0, 1]`
  set T : Fin n → Set ℝ := fun i => closure {t | ρ i t ≠ 0} with hT
  have hTR : ∀ i t, t ∈ T i → t ∉ R i := fun i t ht hR' => by
    obtain ⟨u, hu, hu'⟩ := mem_closure_iff_nhds.1 ht _ (hρ0 i t hR')
    exact hu' hu
  set Γ : Set F := ⋃ i, (fun q => p (Φ i q).proj) '' (Icc (0 : ℝ) 1 ×ˢ (T i ∩ Icc 0 1))
  have hcont : ∀ i, Continuous fun q => p (Φ i q).proj := fun i =>
    hp.continuous.comp ((FiberBundle.continuous_proj E' _).comp (hΦ.1 i).continuous)
  have hΓc : IsClosed Γ := isClosed_iUnion_of_finite fun i =>
    ((isCompact_Icc.prod (isCompact_Icc.inter_left isClosed_closure)).image (hcont i)).isClosed
  have hΓU : Γ ⊆ U := iUnion_subset fun i => image_subset_iff.2 fun q hq =>
    hin i q.2 (hTR i q.2 hq.2.1) q.1
  have hfrac : ∀ i (a t : ℝ), ρ i (Int.fract t) = ρ i t ∧ Φ i (a, Int.fract t) = Φ i (a, t) :=
    fun i a t => by
      have h1 := (hρper i).sub_int_mul_eq (x := t) ⌊t⌋
      have h2 := ((hΦ.2 a).periodic i).sub_int_mul_eq (x := t) ⌊t⌋
      rw [mul_one] at h1 h2
      exact ⟨h1, h2⟩
  have hmoveΓ : ∀ i a t, a ∈ Icc (0 : ℝ) 1 → ρ i t ≠ 0 → p (Φ i (a, t)).proj ∈ Γ :=
    fun i a t ha ht => by
      refine mem_iUnion.2 ⟨i, (a, Int.fract t), ⟨ha, subset_closure ?_, Int.fract_nonneg t,
        (Int.fract_lt_one t).le⟩, ?_⟩
      · show ρ i (Int.fract t) ≠ 0
        rwa [(hfrac i a t).1]
      · show p (Φ i (a, Int.fract t)).proj = _
        rw [(hfrac i a t).2]
  obtain ⟨m, comp, box, V, Q, K, hQ, -, hK, hKQ, hsurj⟩ := Skein.exists_isPerturbation_cover
    hΦ.1 (fun i a => (hΦ.2 a).periodic i) hint
    ((fun W : FibreWindow I o p => p ⁻¹' range W.base) ''
      {W | range W.base ⊆ U ∨ Disjoint (range W.base) Γ})
    (fun _ ⟨W, _, hW⟩ => hW ▸ (W.isSurfaceWindow.isOpen_range hE).preimage hp.continuous)
    (fun y hy => by
      by_cases hyU : p y ∈ U
      · obtain ⟨W, hW, hWU⟩ :=
          exists_fibreWindow hE o hps ((hps.isInteriorPoint_iff y).1 hy) (hU.mem_nhds hyU)
        exact ⟨_, mem_image_of_mem _ (.inl hWU), ⟨0, hW⟩⟩
      · obtain ⟨W, hW, hWΓ⟩ := exists_fibreWindow hE o hps ((hps.isInteriorPoint_iff y).1 hy)
          (hΓc.isOpen_compl.mem_nhds fun h => hyU (hΓU h))
        exact ⟨_, mem_image_of_mem _ (.inr (subset_compl_iff_disjoint_right.1 hWΓ)), ⟨0, hW⟩⟩)
  have hKW : ∀ l, ∃ W : FibreWindow I o p,
      (range W.base ⊆ U ∨ Disjoint (range W.base) Γ) ∧ p '' K l ⊆ range W.base := fun l => by
    obtain ⟨-, ⟨W, hW, rfl⟩, hKl⟩ := (hK l).2
    exact ⟨W, hW, image_subset_iff.2 hKl⟩
  choose W hWok hKW using hKW
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hQ.isOpen 0 hQ.zero_mem
  obtain ⟨ε, hε, hεδ⟩ := Metric.eventually_nhds_iff.1
    (Skein.eventually_trigPath_mem (n := n) (Metric.ball_mem_nhds (0 : Fin m → E') hδ))
  let Θ := Fin n → Fin 3 → Fin m → E'
  let G : Fin n → (ℝ × ℝ) × Θ → TangentBundle J M := fun i x =>
    Q i (x.1, ρ i x.1.2 • Skein.trigPath (x.2 i) x.1.2)
  have hscale : ∀ i t, ∀ v ∈ Metric.ball (0 : Fin m → E') δ, ρ i t • v ∈ Metric.ball 0 δ :=
    fun i t v hv => (convex_ball 0 δ).smul_mem_of_zero_mem (Metric.mem_ball_self hδ) hv (hρ01 i t)
  have hball : ∀ θ ∈ Metric.ball (0 : Θ) ε, ∀ i t, ρ i t • Skein.trigPath (θ i) t ∈ V :=
    fun θ hθ i t => hδV (hscale i t _ (hεδ hθ i t))
  have hGs : ∀ i, ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × Θ) J.tangent ∞ (G i) (univ ×ˢ Metric.ball 0 ε) :=
    fun i => (hQ.smooth i).comp ((contDiff_fst.prodMk (((hρ i).comp (contDiff_snd.comp
      contDiff_fst)).smul (Skein.contDiff_trigPath.comp (((contDiff_apply ℝ _ i).comp
        contDiff_snd).prodMk (contDiff_snd.comp contDiff_fst)))))).contMDiff.contMDiffOn
      fun x hx => ⟨trivial, hball _ hx.2 i _⟩
  have hGper : ∀ i (a : ℝ) θ, Periodic (fun t => G i ((a, t), θ)) 1 := fun i a θ t => by
    simp only [G, Skein.periodic_trigPath (θ i) t, hρper i t]
    exact hQ.periodic i a _ t
  have hG0 : ∀ i q, G i (q, 0) = Φ i q := fun i q => by
    show Q i (q, ρ i q.2 • Skein.trigPath (0 : Fin 3 → Fin m → E') q.2) = _
    simp [Skein.trigPath, hQ.apply_zero]
  have hfix : ∀ i a t θ, ρ i t = 0 → G i ((a, t), θ) = Φ i (0, t) := fun i a t θ h => by
    have ht : t ∈ O i := hρ1 i t (by rw [h]; norm_num)
    show Q i ((a, t), ρ i t • _) = _
    rw [h, zero_smul, hQ.apply_zero]
    exact interior_subset (s := {t | ∀ a, Φ i (a, t) = Φ i (0, t)}) ht.2 a
  have hmem : ∀ᶠ θ in 𝓝 (0 : Θ), ∀ i, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (T i ∩ Icc 0 1),
      p (G i (q, θ)).proj ∈ U := by
    refine eventually_all.2 fun i => (isCompact_Icc.prod (isCompact_Icc.inter_left
      isClosed_closure)).eventually_forall_of_forall_eventually fun q hq => ?_
    have hc : ContinuousAt (fun w : (ℝ × ℝ) × Θ => p (G i w).proj) (q, 0) :=
      hp.continuous.continuousAt.comp (contMDiffAt_proj_comp ((hGs i).contMDiffAt
        ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds
          ⟨trivial, Metric.mem_ball_self hε⟩))).continuousAt
    exact (continuous_swap.tendsto' ((0 : Θ), q) (q, 0) rfl).eventually
      (hc.eventually_mem (hU.mem_nhds (by rw [hG0]; exact hin i q.2 (hTR i q.2 hq.2.1) q.1)))
  obtain ⟨r, hr, hrmem⟩ := Metric.eventually_nhds_iff_ball.1
    (hmem.and (Metric.ball_mem_nhds (0 : Θ) hε))
  have hrε : Metric.ball (0 : Θ) r ⊆ Metric.ball 0 ε := fun θ hθ => (hrmem θ hθ).2
  refine ⟨m, G, r, ⟨hr, fun i => (hGs i).mono (prod_mono subset_rfl hrε), hGper, hG0,
    fun i q θ hθ => hQ.interior i q _ (hball θ (hrε hθ) i _), fun i t ht => ?_,
    fun i a t ha θ hθ hout => ?_, fun σ hσ => ?_, fun l => ?_⟩⟩
  · filter_upwards [hρ0 i t ht] with t' ht' a θ using hfix i a t' θ ht'
  · by_cases h : ρ i t = 0
    · rwa [hfix i a t θ h] at hout
    · refine absurd ?_ hout
      have := (hrmem θ hθ).1 i (a, Int.fract t) ⟨ha, subset_closure (by
        show ρ i (Int.fract t) ≠ 0
        rwa [(hfrac i a t).1]), Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
      have hper := (hGper i a θ).sub_int_mul_eq (x := t) ⌊t⌋
      rw [mul_one] at hper
      exact (congrArg (fun z => p (TotalSpace.proj z)) hper) ▸ this
  · intro _ _ μ _
    refine measure_mono_null ?_ (null_setOf_not_isRegularShadow_weighted hE hp
        (Q := fun i x => Q i ((σ i x.1, x.1), x.2)) Metric.isOpen_ball (Metric.mem_ball_self hδ)
        (convex_ball 0 δ) (fun i => ?_) hρ hρ01 (fun i t v hv => ?_) (fun i t _ v hv => ?_)
        (fun i t ht => ?_) (fun i j a b ha hb e => ?_) μ)
    · rintro θ ⟨hθ, hb, hreg⟩
      exact ⟨fun i t => hεδ (hrε hθ) i t, hb, hreg⟩
    · exact (hQ.smooth i).comp (((((hσ i).1.comp contDiff_fst).prodMk contDiff_fst).prodMk
        contDiff_snd).contMDiff.contMDiffOn) fun x hx => ⟨trivial, hδV hx.2⟩
    · exact (hps.isInteriorPoint_iff _).1 (hQ.interior i _ v (hδV hv))
    · obtain ⟨Wv, hWv, -⟩ := exists_fibreWindow hE o hps
        ((hps.isInteriorPoint_iff _).1 (hQ.interior i (σ i t, t) v (hδV hv))) univ_mem
      have hd : MDifferentiableAt 𝓘(ℝ, Fin m → E') J (fun w => (Q i ((σ i t, t), w)).proj) v :=
        ((Skein.contMDiffAt_proj_comp ((hQ.smooth i).contMDiffAt
          ((isOpen_univ.prod hQ.isOpen).mem_nhds ⟨trivial, hδV hv⟩))).comp v
            (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
      rw [show (fun w => p (Q i ((σ i t, t), w)).proj) =
        p ∘ fun w => (Q i ((σ i t, t), w)).proj from rfl,
        mfderiv_comp v (hp.mdifferentiable (by simp) _) hd]
      exact (hps.isLineFibred.surjective _).comp (hsurj i _ ((hσ i).2 t) v (hδV hv))
    · have hnear : (fun u => p (Q i ((σ i u, u), 0)).proj) =ᶠ[𝓝 t]
          fun u => p (L₀.curve i u) := by
        filter_upwards [isOpen_interior.mem_nhds (hρ1 i t (by rw [ht]; norm_num)).2] with u hu
        rw [hQ.apply_zero, interior_subset (s := {t | ∀ a, Φ i (a, t) = Φ i (0, t)}) hu]
        rfl
      simp only [curveVelocity, hnear.mfderiv_eq]
      exact hO₁imm i t (hρ1 i t (by rw [ht]; norm_num)).1
    · have h : ∀ i a, ρ i a = 0 → (Q i ((σ i a, a), 0)).proj = L₀.curve i a := fun i a h => by
        rw [hQ.apply_zero, interior_subset (s := {t | ∀ a, Φ i (a, t) = Φ i (0, t)})
          (hρ1 i a (by rw [h]; norm_num)).2]
        rfl
      simp only [h i a ha, h j b hb] at e ⊢
      exact hO₁one i j a (hρ1 i a (by rw [ha]; norm_num)).1 b (hρ1 j b (by rw [hb]; norm_num)).1 e
  · have hdep : ∀ i a t, ¬(comp l = i ∧ (a, t) ∈ box l ∧ ρ i t ≠ 0) →
        ∀ θ θ', (∀ j l', l' ≠ l → θ i j l' = θ' i j l') → G i ((a, t), θ) = G i ((a, t), θ') := by
      intro i a t hnot θ θ' hθ
      by_cases h : ρ i t = 0
      · rw [hfix i a t θ h, hfix i a t θ' h]
      refine hQ.depends i (a, t) _ _ fun l' hl' hbox => ?_
      have hne : l' ≠ l := fun e => hnot (e ▸ ⟨hl', hbox, h⟩)
      simp only [Skein.trigPath, Pi.add_apply, Pi.smul_apply, hθ 0 l' hne, hθ 1 l' hne,
        hθ 2 l' hne]
    rcases hWok l with hWU | hWΓ
    · refine .inr ⟨W l, p '' K l, hWU, (hK l).1.image hp.continuous, hKW l, fun i a t ha => ?_⟩
      by_cases h : comp l = i ∧ (a, t) ∈ box l ∧ ρ i t ≠ 0
      · obtain ⟨rfl, hbox, -⟩ := h
        exact .inr fun θ hθ => mem_image_of_mem p (hKQ l _ hbox _ (hball θ (hrε hθ) _ t))
      · exact .inl (hdep i a t h)
    · refine .inl fun i a t ha => hdep i a t fun ⟨hc, hbox, hne⟩ => ?_
      subst hc
      refine Set.disjoint_left.1 hWΓ (hKW l (mem_image_of_mem p ?_)) (hmoveΓ _ a t ha hne)
      rw [← hQ.apply_zero (comp l) (a, t)]
      exact hKQ l _ hbox 0 hQ.zero_mem

end Canon.FramedLink

end
