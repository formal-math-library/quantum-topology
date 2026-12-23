import Canon.Other.Proofs.Lemmas.Topology.Plane.Smoothing.ArcStraightening
import Canon.Other.Proofs.Lemmas.Topology.Plane.Smoothing.CircleLift
import Canon.Other.Proofs.Lemmas.Topology.Plane.Smoothing.Interpolation

/-!
# Smoothing a plane embedding on a disc

An embedding of an open set of the plane, regular near a relatively closed set, is changed on a
compact set, keeping its image, into one regular near that set and on a given disc inside.

## Main results

* `Canon.exists_regular_on_ball`: the change on the unit disc.
-/

noncomputable section

open Complex Set Filter Metric Function
open scoped Topology Real ContDiff ComplexConjugate

namespace Canon

/-- A map of logarithmic coordinates keeping real parts keeps norms. -/
lemma norm_expConj_twistLog (μ v : ℝ → ℝ) (z : ℂ) : ‖expConj (twistLog μ v) z‖ = ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | h
  · simp [expConj]
  · rw [expConj, if_neg h, norm_exp, twistLog_re, log_re, Real.exp_log (norm_pos_iff.2 h)]

/-- A straightened embedding can be chosen to turn the circle in the positive sense: then the
change of variable on the circle has an increasing lift of degree one. -/
lemma exists_straightening_lift {g : ℂ → ℂ} {O P : Set ℂ} (hge : IsDiscEmbedding g) (hO : IsOpen O)
    (hreg : ∀ z ∈ O, IsRegularAt g z) (hP : IsCompact P) (hPO : P ⊆ O) :
    ∃ (F : ℂ → ℂ) (A : Set ℂ) (L : ℝ → ℝ), IsOpen A ∧ P ⊆ A ∧ A ⊆ O ∧
      IsDiscEmbedding F ∧ F '' ball 0 1 = g '' ball 0 1 ∧
      F '' closedBall 0 1 = g '' closedBall 0 1 ∧ (∀ z ∈ ball (0 : ℂ) 1, IsRegularAt F z) ∧
      (∀ ζ, ‖ζ‖ = 1 → ∀ p ∈ A, ‖p‖ = 1 → F ζ = g p → ∃ Q, IsRegularAt Q ζ ∧ Q ζ = p ∧
        ∀ᶠ y in 𝓝[closedBall 0 1] ζ, g (Q y) = F y) ∧
      Continuous L ∧ StrictMono L ∧ (∀ θ, L (θ + 2 * π) = L θ + 2 * π) ∧
      ∀ θ : ℝ, g (exp (θ * I)) = F (exp (L θ * I)) := by
  obtain ⟨F₀, A, hA, hPA, hAO, hF₀, hF₀b, hF₀c, hF₀r, hF₀Q⟩ :=
    exists_straightening_near hge hO hreg hP hPO
  set e : ℝ → ℂ := fun θ => exp (θ * I)
  have hes : ∀ θ, ‖e θ‖ = 1 := fun θ => by simp [e, norm_exp]
  set G := invFunOn F₀ (closedBall 0 1)
  have hsph : F₀ '' sphere 0 1 = g '' sphere 0 1 := by
    rw [hF₀.image_sphere, hge.image_sphere, hF₀b, hF₀c]
  have hG : ∀ z ∈ sphere (0 : ℂ) 1, G (g z) ∈ sphere (0 : ℂ) 1 ∧ F₀ (G (g z)) = g z :=
    fun z hz => by
      obtain ⟨y, hy, hye⟩ : g z ∈ F₀ '' sphere 0 1 := hsph ▸ mem_image_of_mem g hz
      have : G (g z) = y := hye ▸ hF₀.injOn.leftInvOn_invFunOn (sphere_subset_closedBall hy)
      exact ⟨this ▸ hy, this ▸ hye⟩
  have hes' : ∀ θ, e θ ∈ sphere (0 : ℂ) 1 := fun θ => mem_sphere_zero_iff_norm.2 (hes θ)
  obtain ⟨L, hLc, hLm, hL1, hLh⟩ := exists_strictMono_lift (h := fun z => G (g z))
    ((continuousOn_invFunOn (isCompact_closedBall _ _) hF₀.continuousOn hF₀.injOn).comp
      (hge.continuousOn.mono sphere_subset_closedBall) fun z hz =>
        ⟨_, sphere_subset_closedBall (hG z hz).1, (hG z hz).2⟩)
    (fun a ha b hb hab => hge.injOn (sphere_subset_closedBall ha) (sphere_subset_closedBall hb)
      (by rw [← (hG a ha).2, ← (hG b hb).2]; exact congrArg F₀ hab))
    fun z hz => (hG z hz).1
  rcases hLh with h | h
  · refine ⟨F₀, A, L, hA, hPA, hAO, hF₀, hF₀b, hF₀c, hF₀r, hF₀Q, hLc, hLm, hL1, fun θ => ?_⟩
    rw [← (hG _ (hes' θ)).2]
    exact congrArg F₀ (h θ)
  · have hcs : ∀ r, conj '' closedBall (0 : ℂ) r = closedBall 0 r ∧
        conj '' ball (0 : ℂ) r = ball 0 r := fun r => by
      constructor <;> ext z <;>
        refine ⟨fun ⟨y, hy, hye⟩ => ?_, fun hz => ⟨conj z, ?_, conj_conj z⟩⟩
      all_goals first
        | (rw [← hye]; simpa using hy)
        | simpa using hz
    have hcb : MapsTo conj (closedBall (0 : ℂ) 1) (closedBall 0 1) := fun z hz => by simpa using hz
    refine ⟨F₀ ∘ conj, A, L, hA, hPA, hAO, ⟨hF₀.continuousOn.comp continuous_conj.continuousOn hcb,
      hF₀.injOn.comp (starRingEnd ℂ).injective.injOn hcb⟩, by rw [image_comp, (hcs 1).2, hF₀b],
      by rw [image_comp, (hcs 1).1, hF₀c],
      fun z hz => (hF₀r _ (by simpa using hz)).comp (.conj z), fun ζ hζ p hp hp1 hFp => ?_,
      hLc, hLm, hL1, fun θ => ?_⟩
    · obtain ⟨Q, hQ, hQζ, hQe⟩ := hF₀Q (conj ζ) (by simpa using hζ) p hp hp1 hFp
      exact ⟨Q ∘ conj, hQ.comp (.conj ζ), hQζ,
        (continuous_conj.continuousAt.continuousWithinAt.tendsto_nhdsWithin hcb).eventually hQe⟩
    · show g (e θ) = F₀ (conj (e (L θ)))
      rw [← (hG _ (hes' θ)).2]
      refine congrArg F₀ ?_
      rw [show e (L θ) = conj (G (g (e θ))) from (h θ).symm, conj_conj]

/-- A lift of a map of the circle is smooth with positive derivative where the map has a regular
extension to the closed disc. -/
lemma contDiffAt_lift {k ψ : ℂ → ℂ} {L : ℝ → ℝ} (hLc : Continuous L) (hLm : StrictMono L)
    (hk₀e : ∀ θ : ℝ, k (exp (θ * I)) = exp (L θ * I)) {θ : ℝ}
    (hψ : IsRegularAt ψ (exp (θ * I)))
    (hψe : ψ =ᶠ[𝓝[closedBall 0 1] exp (θ * I)] k) :
    ContDiffAt ℝ ∞ L θ ∧ 0 < deriv L θ := by
  set e : ℝ → ℂ := fun θ => exp (θ * I)
  have hec : ∀ θ, e θ ∈ closedBall (0 : ℂ) 1 := fun θ => by simp [e, norm_exp]
  have heS : ContDiff ℝ ∞ e := (ofRealCLM.contDiff.mul contDiff_const).cexp
  have heq : ∀ᶠ x in 𝓝 θ, ψ (e x) = e (L x) := by
    have ht : Tendsto e (𝓝 θ) (𝓝[closedBall 0 1] (e θ)) :=
      tendsto_nhdsWithin_iff.2 ⟨heS.continuous.tendsto _, Eventually.of_forall hec⟩
    filter_upwards [ht.eventually hψe] with x hx
    rw [hx, hk₀e]
  have hc : ContDiffAt ℝ ∞ (fun x => ψ (e x) * e (-L θ)) θ :=
    (hψ.contDiffAt.comp θ heS.contDiffAt).mul contDiffAt_const
  have hone : ψ (e θ) * e (-L θ) = 1 := by
    rw [heq.self_of_nhds]
    simp [e, ← exp_add]
  have hlog : ∀ᶠ x in 𝓝 θ, L x = L θ + (log (ψ (e x) * e (-L θ))).im := by
    have hsmall : ∀ᶠ x in 𝓝 θ, |L x - L θ| < π :=
      ((hLc.sub continuous_const).abs.continuousAt).eventually_lt_const (by simp [Real.pi_pos])
    filter_upwards [heq, hsmall] with x hx hx'
    rw [hx, show e (L x) * e (-L θ) = exp (((L x - L θ : ℝ) : ℂ) * I) by
      simp only [e, ← exp_add]; push_cast; ring_nf, log_exp]
    · simp
    · simpa using (abs_lt.1 hx').1
    · simpa using (abs_lt.1 hx').2.le
  have hsm : ContDiffAt ℝ ∞ L θ := by
    refine (contDiffAt_const.add (imCLM.contDiff.contDiffAt.comp θ (ContDiffAt.comp θ (g := log)
      ?_ hc))).congr_of_eventuallyEq hlog
    rw [hone]
    exact (contDiffAt_log (n := ∞) one_mem_slitPlane).restrict_scalars ℝ
  refine ⟨hsm, hLm.monotone.deriv_nonneg.lt_of_ne fun h0 => ?_⟩
  have hed : ∀ x, HasDerivAt e (e x * I) x := fun x => by
    simpa [e] using ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const I).cexp
  have h1 := hψ.differentiableAt.hasFDerivAt.comp_hasDerivAt θ (hed θ)
  have h2 : HasDerivAt (fun x => e (L x)) 0 θ := by
    have := (hed (L θ)).scomp θ (hsm.differentiableAt (by simp)).hasDerivAt
    rwa [← h0, zero_smul] at this
  have h3 := h1.unique (h2.congr_of_eventuallyEq heq)
  exact mul_ne_zero (exp_ne_zero _) I_ne_zero (hψ.bijective.1 (h3.trans (map_zero _).symm))

/-- **Smoothing on the unit disc.** An embedding of an open set around the closed disc, regular
near a relatively closed set `K`, agrees off a compact set with an embedding with the same image
that is regular near `K` and on the open disc. -/
theorem exists_regular_on_ball {g : ℂ → ℂ} {N O K : Set ℂ} (hN : IsOpen N)
    (hball : closedBall (0 : ℂ) 1 ⊆ N) (hg : ContinuousOn g N) (hi : InjOn g N) (hO : IsOpen O)
    (hON : O ⊆ N) (hreg : ∀ z ∈ O, IsRegularAt g z) (hK : closure K ∩ N ⊆ K) (hKO : K ⊆ O) :
    ∃ (g' : ℂ → ℂ) (S O' : Set ℂ), IsCompact S ∧ S ⊆ N ∧ (∀ z, z ∉ S → g' z = g z) ∧
      ContinuousOn g' N ∧ InjOn g' N ∧ g' '' N = g '' N ∧ IsOpen O' ∧ O' ⊆ N ∧
      K ∪ ball 0 1 ⊆ O' ∧ ∀ z ∈ O', IsRegularAt g' z := by
  obtain ⟨δ₀, hδ₀, hδN⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hN hball
  rw [cthickening_closedBall hδ₀.le zero_le_one] at hδN
  set B := closedBall (0 : ℂ) (δ₀ + 1)
  have hKB : IsCompact (K ∩ B) := by
    have e : K ∩ B = closure K ∩ B :=
      subset_antisymm (inter_subset_inter_left _ subset_closure) fun z hz =>
        ⟨hK ⟨hz.1, hδN hz.2⟩, hz.2⟩
    rw [e]
    exact (isCompact_closedBall _ _).inter_left isClosed_closure
  set P := K ∩ sphere (0 : ℂ) 1
  have hP : IsCompact P := by
    have e : P = K ∩ B ∩ sphere 0 1 := by
      rw [inter_assoc, inter_eq_self_of_subset_right
        (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))]
    rw [e]
    exact hKB.inter_right isClosed_sphere
  have hge : IsDiscEmbedding g := ⟨hg.mono hball, hi.mono hball⟩
  obtain ⟨F, A, L, hA, hPA, hAO, hF, hFb, hFc, hFr, hFQ, hLc, hLm, hL1, hLF⟩ :=
    exists_straightening_lift hge hO hreg hP (inter_subset_left.trans hKO)
  set e : ℝ → ℂ := fun θ => exp (θ * I)
  have hes : ∀ θ, ‖e θ‖ = 1 := fun θ => by simp [e, norm_exp]
  have hec : ∀ θ, e θ ∈ closedBall (0 : ℂ) 1 := fun θ => mem_closedBall_zero_iff.2 (hes θ).le
  have hep : Periodic e (2 * π) := fun θ => by
    simp only [e]
    push_cast
    rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]
  set G := invFunOn F (closedBall 0 1)
  set k₀ : ℂ → ℂ := fun z => G (g z)
  have hk₀ : ∀ z ∈ closedBall (0 : ℂ) 1, k₀ z ∈ closedBall (0 : ℂ) 1 ∧ F (k₀ z) = g z :=
    fun z hz =>
      have h : g z ∈ F '' closedBall 0 1 := hFc ▸ mem_image_of_mem g hz
      ⟨invFunOn_mem h, invFunOn_eq h⟩
  have hk₀b : MapsTo k₀ (ball 0 1) (ball 0 1) := fun z hz =>
    hF.mapsTo_invFunOn (hFb ▸ mem_image_of_mem g hz)
  have hk₀c : ContinuousOn k₀ (closedBall 0 1) :=
    (continuousOn_invFunOn (isCompact_closedBall _ _) hF.continuousOn hF.injOn).comp
      hge.continuousOn fun z hz => ⟨_, (hk₀ z hz).1, (hk₀ z hz).2⟩
  have hk₀e : ∀ θ, k₀ (e θ) = e (L θ) := fun θ => by
    show G (g (e θ)) = e (L θ)
    rw [hLF]
    exact hF.injOn.leftInvOn_invFunOn (hec _)
  -- near the good part of the circle `k₀` is regular up to the circle
  have hext : ∀ p ∈ A, ‖p‖ = 1 → ∃ ψ, IsRegularAt ψ p ∧ ψ =ᶠ[𝓝[closedBall 0 1] p] k₀ := by
    intro p hp hp1
    have hpc : p ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hp1.le
    have hζ : ‖k₀ p‖ = 1 := by
      refine (mem_closedBall_zero_iff.1 (hk₀ p hpc).1).antisymm (not_lt.1 fun h => ?_)
      obtain ⟨z, hz, hze⟩ : F (k₀ p) ∈ g '' ball 0 1 :=
        hFb ▸ mem_image_of_mem F (mem_ball_zero_iff.2 h)
      rw [(hk₀ p hpc).2] at hze
      have := hge.injOn (ball_subset_closedBall hz) hpc hze
      rw [this, mem_ball_zero_iff, hp1] at hz
      exact lt_irrefl 1 hz
    obtain ⟨Q, hQ, hQζ, hQe⟩ := hFQ _ hζ p hp hp1 (hk₀ p hpc).2
    obtain ⟨ψ, hψ, -, hψl, -⟩ := hQ.exists_inverse
    rw [hQζ] at hψ
    refine ⟨ψ, hψ, ?_⟩
    have ht : Tendsto k₀ (𝓝[closedBall 0 1] p) (𝓝[closedBall 0 1] (k₀ p)) :=
      (hk₀c p hpc).tendsto_nhdsWithin fun z hz => (hk₀ z hz).1
    have hQN : ∀ᶠ y in 𝓝 (k₀ p), Q y ∈ N :=
      hQ.continuousAt.eventually_mem (hN.mem_nhds (hQζ.symm ▸ hball hpc))
    filter_upwards [ht.eventually ((hQe.and (nhdsWithin_le_nhds hψl)).and (nhdsWithin_le_nhds hQN)),
      self_mem_nhdsWithin] with z ⟨⟨hz1, hz2⟩, hz3⟩ hzc
    have : Q (k₀ z) = z := hi hz3 (hball hzc) (hz1.trans (hk₀ z hzc).2)
    rwa [this] at hz2
  have hLs : ∀ θ : ℝ, e θ ∈ A → ContDiffAt ℝ ∞ L θ ∧ 0 < deriv L θ := fun θ hθ =>
    let ⟨_, hψ, hψe⟩ := hext _ hθ (hes θ)
    contDiffAt_lift hLc hLm hk₀e hψ hψe
  obtain ⟨M, hMs, hMd, hM1, hMP⟩ :=
    exists_smooth_lift_eq_near hLc hLm.monotone hL1 hA hLs hP hPA
  -- where the two lifts differ
  set bad := e '' closure {θ | θ ∈ Icc 0 (2 * π) ∧ L θ ≠ M θ}
  have hbadc : IsCompact bad := (isCompact_Icc.closure_of_subset fun θ hθ => hθ.1).image
    (show Continuous e by fun_prop)
  have hLM : ∀ θ, e θ ∉ bad → L θ = M θ := fun θ hθ => by
    have hp : Periodic (fun θ => (L θ - M θ, e θ)) (2 * π) := fun θ => by
      simp [hL1, hM1, hep θ]
    obtain ⟨θ', hθ', hee⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos θ
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hee
    by_contra hne
    exact hθ ⟨θ', subset_closure ⟨Ico_subset_Icc_self hθ', fun he => hne (by
      simp only at h1; linarith)⟩, h2.symm⟩
  have hPbad : ∀ p ∈ P, p ∉ bad := by
    rintro _ hp ⟨θ, hθ, rfl⟩
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 hθ _ (hMP θ hp)
    exact hx'.2 (show M x = L x from hx).symm
  -- the smooth model of the map of the circle
  set μ : ℝ → ℝ := fun r => Real.smoothTransition (r + 2)
  have hμs : ContDiff ℝ ∞ μ := Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  have hμ01 : ∀ r, μ r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set v : ℝ → ℝ := fun θ => M θ - θ
  have hvp : Periodic v (2 * π) := fun θ => by simp only [v, hM1]; ring
  have hvs : ContDiff ℝ ∞ v := hMs.sub contDiff_id
  have hH : IsShiftMap (twistLog μ v) := isShiftMap_twistLog hvp (c := -2) fun r hr =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hHT : ∀ u, IsRegularAt (twistLog μ v) u := fun u => isRegularAt_twistLog hμs hvs (by
    rw [show deriv v u.im = deriv M u.im - 1 from
      ((hMs.differentiable (by simp) _).hasDerivAt.sub (hasDerivAt_id _)).deriv]
    obtain ⟨h0, h1⟩ := hμ01 u.re
    rcases h0.eq_or_lt with h | h
    · simp [← h]
    · nlinarith [mul_pos h (hMd u.im)])
  set H := hH.homeomorph (continuous_twistLog hμs.continuous hvs.continuous)
    (bijective_twistLog hvs.continuous hvp (by
      simpa [v] using strictMono_of_deriv_pos hMd) hμ01)
  have hHn : ∀ z, ‖H z‖ = ‖z‖ := norm_expConj_twistLog μ v
  have hHn' : ∀ z, ‖H.symm z‖ = ‖z‖ := fun z => by
    rw [← hHn (H.symm z), Homeomorph.apply_symm_apply]
  have hHe : ∀ θ : ℝ, H (e θ) = e (M θ) := fun θ => by
    show expConj (twistLog μ v) (exp (θ * I)) = e (M θ)
    rw [hH.expConj_exp]
    simp only [e, twistLog]
    congr 1
    simp [μ, v, Real.smoothTransition.one_of_one_le]
    ring
  have hHr : ∀ z, IsRegularAt H z := hH.isRegularAt hHT
  have hHr' : ∀ z, IsRegularAt H.symm z := fun z => by
    obtain ⟨ψ, hψ, -, -, hr⟩ := (hHr (H.symm z)).exists_inverse
    rw [H.apply_symm_apply] at hψ hr
    exact hψ.congr_of_eventuallyEq (hr.mono fun y hy => H.injective (by
      rw [H.apply_symm_apply]; exact hy.symm))
  set k : ℂ → ℂ := fun z => H.symm (k₀ z)
  have harg : ∀ z : ℂ, ‖z‖ = 1 → e (arg z) = z := fun z hz => by
    have := norm_mul_exp_arg_mul_I z
    rwa [hz, ofReal_one, one_mul] at this
  obtain ⟨Ψ, hΨc, hΨbij, hΨb, hΨr, hΨfix, hΨk⟩ := exists_interpolation (k := k) (A := A \ bad)
    (P := P) (hA.sdiff hbadc.isClosed) (H.symm.continuous.comp_continuousOn hk₀c)
    (fun z hz => mem_closedBall_zero_iff.2 (by
      rw [hHn']; exact mem_closedBall_zero_iff.1 (hk₀ z hz).1))
    (fun z hz => mem_ball_zero_iff.2 (by rw [hHn']; exact mem_ball_zero_iff.1 (hk₀b hz)))
    (fun p hp hp1 => by
      show H.symm (k₀ p) = p
      rw [← harg p hp1, hk₀e, hLM _ (by rw [harg p hp1]; exact hp.2), ← hHe,
        Homeomorph.symm_apply_apply])
    (fun p hp hp1 => by
      obtain ⟨ψ, hψ, hψe⟩ := hext p hp.1 hp1
      exact ⟨H.symm ∘ ψ, (hHr' _).comp hψ, hψe.fun_comp H.symm⟩)
    (fun z hz => (hHr' (k₀ z)).contDiffAt.comp z (by
      have h1 : IsRegularAt G (g z) := by
        rw [← (hk₀ z (ball_subset_closedBall hz.2)).2]
        exact (hFr _ (hk₀b hz.2)).invFunOn (mem_of_superset
          (isOpen_ball.mem_nhds (hk₀b hz.2)) ball_subset_closedBall) hF.injOn
      exact (h1.comp (hreg z (hAO hz.1.1))).contDiffAt))
    hP (fun p hp => ⟨hPA hp, hPbad p hp⟩) inter_subset_right
  -- the twist outside
  set Λ := (StrictMono.orderIsoOfSurjective L hLm (surjective_of_degree_one hLc hL1)).toHomeomorph
  have hΛ : ∀ θ, Λ θ = L θ := fun θ => rfl
  have hLΛ : ∀ θ, L (Λ.symm θ) = θ := fun θ => Λ.apply_symm_apply θ
  set v' : ℝ → ℝ := fun θ => Λ.symm (M θ) - θ
  have hΛ1 : ∀ θ, Λ.symm (θ + 2 * π) = Λ.symm θ + 2 * π := fun θ => hLm.injective (by
    rw [hL1, hLΛ, hLΛ])
  have hv'p : Periodic v' (2 * π) := fun θ => by simp only [v', hM1, hΛ1]; ring
  have hv'c : Continuous v' := (Λ.symm.continuous.comp hMs.continuous).sub continuous_id
  -- the radius within which the map changes
  set U : Set ℂ := {z | z ≠ 0 ∧ (‖z‖⁻¹ : ℝ) • z ∉ bad}
  have hUo : IsOpen U := by
    have hc : ContinuousOn (fun z : ℂ => (‖z‖⁻¹ : ℝ) • z) {0}ᶜ :=
      (continuous_norm.continuousOn.inv₀ fun z hz => norm_ne_zero_iff.2 hz).smul continuousOn_id
    exact hc.isOpen_inter_preimage isOpen_compl_singleton hbadc.isClosed.isOpen_compl
  obtain ⟨δ, hδ, hδB, hδK⟩ : ∃ δ > 0, Real.exp δ ≤ δ₀ + 1 ∧
      ∀ z ∈ K, 1 ≤ ‖z‖ → ‖z‖ ≤ Real.exp δ → z ∈ U := by
    set R : Set ℂ := (K ∩ B ∩ {z | 1 ≤ ‖z‖}) \ U
    have hR : IsCompact R :=
      (hKB.inter_right (isClosed_le continuous_const continuous_norm)).diff hUo
    obtain ⟨m, hm, hmR⟩ : ∃ m > 1, ∀ z ∈ R, m ≤ ‖z‖ := by
      rcases R.eq_empty_or_nonempty with h | h
      · exact ⟨2, one_lt_two, by simp [h]⟩
      · obtain ⟨z₀, hz₀, hmin⟩ := hR.exists_isMinOn h continuous_norm.continuousOn
        refine ⟨‖z₀‖, lt_of_le_of_ne hz₀.1.2 fun h1 => hz₀.2 ⟨?_, ?_⟩, fun z hz => hmin hz⟩
        · exact norm_ne_zero_iff.1 (by rw [← h1]; exact one_ne_zero)
        · rw [← h1, inv_one, one_smul]
          exact hPbad _ ⟨hz₀.1.1.1, mem_sphere_zero_iff_norm.2 h1.symm⟩
    have h1 : (1 : ℝ) < min (δ₀ + 1) ((1 + m) / 2) := lt_min (by linarith) (by linarith)
    refine ⟨_, Real.log_pos h1, ?_, fun z hzK hz1 hz2 => ?_⟩
    · rw [Real.exp_log (by linarith)]; exact min_le_left _ _
    · rw [Real.exp_log (by linarith)] at hz2
      by_contra hzU
      have := hmR z ⟨⟨⟨hzK, mem_closedBall_zero_iff.2 (hz2.trans (min_le_left _ _))⟩, hz1⟩, hzU⟩
      linarith [hz2.trans (min_le_right _ _)]
  set ν : ℝ → ℝ := fun r => max 0 (1 - |r| / δ)
  have hνc : Continuous ν := by fun_prop
  have hν01 : ∀ r, ν r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) hδ.le))⟩
  have hν0 : ∀ r, δ ≤ |r| → ν r = 0 := fun r hr =>
    max_eq_left (sub_nonpos.2 ((one_le_div₀ hδ).2 hr))
  have hR : IsShiftMap (twistLog ν v') := isShiftMap_twistLog hv'p (c := -δ) fun r hr =>
    hν0 r (le_abs.2 (.inr (by linarith)))
  set R := hR.homeomorph (continuous_twistLog hνc hv'c)
    (bijective_twistLog hv'c hv'p (fun a b hab => by
      simp only [v', add_sub_cancel]
      exact hLm.lt_iff_lt.1 (by
        rw [hLΛ, hLΛ]; exact strictMono_of_deriv_pos hMd hab)) hν01)
  have hRn : ∀ z, ‖R z‖ = ‖z‖ := norm_expConj_twistLog ν v'
  have hRfar : ∀ z, Real.exp δ ≤ ‖z‖ → R z = z := fun z hz => by
    have hz0 : 0 < ‖z‖ := (Real.exp_pos δ).trans_le hz
    have hlog : δ ≤ (log z).re := by rwa [log_re, Real.le_log_iff_exp_le hz0]
    show expConj _ z = z
    rw [expConj, if_neg (norm_pos_iff.1 hz0), twistLog, hν0 _ (le_abs.2 (.inl hlog))]
    simp [exp_log (norm_pos_iff.1 hz0)]
  have hRU : ∀ z ∈ U, R z = z := fun z hz => by
    obtain ⟨hz0, hzb⟩ := hz
    have he : e (log z).im = (‖z‖⁻¹ : ℝ) • z := by
      rw [log_im, real_smul]
      have h1 := norm_mul_exp_arg_mul_I z
      push_cast
      rw [eq_inv_mul_iff_mul_eq₀ (by simpa using hz0)]
      exact h1
    have hv0 : v' (log z).im = 0 := by
      simp only [v', ← hLM _ (he ▸ hzb), ← hΛ, Homeomorph.symm_apply_apply, sub_self]
    show expConj _ z = z
    rw [expConj, if_neg hz0, twistLog, hv0]
    simp [exp_log hz0]
  have hRN : ∀ z ∈ N, R z ∈ N := fun z hz => by
    rcases le_or_gt (Real.exp δ) ‖z‖ with h | h
    · rwa [hRfar z h]
    · exact hδN (mem_closedBall_zero_iff.2 (by rw [hRn]; exact h.le.trans hδB))
  set gi : ℂ → ℂ := fun z => F (H (Ψ z))
  set g' : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 then gi z else g (R z)
  have hHm : MapsTo H (closedBall 0 1) (closedBall 0 1) := fun z hz =>
    mem_closedBall_zero_iff.2 (by rw [hHn]; exact mem_closedBall_zero_iff.1 hz)
  have hgi : BijOn gi (closedBall 0 1) (g '' closedBall 0 1) := by
    have hHbij : BijOn H (closedBall 0 1) (closedBall 0 1) :=
      ⟨hHm, H.injective.injOn, fun z hz => ⟨H.symm z, mem_closedBall_zero_iff.2 (by
        rw [hHn']; exact mem_closedBall_zero_iff.1 hz), H.apply_symm_apply z⟩⟩
    exact hFc ▸ (hF.injOn.bijOn_image.comp (hHbij.comp hΨbij))
  have hagree : ∀ z, ‖z‖ = 1 → gi z = g (R z) := fun z hz => by
    rw [← harg z hz]
    show F (H (Ψ (e (arg z)))) = g (R (e (arg z)))
    rw [hΨfix _ (hes _), hHe]
    have hRe : R (e (arg z)) = e (Λ.symm (M (arg z))) := by
      show expConj (twistLog ν v') (exp (arg z * I)) = _
      rw [hR.expConj_exp]
      simp only [e, twistLog]
      congr 1
      have : ν 0 = 1 := by simp [ν]
      simp [this, v']
      ring
    rw [hRe, hLF, hLΛ]
  have hg'out : ∀ z, 1 ≤ ‖z‖ → g' z = g (R z) := fun z hz => by
    by_cases h : ‖z‖ ≤ 1
    · simp only [g', if_pos h, hagree z (le_antisymm h hz)]
    · simp [g', h]
  have hg'in : ∀ z ∈ closedBall (0 : ℂ) 1, g' z = gi z := fun z hz =>
    if_pos (mem_closedBall_zero_iff.1 hz)
  have hg'c : ContinuousOn g' N := by
    have h1 : ContinuousOn g' (closedBall 0 1) :=
      ((hF.continuousOn.comp H.continuous.continuousOn hHm).comp hΨc hΨbij.mapsTo).congr hg'in
    have h2 : ContinuousOn g' (N ∩ {z | 1 ≤ ‖z‖}) :=
      (hg.comp R.continuous.continuousOn fun z hz => hRN z hz.1).congr fun z hz => hg'out z hz.2
    intro z hz
    rcases lt_trichotomy ‖z‖ 1 with h | h | h
    · exact ((h1.continuousAt (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h))
        ball_subset_closedBall))).continuousWithinAt
    · refine ((h1 z (mem_closedBall_zero_iff.2 h.le)).union (h2 z ⟨hz, h.ge⟩)).mono fun y hy => ?_
      rcases le_total ‖y‖ 1 with hy' | hy'
      exacts [.inl (mem_closedBall_zero_iff.2 hy'), .inr ⟨hy, hy'⟩]
    · exact (h2.continuousAt (inter_mem (hN.mem_nhds hz)
        (continuous_norm.continuousAt.eventually (eventually_ge_nhds h)))).continuousWithinAt
  have hcross : ∀ a ∈ closedBall (0 : ℂ) 1, ∀ b ∈ N, 1 < ‖b‖ → g' a ≠ g' b :=
    fun a ha b hb h e => by
    rw [hg'in a ha, hg'out b h.le] at e
    obtain ⟨c, hc, hce⟩ := hgi.mapsTo ha
    rw [e] at hce
    have := hi (hball hc) (hRN b hb) hce
    rw [mem_closedBall_zero_iff, this, hRn] at hc
    linarith
  have hg'i : InjOn g' N := fun a ha b hb hab => by
    rcases le_or_gt ‖a‖ 1 with h | h <;> rcases le_or_gt ‖b‖ 1 with h' | h'
    · have ha' := mem_closedBall_zero_iff.2 h
      have hb' := mem_closedBall_zero_iff.2 h'
      rw [hg'in a ha', hg'in b hb'] at hab
      exact hgi.injOn ha' hb' hab
    · exact absurd hab (hcross a (mem_closedBall_zero_iff.2 h) b hb h')
    · exact absurd hab.symm (hcross b (mem_closedBall_zero_iff.2 h') a ha h)
    · rw [hg'out a h.le, hg'out b h'.le] at hab
      exact R.injective (hi (hRN a ha) (hRN b hb) hab)
  have hg'im : g' '' N = g '' N := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      rcases le_or_gt ‖z‖ 1 with h | h
      · rw [hg'in z (mem_closedBall_zero_iff.2 h)]
        exact image_mono hball (hgi.mapsTo (mem_closedBall_zero_iff.2 h))
      · rw [hg'out z h.le]
        exact mem_image_of_mem g (hRN z hz)
    · rintro _ ⟨w, hw, rfl⟩
      rcases le_or_gt ‖w‖ 1 with h | h
      · obtain ⟨z, hz, hze⟩ := hgi.surjOn (mem_image_of_mem g (mem_closedBall_zero_iff.2 h))
        exact ⟨z, hball hz, (hg'in z hz).trans hze⟩
      · have hn : ‖R.symm w‖ = ‖w‖ := by rw [← hRn (R.symm w), Homeomorph.apply_symm_apply]
        refine ⟨R.symm w, ?_, by rw [hg'out _ (by linarith), Homeomorph.apply_symm_apply]⟩
        rcases le_or_gt (Real.exp δ) ‖w‖ with h' | h'
        · rwa [← hRfar w h', Homeomorph.symm_apply_apply]
        · exact hδN (mem_closedBall_zero_iff.2 (by rw [hn]; exact h'.le.trans hδB))
  refine ⟨g', closedBall 0 (Real.exp δ), O ∩ interior {z | g' z = g z} ∪ ball 0 1,
    isCompact_closedBall _ _, (closedBall_subset_closedBall hδB).trans hδN, fun z hz => ?_, hg'c,
    hg'i, hg'im, (hO.inter isOpen_interior).union isOpen_ball,
    union_subset (inter_subset_left.trans hON) (ball_subset_closedBall.trans hball),
    union_subset (fun z hz => ?_) subset_union_right, ?_⟩
  · rw [mem_closedBall_zero_iff, not_le] at hz
    rw [hg'out z ((Real.one_le_exp hδ.le).trans hz.le), hRfar z hz.le]
  · rcases lt_or_ge ‖z‖ 1 with h | h
    · exact .inr (mem_ball_zero_iff.2 h)
    refine .inl ⟨hKO hz, mem_interior_iff_mem_nhds.2 ?_⟩
    have hfix : ∀ᶠ y in 𝓝 z, R y = y := by
      rcases le_or_gt ‖z‖ (Real.exp δ) with h' | h'
      · exact (hUo.eventually_mem (hδK z hz h h')).mono hRU
      · exact (continuous_norm.continuousAt.eventually (eventually_ge_nhds h')).mono hRfar
    rcases h.eq_or_lt with h1 | h1
    · have hzP : z ∈ P := ⟨hz, mem_sphere_zero_iff_norm.2 h1.symm⟩
      filter_upwards [hfix, eventually_nhdsWithin_iff.1 (hΨk z hzP)] with y hy hyk
      show g' y = g y
      rcases le_total ‖y‖ 1 with hy1 | hy1
      · have hyc : y ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hy1
        rw [hg'in y hyc]
        show F (H (Ψ y)) = g y
        rw [hyk hyc]
        show F (H (H.symm (k₀ y))) = g y
        rw [Homeomorph.apply_symm_apply, (hk₀ y hyc).2]
      · rw [hg'out y hy1, hy]
    · filter_upwards [hfix, continuous_norm.continuousAt.eventually (eventually_ge_nhds h1)]
        with y hy hy1
      show g' y = g y
      rw [hg'out y hy1, hy]
  · rintro z (⟨hzO, hzi⟩ | hzb)
    · exact (hreg z hzO).congr_of_eventuallyEq (mem_interior_iff_mem_nhds.1 hzi)
    · have hm : H (Ψ z) ∈ ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.2 (by rw [hHn]; exact mem_ball_zero_iff.1 (hΨb hzb))
      have hreg' : IsRegularAt (H ∘ Ψ) z := IsRegularAt.comp (hHr (Ψ z)) (hΨr z hzb)
      refine (IsRegularAt.comp (g := F) (f := H ∘ Ψ) (hFr _ hm) hreg').congr_of_eventuallyEq ?_
      exact eventually_of_mem (isOpen_ball.mem_nhds hzb) fun y hy =>
        hg'in y (ball_subset_closedBall hy)

end Canon
