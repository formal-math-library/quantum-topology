import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Skein.BandModel.Realisation
import Canon.Other.Proofs.Lemmas.Skein.Layers.BesideChart
import Canon.Other.Proofs.Lemmas.Skein.Layers.DropCurve
import Canon.Other.Proofs.Lemmas.Skein.Layers.WalkLoop

/-!
# The knot with one drop of a closed walk

The projection of the knot of a closed walk, reparametrised, runs along the axis of a chart beside
the middle line of the first band, and is a drop path there. The drop knot over it has, up to
framing, the skein of the chord diagram of the walk.
-/

noncomputable section

open Set Filter Function Module Metric Canon.ChordCalculus
open scoped Manifold ContDiff Topology

namespace Canon.Skein.BandModel.ClosedWalk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {G : BandData F} (w : ClosedWalk G) (above : Bool)

/-- The time along the first strand of a walk. -/
def firstTime (τ : ℝ) : ℝ := G.strandCurve (w.layout above) (w.state above) (w.exitPort above 0).1 τ
    0

variable (I) in
/-- The projection of the knot of a walk, started at the parameter `x` and reparametrised. -/
def walkPath (x : ℝ) (u : ℝ → ℝ) (t : ℝ) : F := (w.walkLoop I above (x + u t)).proj.1

omit [TopologicalSpace F] in
/-- The first strand at a time. -/
lemma strandCurve_first (τ : ℝ) :
    G.strandCurve (w.layout above) (w.state above) (w.exitPort above 0).1 τ =
      !₂[w.firstTime above τ, sideHeight above] := by
  ext i
  fin_cases i
  · rfl
  · simp [BandData.strandCurve, layout, exitPort, place_label_zero, sideHeight]

omit [TopologicalSpace F] in
/-- The time along the first strand is smooth. -/
lemma contDiff_firstTime : ContDiff ℝ ∞ (w.firstTime above) := by
  have h : ∀ a b c d : ℝ, ContDiff ℝ ∞ fun τ => pieceTime a b c d τ := fun a b c d =>
    contDiff_pieceTime.comp (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
      (contDiff_const.prodMk contDiff_id))))
  have e : w.firstTime above = fun τ => pieceTime _ _ _ _ τ := funext fun τ => by
    simp only [firstTime, BandData.strandCurve]
    rfl
  rw [e]
  exact h _ _ _ _

variable (hG : IsBandGraph o G)
include hG

/-- The time along the first strand rises from before `1 / 8` to after `l - 1 / 8`. -/
lemma firstTime_spec :
    (∀ τ ∈ Icc (0 : ℝ) 1, 0 < deriv (w.firstTime above) τ) ∧
      w.firstTime above 0 < 1 / 8 ∧ G.length (w.step 0).1 - 1 / 8 < w.firstTime above 1 := by
  have hΛ := w.isAdmissible above hG.width_pos
  have hl : IsState (fun s => (G.sideSquare s : ℕ)) (w.state above) := w.isState above
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, c₁, c₂⟩ := hΛ.strand_bounds hl hG (w.exitPort_mem above 0)
  have hlen := hG.one_le_length (w.step 0).1
  set r := (w.exitPort above 0).1
  set Λ := w.layout above
  set l := w.state above
  have hr : G.length r.1 = G.length (w.step 0).1 := rfl
  obtain ⟨hd, -, -⟩ := pieceTime_spec
      (A := circleWidth (G.width * Λ.pos r) - 1 + G.speed Λ l (r, false))
    (B := G.length r.1 + 1 - circleWidth (G.width * Λ.pos r) - G.speed Λ l (r, true)) a₁ b₁
    (by rw [hr]; linarith)
  have e : w.firstTime above = pieceTime
      (circleWidth (G.width * Λ.pos r) - 1 + G.speed Λ l (r, false))
      (G.length r.1 + 1 - circleWidth (G.width * Λ.pos r) - G.speed Λ l (r, true))
      (G.speed Λ l (r, false)) (G.speed Λ l (r, true)) := funext fun τ => by
    simp [firstTime, BandData.strandCurve, r, Λ, l]
  rw [e]
  refine ⟨hd, ?_, ?_⟩
  · rw [pieceTime_start _ _ _ _ (by norm_num), mul_zero, add_zero]
    linarith
  · rw [pieceTime_end _ _ _ _ (τ := 1) (by norm_num), sub_self, mul_zero, sub_zero, hr]
    linarith

/-- The parameters at which the first strand passes the place `q`, and a change of parameter after
which it passes it along the axis of the chart beside it. -/
lemma exists_dropParameter {q : ℝ} (hq : q ∈ Icc (1 / 8) (G.length (w.step 0).1 - 1 / 8)) :
    ∃ (x : ℝ) (u : ℝ → ℝ), 0 < x ∧ x * (2 * (w.size + 1) : ℕ) < 1 ∧
      SimpleClosedCurve.IsParameterChange u ∧ (∀ t, u (t + 1) = u t + 1) ∧ StrictMono u ∧
      u 0 = 0 ∧ ∀ᶠ t in 𝓝 0, 0 < (x + u t) * (2 * (w.size + 1) : ℕ) ∧
        (x + u t) * (2 * (w.size + 1) : ℕ) < 1 ∧
        w.firstTime above ((x + u t) * (2 * (w.size + 1) : ℕ)) =
          q + 1 / 8 * (√(1 + t ^ 2))⁻¹ * t := by
  obtain ⟨hd, h0, h1⟩ := w.firstTime_spec above hG
  set K : ℝ := ((2 * (w.size + 1) : ℕ) : ℝ) with hK
  have hK0 : 0 < K := by positivity
  set T := w.firstTime above
  have hT : ContDiff ℝ ∞ T := w.contDiff_firstTime above
  obtain ⟨τ, hτ, hTτ⟩ := intermediate_value_Ioo zero_le_one hT.continuous.continuousOn
    (show q ∈ Ioo (T 0) (T 1) from ⟨h0.trans_le hq.1, hq.2.trans_lt h1⟩)
  have hmono : StrictMonoOn T (Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hT.continuous.continuousOn fun t ht => hd t (interior_subset ht)
  -- the inverse of the time
  set U : Set ℝ := Ioo 0 1
  have hinj : InjOn T U := hmono.injOn.mono Ioo_subset_Icc_self
  have hloc : ∀ t ∈ U, map T (𝓝 t) = 𝓝 (T t) ∧
      ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (invFunOn T U) (T t) := fun t ht => by
    refine map_nhds_and_contMDiffAt_invFunOn isOpen_Ioo hT.contMDiff.contMDiffOn hinj ht ?_
    have hne : deriv T t ≠ 0 := (hd t (Ioo_subset_Icc_self ht)).ne'
    have e : ∀ v : ℝ, mfderiv 𝓘(ℝ) 𝓘(ℝ) T t v = deriv T t * v := fun v => by
      rw [mfderiv_eq_fderiv]
      show fderiv ℝ T t v = _
      rw [show v = v • (1 : ℝ) by simp, map_smul, fderiv_apply_one_eq_deriv]
      simp [mul_comm]
    refine ⟨fun a b hab => ?_, fun y =>
        ⟨(show ℝ from y) / deriv T t, (e _).trans (mul_div_cancel₀ _ hne)⟩⟩
    have := (e a).symm.trans (hab.trans (e b))
    exact @mul_left_cancel₀ ℝ _ _ _ _ a b hne this
  set inv := invFunOn T U
  have hJ : T '' U ∈ 𝓝 q := hTτ ▸ (hloc τ hτ).1 ▸ image_mem_map (isOpen_Ioo.mem_nhds hτ)
  let g : ℝ → ℝ := fun t => q + 1 / 8 * (√(1 + t ^ 2))⁻¹ * t
  have hg : ContDiff ℝ ∞ g := contDiff_const.add ((contDiff_const.mul
    (((contDiff_const.add (contDiff_id.pow 2)).sqrt fun t =>
        (by positivity : (1 + id t ^ 2) ≠ 0)).inv
      fun t => (Real.sqrt_pos.2 (by positivity)).ne')).mul contDiff_id)
  obtain ⟨δ, hδ, hδJ⟩ := Metric.nhds_basis_ball.mem_iff.1
    (hg.continuous.continuousAt.preimage_mem_nhds (show T '' U ∈ 𝓝 (g 0) by simpa [g] using hJ))
  let B : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by linarith, by linarith⟩
  let f : ℝ → ℝ := fun t => B t * ((inv (g t) - τ) / K)
  have hf : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun t => by
    by_cases ht : t ∈ ball (0 : ℝ) δ
    · obtain ⟨v, hv, hv'⟩ := hδJ ht
      have hi : ContDiffAt ℝ ∞ inv (g t) :=
        contMDiffAt_iff_contDiffAt.1 (hv' ▸ (hloc v hv).2)
      exact B.contDiffAt.mul (((hi.comp t hg.contDiffAt).sub contDiffAt_const).div_const K)
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      have hlt : δ / 2 < |t| := by
        rw [mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt] at ht
        linarith
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hlt)] with s hs
      simp only [f, B.zero_of_le_dist (x := s) (by simpa using hs.le), zero_mul]
  have hnear : ∀ t, |t| < δ / 4 → (τ + K * f t) ∈ U ∧ T (τ + K * f t) = g t := by
    intro t ht
    have hB : B t = 1 := B.one_of_mem_closedBall (by simpa using ht.le)
    obtain ⟨v, hv, hv'⟩ := hδJ (show t ∈ ball (0 : ℝ) δ by simpa using ht.trans (by linarith))
    have hinv : inv (g t) = v := by rw [← hv']; exact hinj.leftInvOn_invFunOn hv
    simp only [f, hB, one_mul, hinv, mul_div_cancel₀ _ hK0.ne', add_sub_cancel]
    exact ⟨hv, hv'⟩
  have hf0 : f 0 = 0 := by
    obtain ⟨hm, he⟩ := hnear 0 (by simpa using by linarith)
    have : τ + K * f 0 = τ := hinj hm hτ (he.trans (by simp [g, hTτ]))
    simpa [hK0.ne'] using this
  have hf1 : 0 < deriv f 0 := by
    have hc : HasDerivAt (fun t => T (τ + K * f t)) (deriv T τ * (K * deriv f 0)) 0 := by
      have h2 : HasDerivAt (fun t => τ + K * f t) (K * deriv f 0) 0 :=
        ((hf.differentiable (by simp) 0).hasDerivAt.const_mul K).const_add τ
      have h3 : HasDerivAt T (deriv T τ) (τ + K * f 0) := by
        rw [hf0, mul_zero, add_zero]; exact (hT.differentiable (by simp) τ).hasDerivAt
      exact h3.comp 0 h2
    have hgd : HasDerivAt g (1 / 8) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (√(1 + t ^ 2))⁻¹) 0 0 := by
        simpa using ((((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_add 1).sqrt (by simp)).fun_inv
          (by simp)
      simpa [g] using ((h1.const_mul (1 / 8 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))).const_add q
    have hev : (fun t => T (τ + K * f t)) =ᶠ[𝓝 0] g :=
      mem_of_superset (ball_mem_nhds 0 (by linarith : 0 < δ / 4)) fun t ht =>
        (hnear t (by simpa using ht)).2
    have := (hc.congr_of_eventuallyEq hev.symm).unique hgd
    have hTd := hd τ (Ioo_subset_Icc_self hτ)
    by_contra hle
    push Not at hle
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hTd.le (mul_nonpos_of_nonneg_of_nonpos hK0.le hle)]
  obtain ⟨u, hu, hshift, hpos, hgerm⟩ := exists_isParameterChange_eventuallyEq hf hf0 hf1
  refine ⟨τ / K, u, div_pos hτ.1 hK0, by rw [div_mul_cancel₀ _ hK0.ne']; exact hτ.2, hu, hshift,
    strictMono_of_deriv_pos hpos, hgerm.eq_of_nhds.trans hf0, ?_⟩
  filter_upwards [hgerm, ball_mem_nhds (0 : ℝ) (by linarith : 0 < δ / 4)] with t ht ht'
  obtain ⟨hm, he⟩ := hnear t (by simpa using ht')
  have e : (τ / K + u t) * K = τ + K * f t := by rw [ht]; field_simp
  rw [e]
  exact ⟨hm.1, hm.2, he⟩

variable [T2Space F] {φ : OpenPartialHomeomorph Plane F}

/-- The knot of a walk is a drop knot beside the middle line of its first band, and the skein of
its diagram is that of the drop knot up to framing. -/
theorem exists_walkKnot (hE : finrank ℝ E = 2) (hsrc : φ.source = univ) {q : ℝ}
    (hq : q ∈ Icc (1 / 8) (G.length (w.step 0).1 - 1 / 8))
    (hφ : ∀ t : ℝ, φ (t • axisVec) =
      G.band (w.step 0).1 !₂[q + 1 / 8 * (√(1 + t ^ 2))⁻¹ * t, sideHeight above])
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ (x : ℝ) (u : ℝ → ℝ) (s₀ : ℝ), 0 < x ∧ x * (2 * (w.size + 1) : ℕ) < 1 ∧ Continuous u ∧
      StrictMono u ∧ u 0 = 0 ∧ u 1 = 1 ∧ 0 < s₀ ∧
      (∀ s, 0 < s → s ≤ s₀ → IsDropPath I φ axisVec s (w.walkPath I above x u)) ∧
      ∀ s, IsDropPath I φ axisVec s (w.walkPath I above x u) →
        ∀ K, IsDropKnot (I := I) s (w.walkPath I above x u) K →
          IsFramingMultiple (thickeningOrientation o) R A
            (diagramSkein o R A G (w.state above)) (SkeinAlgebra.mk o R A K) := by
  obtain ⟨x, u, hx, hxK, hu, hshift, hmono, hu0, hev⟩ := w.exists_dropParameter above hG hq
  set K : ℝ := ((2 * (w.size + 1) : ℕ) : ℝ) with hK
  have hK1 : 1 ≤ K := by rw [hK]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (by omega)
  have hu1 : u 1 = 1 := by simpa [hu0] using hshift 0
  have hx1 : x < 1 := by nlinarith
  set P := w.walkPath I above x u with hP
  have hloop : ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ)) ∞ fun a => (w.walkLoop I above a).proj :=
    (Bundle.contMDiff_proj (TangentSpace (I.prod 𝓘(ℝ)))).comp (w.contMDiff_walkLoop above hG)
  have hPsm : ContMDiff 𝓘(ℝ) I ∞ P :=
    (contMDiff_fst.comp hloop).comp (contDiff_const.add hu.contDiff).contMDiff
  have hper := w.periodic_walkLoop I above
  have hPper : Periodic P 1 := fun t => by
    simp only [hP, walkPath, hshift, ← add_assoc, hper (x + u t)]
  have hvel : ∀ t, curveVelocity I P t ≠ 0 := fun t => by
    have h := curveVelocity_comp (I := I) (γ := fun a => (w.walkLoop I above a).proj.1)
      (h := fun s => x + u s) (t := t)
      ((contMDiff_fst.comp hloop).mdifferentiableAt (by simp))
      ((contDiff_const.add hu.contDiff).differentiable (by simp) t)
    intro h0
    refine w.curveVelocity_walkLoop_ne_zero (I := I) above hG (x + u t) ?_
    have h0' : curveVelocity I ((fun a => (w.walkLoop I above a).proj.1) ∘ fun s => x + u s) t = 0
        :=
      h0
    rw [h0'] at h
    refine (smul_eq_zero.1 h.symm).resolve_left ?_
    rw [deriv_const_add]
    exact hu.deriv_ne_zero t
  -- two parameters of one period over one point are at chords, the later higher
  have hlt : ∀ {a b : ℝ}, a ∈ Ico 0 1 → b ∈ Ico 0 1 → a < b → P a = P b →
      0 < a ∧ (w.walkLoop I above (x + u a)).proj.2 < (w.walkLoop I above (x + u b)).proj.2 := by
    intro a b ha hb hab he
    have hua : u a ∈ Ico 0 1 := ⟨hu0 ▸ hmono.monotone ha.1, hu1 ▸ hmono ha.2⟩
    have hlt' : u a < u b := hmono hab
    have hub1 : u b < 1 := hu1 ▸ hmono hb.2
    simp only [hP, walkPath] at he
    have key : ∀ {c d : ℝ}, c ∈ Ico (0 : ℝ) 1 → d ∈ Ico (0 : ℝ) 1 → c < d →
        (w.walkLoop I above c).proj.1 = (w.walkLoop I above d).proj.1 →
        1 ≤ c * K ∧ (w.walkLoop I above c).proj.2 < (w.walkLoop I above d).proj.2 :=
      fun hc hd => w.walkLoop_order above hG hc hd
    have ha0 : 0 < a ∨ a = 0 := ha.1.lt_or_eq.imp id Eq.symm
    rcases lt_or_ge (x + u a) 1 with h1 | h1
    · rcases lt_or_ge (x + u b) 1 with h2 | h2
      · obtain ⟨hk, hz⟩ := key ⟨by linarith [hua.1], h1⟩ ⟨by linarith [hua.1], h2⟩ (by linarith) he
        refine ⟨ha0.resolve_right ?_, hz⟩
        rintro rfl
        rw [hu0, add_zero] at hk
        linarith
      · exfalso
        rw [← hper.sub_eq (x + u b)] at he
        obtain ⟨hk, -⟩ := key (c := x + u b - 1) ⟨by linarith, by linarith⟩
          ⟨by linarith [hua.1], h1⟩ (by linarith [hua.1]) he.symm
        nlinarith
    · exfalso
      rw [← hper.sub_eq (x + u a), ← hper.sub_eq (x + u b)] at he
      obtain ⟨hk, -⟩ := key (c := x + u a - 1) ⟨by linarith, by linarith [hua.2]⟩
        ⟨by linarith, by linarith⟩ (by linarith) he
      nlinarith [hua.2]
  obtain ⟨δ, hδ, hδ'⟩ := Metric.nhds_basis_ball.mem_iff.1 hev
  have hdrop : ∀ t, |t| < δ → P t = φ (t • axisVec) := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := hδ' (show t ∈ ball (0 : ℝ) δ by simpa using ht)
    have hp := w.walkLoop_eq (I := I) above hG 0 (τ := (x + u t) * K) ⟨h1.le, h2.le⟩
    rw [Nat.cast_zero, zero_add, mul_div_cancel_right₀ _ (by positivity : K ≠ 0)] at hp
    simp only [hP, walkPath, hp, iterate_zero, id_eq]
    rw [hφ, ← h3]
    show G.band _ (G.strandCurve _ _ (w.exitPort above 0).1 _) = _
    rw [w.forward, if_pos rfl, w.strandCurve_first]
    rfl
  set η := min (δ / 2) (1 / 4)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  have hηd : ∀ t, |t| ≤ η → P t = φ (t • axisVec) := fun t ht =>
    hdrop t (by linarith [ht.trans (min_le_left _ _)])
  have hnorm : ‖(axisVec : Plane)‖ = 1 := by simp [axisVec]
  have hφinj : Injective φ := fun a b h => φ.injOn (hsrc ▸ mem_univ a) (hsrc ▸ mem_univ b) h
  obtain ⟨ρ, hρ, hρK⟩ := exists_closedBall_notMem hsrc
    ((isCompact_Icc.image hPsm.continuous).isClosed : IsClosed (P '' Icc η (1 - η)))
    (by rintro ⟨t, ht, he⟩
        have h0 : P 0 = φ 0 := by simpa using hηd 0 (by simp [hη.le])
        exact lt_irrefl (0 : ℝ) (hlt (a := 0) ⟨le_rfl, one_pos⟩
          ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith [ht.1])
          (h0.trans he.symm)).1)
  have hs₀ : 0 < min η ρ := lt_min hη hρ
  refine ⟨x, u, min η ρ, hx, hxK, hu.contDiff.continuous, hmono, hu0, hu1, hs₀,
    fun s hs hle => ?_, fun s hdp M hM => ?_⟩
  · refine ⟨hPsm, hPper, hs, by linarith [hle.trans (min_le_left _ _)], hnorm,
      fun t ht => hηd t (ht.trans (hle.trans (min_le_left _ _))), fun t ht => ?_,
      fun t _ => hvel t⟩
    have hsη : s ≤ η := hle.trans (min_le_left _ _)
    have hout : ∀ z, |z| ≤ η → s ≤ |z| → φ (z • axisVec) ∉ φ '' ball 0 s := fun z _ hz => by
      rw [hφinj.mem_set_image, mem_ball, dist_zero_right, norm_smul, hnorm, mul_one,
        Real.norm_eq_abs, not_lt]
      exact hz
    show P t ∉ _
    rcases le_or_gt t η with htl | htl
    · rw [hηd t (abs_le.2 ⟨by linarith [ht.1], htl⟩)]
      exact hout t (abs_le.2 ⟨by linarith [ht.1], htl⟩) (ht.1.trans (le_abs_self t))
    rcases le_or_gt t (1 - η) with htr | htr
    · rintro ⟨p, hp, hp'⟩
      exact hρK p ((ball_subset_closedBall.trans (closedBall_subset_closedBall
        (hle.trans (min_le_right _ _)))) hp) ⟨t, ⟨htl.le, htr⟩, hp'.symm⟩
    · have hab : |t - 1| ≤ η := abs_le.2 ⟨by linarith, by linarith [ht.2]⟩
      rw [← hPper.sub_eq t, hηd _ hab]
      exact hout _ hab (le_trans (by linarith [ht.2]) (neg_le_abs _))
  · obtain ⟨L, hn, hband, hsupp⟩ := w.exists_walkLink (I := I) above hG
    let i₀ : Fin L.numComponents := ⟨0, by omega⟩
    let L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
      ⟨L.numComponents, fun i t => L.band i (x + u t),
        L.isFramedLinkBand.reparam (σ := id) (u := fun _ t => x + u t) (d := fun _ => 1)
          injective_id (fun _ => contDiff_const.add hu.contDiff)
          (fun _ t => by rw [deriv_const_add]; exact hu.deriv_ne_zero t)
          (fun _ => .inl rfl) fun _ t => by rw [hshift]; ring⟩
    have hsurj : Surjective fun t => x + u t := fun y => by
      obtain ⟨t, n, hn⟩ := hu.exists_eq_add_int (y - x)
      refine ⟨t + n, ?_⟩
      have hk : ∀ (k : ℤ) t, u (t + k) = u t + k := fun k t => by
        induction k using Int.induction_on with
        | zero => simp
        | succ m ih => push_cast at ih ⊢; rw [← add_assoc, hshift, ih]; ring
        | pred m ih =>
          push_cast at ih ⊢
          have := hshift (t + (-(m : ℝ) - 1))
          rw [show t + (-(m : ℝ) - 1) + 1 = t + -(m : ℝ) by ring, ih] at this
          linarith
      simp only [hk]
      linarith
    have hiso : L.IsIsotopic L' := FramedLink.isIsotopic_of_support_eq (by
      show (⋃ i, range (L.band i)) = ⋃ i, range fun t => L.band i (x + u t)
      exact iUnion_congr fun i => (hsurj.range_comp (L.band i)).symm)
    rw [diagramSkein_eq o R A hG (w.isState above) (w.isAdmissible above hG.width_pos) hsupp,
      SkeinAlgebra.mk_eq_of_isIsotopic o R A hiso]
    have hcurve : ∀ i t, L'.curve i t = (w.walkLoop I above (x + u t)).proj := fun i t => by
      show (L.band i (x + u t)).proj = _
      rw [hband]
    obtain ⟨M', hM', hfm⟩ := hdp.exists_isDropKnot_isFramingMultiple (o := o) (R := R) (A := A)
      (L := L') hE hφinj hn (fun i t => by rw [hcurve]; rfl) hvel fun i t ht v hv he hlt' => by
        simp only [hcurve]
        have := hdp.pos
        exact (hlt ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith [hv.1],
          by linarith [hv.2]⟩ hlt' he).2
    exact hfm.trans (mk_isFramingMultiple_of_curve_eq (thickeningOrientation o) R
      (by rw [finrank_prod, hE, finrank_self]) M' M (finCongr (hM'.1.trans hM.1.symm))
      fun i t => by rw [hM.2, hM'.2])

end Canon.Skein.BandModel.ClosedWalk
