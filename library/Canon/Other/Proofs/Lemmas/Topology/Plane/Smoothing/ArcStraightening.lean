import Canon.Other.Proofs.Lemmas.Topology.Plane.SmoothStraightening
import Canon.Other.Proofs.Lemmas.Topology.Plane.Smoothing.ClosedStraightening
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Straightening an embedded disc that is smooth near part of its circle

An embedding of the closed disc that is regular near a compact part of the circle has the same
image as an embedding regular inside that differs from it by regular changes of variable near that
part: finitely many arcs cover the part, and radial segments give collars of their images.

## Main results

* `Canon.exists_straightening_near`: the straightened embedding.
-/

noncomputable section

open Complex Set Filter Metric Function
open scoped Topology Real ContDiff ComplexConjugate

namespace Canon

/-- An injective linear map into the plane spans a nonzero area. -/
lemma planeWedge_ne_zero_of_injective {X : Type*} [AddCommGroup X] [Module ℝ X] {L : Type*}
    [FunLike L X ℂ] [LinearMapClass L ℝ X ℂ] {A : L} (hA : Injective A) {e₁ e₂ : X}
    (h : ∀ a b : ℝ, a • e₁ + b • e₂ = 0 → a = 0 ∧ b = 0) :
    planeWedge (A e₁) (A e₂) ≠ 0 := fun h0 => by
  set v := A e₁
  set w := A e₂
  have hr : conj v * w = ((conj v * w).re : ℂ) :=
    Complex.ext (by simp) (by simpa [planeWedge] using h0)
  have hkey : A ((-(conj v * w).re) • e₁ + normSq v • e₂) = 0 := by
    rw [map_add, map_smul, map_smul]
    simp only [real_smul, ofReal_neg, ← hr, ← mul_conj]
    ring
  rw [← map_zero A] at hkey
  have hv : v ≠ 0 := fun hv => by
    have h1 := hA ((map_zero A).symm ▸ hv : A e₁ = A 0)
    exact one_ne_zero (h 1 0 (by simp [h1])).1
  exact (normSq_pos.2 hv).ne' (h _ _ (hA hkey)).2

/-- A linear map of the plane spanning a nonzero area is injective. -/
lemma injective_of_planeWedge_ne_zero {A : ℂ →L[ℝ] ℂ} (h : planeWedge (A 1) (A I) ≠ 0) :
    Injective A := by
  refine (injective_iff_map_eq_zero A).2 fun v hv => ?_
  have hv' : v = v.re • (1 : ℂ) + v.im • I := by simp [re_add_im]
  have h₁ := planeWedge_map A 1 I v.re v.im 0 1
  have h₂ := planeWedge_map A 1 I 1 0 v.re v.im
  rw [← hv', hv] at h₁ h₂
  simp only [planeWedge, map_zero, mul_zero, zero_mul, Complex.zero_im, mul_one, sub_zero,
    one_mul] at h₁ h₂
  exact Complex.ext ((mul_eq_zero.1 h₁.symm).resolve_right h)
    ((mul_eq_zero.1 h₂.symm).resolve_right h)

variable {g : ℂ → ℂ} {O : Set ℂ}

/-- An open arc of the circle in the regular part, ending outside it, carries a collar of the
image of the disc, given by the map regular along it. -/
lemma exists_boundaryCollar_arc (hg : IsDiscEmbedding g) (hO : IsOpen O)
    (hreg : ∀ z ∈ O, IsRegularAt g z) {a b : ℝ} (hab : a < b) (hlen : b - a ≤ 2 * π)
    (harc : ∀ θ ∈ Ioo a b, exp (θ * I) ∈ O) (ha : exp (a * I) ∉ O) (hb : exp (b * I) ∉ O) :
    ∃ (c : BoundaryCollar (g '' ball 0 1)) (P : ℝ × ℝ → ℂ),
      c.arc = (fun θ : ℝ => g (exp (θ * I))) '' Ioo a b ∧
      c.closedArc ⊆ (fun θ : ℝ => g (exp (θ * I))) '' Ioo a b ∪
        (fun θ : ℝ => g (exp (θ * I))) '' {a, b} ∧
      ∀ s, IsRegularAt P (s, 0) ∧ ‖P (s, 0)‖ = 1 ∧
        ∀ p ∈ halfStrip, P p ∈ closedBall (0 : ℂ) 1 ∧ g (P p) = c p := by
  set th : ℝ → ℝ := fun s => (a + b) / 2 + (b - a) / π * Real.arctan s
  have hth : ∀ s, HasDerivAt th ((b - a) / π * (1 / (1 + s ^ 2))) s := fun s =>
    ((Real.hasDerivAt_arctan s).const_mul _).const_add _
  have hths : ContDiff ℝ ∞ th := contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)
  have hthd : ∀ s, 0 < (b - a) / π * (1 / (1 + s ^ 2)) := fun s =>
    mul_pos (div_pos (sub_pos.2 hab) Real.pi_pos) (by positivity)
  have hthinj : Injective th := (strictMono_of_deriv_pos fun s => by
    rw [(hth s).deriv]; exact hthd s).injective
  have hthmem : ∀ s, th s ∈ Ioo a b := fun s => by
    have h1 := Real.neg_pi_div_two_lt_arctan s
    have h2 := Real.arctan_lt_pi_div_two s
    have hk : 0 < (b - a) / π := div_pos (sub_pos.2 hab) Real.pi_pos
    have e : (b - a) / π * (π / 2) = (b - a) / 2 := by field_simp
    constructor <;>
      simp only [th] <;> nlinarith [mul_lt_mul_of_pos_left h1 hk, mul_lt_mul_of_pos_left h2 hk]
  have hthim : range th = Ioo a b := (range_subset_iff.2 hthmem).antisymm fun θ hθ =>
    ⟨Real.tan ((θ - (a + b) / 2) * (π / (b - a))), by
      have hba := sub_pos.2 hab
      simp only [th]
      rw [Real.arctan_tan]
      · field_simp; ring
      · have h1 : (b - a) / 2 * (π / (b - a)) = π / 2 := by field_simp
        nlinarith [mul_lt_mul_of_pos_right (show -((b - a) / 2) < θ - (a + b) / 2 by
          linarith [hθ.1]) (div_pos Real.pi_pos hba)]
      · have h1 : (b - a) / 2 * (π / (b - a)) = π / 2 := by field_simp
        nlinarith [mul_lt_mul_of_pos_right (show θ - (a + b) / 2 < (b - a) / 2 by
          linarith [hθ.2]) (div_pos Real.pi_pos hba)]⟩
  obtain ⟨w, hws, hw⟩ := exists_contDiff_pos_of_local
    (P := fun s e => ∀ t ∈ Icc (0 : ℝ) e, exp (-(t : ℂ) + th s * I) ∈ O)
    (fun s e e' _ hle h t ht => h t ⟨ht.1, ht.2.trans hle⟩) fun s => by
      have hc : Continuous fun z : ℝ × ℝ => exp (-(z.2 : ℂ) + th z.1 * I) := by fun_prop
      have hev : ∀ᶠ z : ℝ × ℝ in 𝓝 (s, 0), exp (-(z.2 : ℂ) + th z.1 * I) ∈ O :=
        hc.continuousAt.eventually_mem (hO.mem_nhds (by simpa using harc _ (hthmem s)))
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
      refine ⟨r / 2, half_pos hr, ?_⟩
      filter_upwards [ball_mem_nhds s hr] with x hx t ht
      refine hball (x, t) ?_
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨hx, ?_⟩
      rw [Real.dist_0_eq_abs, abs_of_nonneg ht.1]
      linarith [ht.2]
  set Pm : ℝ × ℝ → ℂ := fun p => exp (-((p.2 * w p.1 : ℝ) : ℂ) + th p.1 * I)
  have hPmr : ∀ p, IsRegularAt Pm p := fun p => by
    set H : ℝ × ℝ → ℂ := fun p => -((p.2 * w p.1 : ℝ) : ℂ) + th p.1 * I
    have hH : IsRegularAt H p := by
      have hs : ContDiff ℝ ∞ H :=
        (ofRealCLM.contDiff.comp (contDiff_snd.mul (hws.comp contDiff_fst))).neg.add
          ((ofRealCLM.contDiff.comp (hths.comp contDiff_fst)).mul contDiff_const)
      have h1 : HasFDerivAt H
          (-(ofRealCLM.comp (p.2 • (deriv w p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) +
              w p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
            MulOpposite.op I • ofRealCLM.comp
              (((b - a) / π * (1 / (1 + p.1 ^ 2))) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
        (ofRealCLM.hasFDerivAt.comp p (hasFDerivAt_snd.mul
          ((hws.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst))).neg.add
          ((ofRealCLM.hasFDerivAt.comp p
            ((hth p.1).comp_hasFDerivAt p hasFDerivAt_fst)).mul_const' I)
      refine .of_injective (by simp [Complex.finrank_real_complex]) hs.contDiffAt
        ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
      rw [h1.fderiv] at hv
      have hk := hthd p.1
      generalize (b - a) / π * (1 / (1 + p.1 ^ 2)) = k at hv hk
      have him := congrArg im hv
      have hre := congrArg re hv
      simp at him hre
      have hv1 : v.1 = 0 := him.resolve_left hk.ne'
      exact Prod.ext hv1 (by
        simp [hv1] at hre
        exact hre.resolve_left (hw p.1).1.ne')
    exact (IsRegularAt.exp _).comp hH
  have hPmO : ∀ p ∈ halfStrip, Pm p ∈ O ∩ closedBall 0 1 ∧ (0 < p.2 → Pm p ∈ ball (0 : ℂ) 1) := by
    rintro ⟨s, t⟩ ⟨ht, ht1⟩
    have h0 : 0 ≤ t * w s := mul_nonneg ht (hw s).1.le
    refine ⟨⟨(hw s).2 _ ⟨h0, mul_le_of_le_one_left (hw s).1.le ht1.le⟩, ?_⟩, fun htp => ?_⟩
    · simp only [Pm, mem_closedBall_zero_iff, norm_exp, Real.exp_le_one_iff]
      simpa using h0
    · simp only [Pm, mem_ball_zero_iff, norm_exp, Real.exp_lt_one_iff]
      simpa using mul_pos htp (hw s).1
  have hgP : ∀ p ∈ halfStrip, IsRegularAt (g ∘ Pm) p := fun p hp =>
    (hreg _ (hPmO p hp).1.1).comp (hPmr p)
  -- the sign of the Jacobian
  set d : ℝ × ℝ → ℝ := fun p =>
    planeWedge (fderiv ℝ (g ∘ Pm) p (1, 0)) (fderiv ℝ (g ∘ Pm) p (0, 1))
  have hd0 : ∀ p ∈ openStrip, d p ≠ 0 := fun p hp =>
    planeWedge_ne_zero_of_injective (hgP p (openStrip_subset_halfStrip hp)).bijective.1
      fun x y hxy => by simpa using hxy
  have hdc : ContinuousOn d openStrip := fun p hp => by
    have h1 := ((hgP p (openStrip_subset_halfStrip hp)).contDiffAt.fderiv_right (m := 0)
      (by simp)).continuousAt
    exact (continuous_im.continuousAt.comp ((continuous_conj.continuousAt.comp
      (h1.clm_apply continuousAt_const)).mul (h1.clm_apply continuousAt_const))).continuousWithinAt
  obtain ⟨σ, hσ, hσd⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ p ∈ openStrip, 0 < σ * d p := by
    have hconv : IsPreconnected openStrip := by
      have : openStrip = univ ×ˢ Ioo (0 : ℝ) 1 := by ext; simp [openStrip]
      rw [this]
      exact isPreconnected_univ.prod isPreconnected_Ioo
    by_cases hpos : ∀ p ∈ openStrip, 0 < d p
    · exact ⟨1, .inl rfl, by simpa using hpos⟩
    · push Not at hpos
      obtain ⟨q, hq, hdq⟩ := hpos
      refine ⟨-1, .inr rfl, fun p hp => ?_⟩
      by_contra hle
      obtain ⟨x, hx, hx0⟩ := hconv.intermediate_value hq hp hdc ⟨hdq, by linarith⟩
      exact hd0 x hx hx0
  let R : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (σ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hRR : ∀ p, R (R p) = p := fun p => by simp [R, ← mul_assoc, hσ2]
  have hRb : Bijective R := ⟨LeftInverse.injective hRR, fun p => ⟨R p, hRR p⟩⟩
  have hR : ∀ p, IsRegularAt R p := fun p =>
    .of_hasFDerivAt R.contDiff.contDiffAt R.hasFDerivAt hRb
  have hRh : MapsTo R halfStrip halfStrip := fun p hp => by simpa [R, halfStrip] using hp
  have hRo : MapsTo R openStrip openStrip := fun p hp => by simpa [R, openStrip] using hp
  set P : ℝ × ℝ → ℂ := Pm ∘ R
  have hinj : InjOn Pm halfStrip := fun p hp q hq h => by
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
    have him := congrArg im hn
    have hre := congrArg re hn
    simp at him hre
    have hn0 : n = 0 := by
      have h1 : |(n : ℝ)| < 1 := by
        have e : |th p.1 - th q.1| < 2 * π := by
          rw [abs_sub_lt_iff]
          constructor <;> linarith [(hthmem p.1).1, (hthmem p.1).2, (hthmem q.1).1, (hthmem q.1).2]
        rwa [him, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos,
          mul_lt_iff_lt_one_left Real.two_pi_pos] at e
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    have hs : p.1 = q.1 := hthinj (by simpa [hn0] using him)
    rw [hs] at hre
    exact Prod.ext hs (mul_right_cancel₀ (hw q.1).1.ne' hre)
  have hbase : ∀ s, P (s, 0) = exp (th (σ * s) * I) := fun s => by simp [P, Pm, R]
  have hlim : ∀ (l : Filter ℝ) (x : ℝ), Tendsto Real.arctan l (𝓝 x) →
      Tendsto (fun s => g (exp (th s * I))) l
        (𝓝 (g (exp (((a + b) / 2 + (b - a) / π * x : ℝ) * I)))) :=
    fun l x hx => by
      have hmem : ∀ θ : ℝ, exp (θ * I) ∈ closedBall (0 : ℂ) 1 := fun θ => by simp [norm_exp]
      exact ((hg.continuousOn.comp_continuous (by fun_prop) hmem).tendsto _).comp
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hx))
  have hA : (a + b) / 2 + (b - a) / π * -(π / 2) = a := by field_simp; ring
  have hB : (a + b) / 2 + (b - a) / π * (π / 2) = b := by field_simp; ring
  have htop : Tendsto (fun s => g (exp (th s * I))) atTop (𝓝 (g (exp (b * I)))) := by
    have := hlim _ _ (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
    rwa [hB] at this
  have hbot : Tendsto (fun s => g (exp (th s * I))) atBot (𝓝 (g (exp (a * I)))) := by
    have := hlim _ _ (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds)
    rwa [hA] at this
  have hfr : ∀ θ : ℝ, g (exp (θ * I)) ∈ frontier (g '' ball 0 1) := fun θ => by
    rw [hg.frontier_image_ball]
    exact mem_image_of_mem g (by simp [norm_exp])
  have hne : ∀ (s : ℝ) (θ : ℝ), exp (θ * I) ∉ O → g (P (s, 0)) ≠ g (exp (θ * I)) :=
    fun s θ hθ h => by
    have h1 := hg.injOn (hPmO _ (hRh (mk_zero_mem_halfStrip s))).1.2
      (mem_closedBall_zero_iff.2 (by simp [norm_exp])) h
    exact hθ (h1 ▸ (hPmO _ (hRh (mk_zero_mem_halfStrip s))).1.1)
  set le : ℂ := if σ = 1 then g (exp (a * I)) else g (exp (b * I))
  set ri : ℂ := if σ = 1 then g (exp (b * I)) else g (exp (a * I))
  let c : BoundaryCollar (g '' ball 0 1) :=
    { toFun := g ∘ P
      left := le
      right := ri
      continuousOn := hg.continuousOn.comp
        (fun p _ => ((hPmr _).comp (hR p)).continuousAt.continuousWithinAt)
        fun p hp => (hPmO _ (hRh hp)).1.2
      injOn := fun p hp q hq h => LeftInverse.injective hRR (hinj (hRh hp) (hRh hq)
        (hg.injOn (hPmO _ (hRh hp)).1.2 (hPmO _ (hRh hq)).1.2 h))
      mapsTo := fun p hp => mem_image_of_mem g
        ((hPmO _ (hRh (openStrip_subset_halfStrip hp))).2 (hRo hp).1)
      base_mem_frontier := fun s => by simpa [hbase] using hfr (th (σ * s))
      contDiffOn := fun p hp => ((hgP _ (hRh (openStrip_subset_halfStrip hp))).comp
        (hR p)).contDiffAt.contDiffWithinAt
      det_pos := fun p hp => by
        have e : fderiv ℝ (g ∘ P) p = (fderiv ℝ (g ∘ Pm) (R p)).comp R := by
          rw [show g ∘ P = (g ∘ Pm) ∘ R from rfl,
            fderiv_comp p (hgP _ (hRh (openStrip_subset_halfStrip hp))).differentiableAt
              R.differentiableAt, R.fderiv]
        rw [e]
        simp only [ContinuousLinearMap.comp_apply]
        rw [show R (1, 0) = σ • ((1, 0) : ℝ × ℝ) + (0 : ℝ) • ((0, 1) : ℝ × ℝ) by simp [R],
          show R (0, 1) = (0 : ℝ) • ((1, 0) : ℝ × ℝ) + (1 : ℝ) • ((0, 1) : ℝ × ℝ) by simp [R],
          planeWedge_map]
        simpa using hσd _ (hRo hp)
      tendsto_left := by
        show Tendsto (fun s => g (P (s, 0))) atBot (𝓝 le)
        simp only [hbase]
        rcases hσ with rfl | rfl
        · simpa [le] using hbot
        · simp only [le, neg_one_mul, if_neg (show (-1 : ℝ) ≠ 1 by norm_num)]
          exact htop.comp tendsto_neg_atBot_atTop
      tendsto_right := by
        show Tendsto (fun s => g (P (s, 0))) atTop (𝓝 ri)
        simp only [hbase]
        rcases hσ with rfl | rfl
        · simpa [ri] using htop
        · simp only [ri, neg_one_mul, if_neg (show (-1 : ℝ) ≠ 1 by norm_num)]
          exact hbot.comp tendsto_neg_atTop_atBot
      left_notMem := fun s => by
        show g (P (s, 0)) ≠ le
        simp only [le]; split_ifs
        exacts [hne s a ha, hne s b hb]
      right_notMem := fun s => by
        show g (P (s, 0)) ≠ ri
        simp only [ri]; split_ifs
        exacts [hne s b hb, hne s a ha]
      left_mem_frontier := by simp only [le]; split_ifs <;> exact hfr _
      right_mem_frontier := by simp only [ri]; split_ifs <;> exact hfr _ }
  have harc' : c.arc = (fun θ : ℝ => g (exp (θ * I))) '' Ioo a b := by
    rw [← hthim]
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨_, mem_range_self (σ * s), by simp [c, hbase]⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨σ * u, by simp [c, hbase, ← mul_assoc, hσ2]⟩
  refine ⟨c, P, harc', ?_, fun s => ⟨(hPmr _).comp (hR _), by simp [hbase, norm_exp],
    fun p hp => ⟨(hPmO _ (hRh hp)).1.2, rfl⟩⟩⟩
  refine union_subset_union harc'.le ?_
  rintro y (rfl | rfl)
  · simp only [c, le]; split_ifs <;> [exact ⟨a, by simp⟩; exact ⟨b, by simp⟩]
  · simp only [c, ri]; split_ifs <;> [exact ⟨b, by simp⟩; exact ⟨a, by simp⟩]

/-- A component of an open set of the line inside a bounded interval is an interval with ends
outside the set. -/
lemma exists_Ioo_eq_connectedComponentIn {T : Set ℝ} (hT : IsOpen T) {p q : ℝ}
    (hTsub : T ⊆ Ioo p q) {x : ℝ} (hx : x ∈ T) :
    ∃ a b, a < b ∧ connectedComponentIn T x = Ioo a b ∧ a ∉ T ∧ b ∉ T ∧ p ≤ a ∧ b ≤ q := by
  set C := connectedComponentIn T x
  have hCo : IsOpen C := hT.connectedComponentIn
  have hsub : C ⊆ Ioo p q := (connectedComponentIn_subset _ _).trans hTsub
  have hne : C.Nonempty := ⟨x, mem_connectedComponentIn hx⟩
  have hb : BddBelow C := bddBelow_Ioo.mono hsub
  have ha : BddAbove C := bddAbove_Ioo.mono hsub
  have hCc : IsPreconnected C := isPreconnected_connectedComponentIn
  set a := sInf C
  set b := sSup C
  have haC : a ∉ C := fun h => by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hCo a h
    linarith [csInf_le hb (hball (show a - r / 2 ∈ Metric.ball a r by
      rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr)]
      linarith))]
  have hbC : b ∉ C := fun h => by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hCo b h
    linarith [le_csSup ha (hball (show b + r / 2 ∈ Metric.ball b r by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
      linarith))]
  have hCI : C = Ioo a b := Subset.antisymm (fun y hy =>
    ⟨(csInf_le hb hy).lt_of_ne fun e => haC (by rw [show a = y from e]; exact hy),
      (le_csSup ha hy).lt_of_ne fun e => hbC (by rw [show b = y from e.symm]; exact hy)⟩)
    (IsConnected.Ioo_csInf_csSup_subset ⟨hne, hCc⟩ hb ha)
  have hab : a < b := nonempty_Ioo.1 (hCI ▸ hne)
  refine ⟨a, b, hab, hCI, fun haT => haC ?_, fun hbT => hbC ?_, le_csInf hne fun y hy =>
    (hsub hy).1.le, csSup_le hne fun y hy => (hsub hy).2.le⟩
  · refine (hCc.union' ⟨(a + b) / 2, ?_, ?_⟩ isPreconnected_Ico).subset_connectedComponentIn
      (.inl (mem_connectedComponentIn hx)) (union_subset (connectedComponentIn_subset _ _) ?_)
      (.inr (show a ∈ Ico a b from ⟨le_rfl, hab⟩))
    · rw [hCI]; constructor <;> linarith
    · constructor <;> linarith
    · intro y hy
      rcases hy.1.eq_or_lt with rfl | h
      · exact haT
      · exact connectedComponentIn_subset _ _ (hCI.ge ⟨h, hy.2⟩)
  · refine (hCc.union' ⟨(a + b) / 2, ?_, ?_⟩ isPreconnected_Ioc).subset_connectedComponentIn
      (.inl (mem_connectedComponentIn hx)) (union_subset (connectedComponentIn_subset _ _) ?_)
      (.inr (show b ∈ Ioc a b from ⟨hab, le_rfl⟩))
    · rw [hCI]; constructor <;> linarith
    · constructor <;> linarith
    · intro y hy
      rcases hy.2.eq_or_lt with rfl | h
      · exact hbT
      · exact connectedComponentIn_subset _ _ (hCI.ge ⟨hy.1, h⟩)

/-- **Straightening.** An embedding of the closed disc regular near a compact part `P` of the
circle has the image of an embedding regular inside, differing from it by regular changes of
variable over an open set around `P`. -/
theorem exists_straightening_near (hg : IsDiscEmbedding g) (hO : IsOpen O)
    (hreg : ∀ z ∈ O, IsRegularAt g z) {P : Set ℂ} (hP : IsCompact P) (hPO : P ⊆ O) :
    ∃ (F : ℂ → ℂ) (A : Set ℂ), IsOpen A ∧ P ⊆ A ∧ A ⊆ O ∧ IsDiscEmbedding F ∧
      F '' ball 0 1 = g '' ball 0 1 ∧ F '' closedBall 0 1 = g '' closedBall 0 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, IsRegularAt F z) ∧
      ∀ ζ, ‖ζ‖ = 1 → ∀ p ∈ A, ‖p‖ = 1 → F ζ = g p →
        ∃ Q, IsRegularAt Q ζ ∧ Q ζ = p ∧ ∀ᶠ y in 𝓝[closedBall 0 1] ζ, g (Q y) = F y := by
  by_cases hS : sphere (0 : ℂ) 1 ⊆ O
  · obtain ⟨F, hF, hFb, hFc, hFr, hQ⟩ := exists_straightening_of_sphere_subset hg hO hreg hS
    exact ⟨F, O, hO, hPO, Subset.rfl, hF, hFb, hFc, hFr, fun ζ hζ p _ hp => hQ ζ hζ p hp⟩
  obtain ⟨q, hq, hqO⟩ := not_subset.1 hS
  set θq := arg q
  have hqe : exp (θq * I) = q := by
    have := norm_mul_exp_arg_mul_I q
    rwa [mem_sphere_zero_iff_norm.1 hq, ofReal_one, one_mul] at this
  set e : ℝ → ℂ := fun θ => exp (θ * I)
  have hec : Continuous e := by fun_prop
  have hlast : e (θq + 2 * π) = q := by
    simp only [e]
    push_cast
    rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one, hqe]
  set T := Ioo θq (θq + 2 * π) ∩ e ⁻¹' O
  have hTo : IsOpen T := isOpen_Ioo.inter (hO.preimage hec)
  set K := Icc θq (θq + 2 * π) ∩ e ⁻¹' P
  have hK : IsCompact K := isCompact_Icc.inter_right (hP.isClosed.preimage hec)
  have hKT : K ⊆ T := fun θ hθ => by
    refine ⟨⟨hθ.1.1.lt_of_ne fun h => hqO ?_, hθ.1.2.lt_of_ne fun h => hqO ?_⟩, hPO hθ.2⟩
    · rw [← hqe]; exact h ▸ hPO hθ.2
    · rw [← hlast]; exact h ▸ hPO hθ.2
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : T => connectedComponentIn T x)
    (fun x => hTo.connectedComponentIn) fun θ hθ =>
      mem_iUnion.2 ⟨⟨θ, hKT hθ⟩, mem_connectedComponentIn (hKT hθ)⟩
  classical
  let cs : Finset (Set ℝ) := s.image fun x : T => connectedComponentIn T x
  have hmem : ∀ C : cs, ∃ x ∈ T, connectedComponentIn T x = (C : Set ℝ) := fun C => by
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 C.2
    exact ⟨x, x.2, hx⟩
  choose x hxT hxC using hmem
  choose a b hab hIoo haT hbT hpa hbq using fun C : cs =>
    exists_Ioo_eq_connectedComponentIn hTo inter_subset_left (hxT C)
  have hend : ∀ θ, θ ∈ Icc θq (θq + 2 * π) → θ ∉ T → e θ ∉ O := fun θ hθ hθT hθO => by
    rcases hθ.1.eq_or_lt with rfl | h₁
    · exact hqO (hqe ▸ hθO)
    rcases hθ.2.eq_or_lt with rfl | h₂
    · exact hqO (hlast ▸ hθO)
    exact hθT ⟨⟨h₁, h₂⟩, hθO⟩
  have hCT : ∀ C : cs, Ioo (a C) (b C) ⊆ T := fun C => hIoo C ▸ connectedComponentIn_subset _ _
  choose c Pc harc hclosed hPc using fun C : cs => exists_boundaryCollar_arc hg hO hreg (hab C)
    (by linarith [hpa C, hbq C]) (fun θ hθ => (hCT C hθ).2)
    (hend _ ⟨hpa C, by linarith [hab C, hbq C]⟩ (haT C))
    (hend _ ⟨by linarith [hab C, hpa C], hbq C⟩ (hbT C))
  have hinjT : InjOn (fun θ : ℝ => g (e θ)) T := fun θ hθ θ' hθ' h => by
    have h1 := hg.injOn (mem_closedBall_zero_iff.2 (by simp [e, norm_exp]))
      (mem_closedBall_zero_iff.2 (by simp [e, norm_exp])) h
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h1
    have him : θ = θ' + n * (2 * π) := by simpa using congrArg im hn
    have hn0 : n = 0 := by
      have e1 : |θ - θ'| < 2 * π := by
        rw [abs_sub_lt_iff]
        constructor <;> linarith [hθ.1.1, hθ.1.2, hθ'.1.1, hθ'.1.2]
      rw [him, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos,
        mul_lt_iff_lt_one_left Real.two_pi_pos] at e1
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast e1)
    simpa [hn0] using him
  have hdisj : Pairwise fun C D : cs => Disjoint (c C).arc (c D).closedArc := fun C D hne => by
    refine disjoint_left.2 fun y hy hy' => ?_
    rw [harc C] at hy
    obtain ⟨θ, hθ, rfl⟩ := hy
    rcases hclosed D hy' with ⟨θ', hθ', he⟩ | ⟨θ', hθ', he⟩
    · have := hinjT (hCT D hθ') (hCT C hθ) he
      subst this
      refine hne (Subtype.ext ?_)
      rw [← hIoo] at hθ hθ'
      rw [← hxC C, ← hxC D, connectedComponentIn_eq hθ, connectedComponentIn_eq hθ']
    · have h1 : e θ' ∉ O := by
        rcases hθ' with rfl | rfl
        exacts [hend _ ⟨hpa D, by linarith [hab D, hbq D]⟩ (haT D),
          hend _ ⟨by linarith [hab D, hpa D], hbq D⟩ (hbT D)]
      have h2 := hg.injOn (mem_closedBall_zero_iff.2 (by simp [norm_exp]))
        (mem_closedBall_zero_iff.2 (by simp [norm_exp])) he
      exact h1 (show exp (θ' * I) ∈ O from h2.symm ▸ (hCT C hθ).2)
  obtain ⟨F, hFc, hFi, hFb, -, hFcl, hFs, hFdet, hFG⟩ :=
    BoundaryCollar.exists_straightening c hg.isJordanDomain hdisj
  set bad := e '' (Icc θq (θq + 2 * π) \ ⋃ C : cs, Ioo (a C) (b C))
  have hbadc : IsCompact bad :=
    ((isCompact_Icc).diff (isOpen_iUnion fun C => isOpen_Ioo)).image hec
  have hcover : ∀ θ ∈ K, θ ∈ ⋃ C : cs, Ioo (a C) (b C) := fun θ hθ => by
    obtain ⟨y, hy, hθy⟩ := mem_iUnion₂.1 (hs hθ)
    refine mem_iUnion.2 ⟨⟨_, Finset.mem_image_of_mem _ hy⟩, ?_⟩
    rw [← hIoo, hxC]
    exact hθy
  rw [hg.closure_image_ball] at hFcl
  refine ⟨F, O \ bad, hO.sdiff hbadc.isClosed, fun p hp => ⟨hPO hp, ?_⟩, sdiff_subset, ⟨hFc, hFi⟩,
    hFb, hFcl, fun z hz => ?_, fun ζ hζ p hp hp1 hFp => ?_⟩
  · rintro ⟨θ, ⟨hθ, hθn⟩, rfl⟩
    exact hθn (hcover θ ⟨hθ, hp⟩)
  · exact .of_injective rfl (hFs.contDiffAt (isOpen_ball.mem_nhds hz))
      (injective_of_planeWedge_ne_zero (hFdet z hz).ne')
  · obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Icc θq (θq + 2 * π), e θ = p := by
      have hp' : e (arg p) = p := by
        have := norm_mul_exp_arg_mul_I p
        rwa [hp1, ofReal_one, one_mul] at this
      have hper : Periodic e (2 * π) := fun θ => by
        simp only [e]
        push_cast
        rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]
      obtain ⟨θ, hθ, hθe⟩ := hper.exists_mem_Ico Real.two_pi_pos (arg p) θq
      exact ⟨θ, Ico_subset_Icc_self hθ, by rw [← hθe, hp']⟩
    obtain ⟨C, hC⟩ : ∃ C : cs, θ ∈ Ioo (a C) (b C) :=
      mem_iUnion.1 (by_contra fun h => hp.2 ⟨θ, ⟨hθ, h⟩, rfl⟩)
    obtain ⟨s, hs'⟩ : g (e θ) ∈ (c C).arc := (harc C).ge ⟨θ, hC, rfl⟩
    obtain ⟨G, hG, hGζ, hGb, hGe⟩ := hFG C ζ s hζ (hFp.trans hs'.symm)
    obtain ⟨hPr, hPn, hPp⟩ := hPc C s
    refine ⟨Pc C ∘ G, (hGζ.symm ▸ hPr).comp ⟨hG.self_of_nhds, hGb⟩, ?_, ?_⟩
    · show Pc C (G ζ) = e θ
      rw [hGζ]
      refine hg.injOn (mem_closedBall_zero_iff.2 hPn.le)
        (mem_closedBall_zero_iff.2 (by simp [e, norm_exp])) ?_
      rw [(hPp _ (mk_zero_mem_halfStrip s)).2]
      exact hs'
    · filter_upwards [hGe] with y hy
      show g (Pc C (G y)) = F y
      rw [(hPp _ hy.1).2, hy.2]

end Canon
