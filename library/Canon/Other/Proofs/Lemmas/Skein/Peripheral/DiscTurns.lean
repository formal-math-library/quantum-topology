import Canon.Other.Proofs.Lemmas.Skein.Peripheral.RadialLoop
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.TangentDisc
import Canon.Other.Proofs.Lemmas.Topology.ContinuousLog
import Canon.Other.Proofs.Lemmas.Topology.Plane.LogBranch

/-!
# Turns of loops in a punctured disc

Seen in the coordinate of the disc, a logarithm along the bounding loop changes by `± 2π i` in a
period, and no radial graph over the circle around the centre of a puncture chart has a periodic
logarithm.
-/

noncomputable section

open Set Function Filter Topology Metric Complex
open scoped Manifold ContDiff

namespace Canon.Skein

open SimpleClosedCurve (unitCircle)

/-- A lift to the line of a circle map which is injective up to the period grows by `±2π` in a
period, and by less over a part of a period. -/
lemma exists_sign_of_injective_mod {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hinj : ∀ s t, (∃ k : ℤ, θ t = θ s + k * (2 * Real.pi)) → ∃ n : ℤ, t = s + n) {d : ℤ}
    (hd : ∀ t, θ (t + 1) = θ t + d * (2 * Real.pi)) :
    (d = 1 ∨ d = -1) ∧ ∀ a b, a < b → b < a + 1 →
      0 < d * (θ b - θ a) ∧ d * (θ b - θ a) < 2 * Real.pi := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hne : ∀ s t, s < t → t < s + 1 → ∀ k : ℤ, θ t ≠ θ s + k * (2 * Real.pi) := by
    intro s t hst hts k hk
    obtain ⟨n, rfl⟩ := hinj s t ⟨k, hk⟩
    have h1 : (0 : ℝ) < n := by linarith
    have h2 : (n : ℝ) < 1 := by linarith
    norm_cast at h1 h2
    omega
  have h1 : θ 1 = θ 0 + d * (2 * Real.pi) := by simpa using hd 0
  have hd0 : d ≠ 0 := by
    intro h0
    -- a periodic function takes the middle of two values twice in a period
    have hper : θ 1 = θ 0 := by simp [h1, h0]
    have hhalf := hne 0 (1 / 2) (by norm_num) (by norm_num) 0
    set m := (θ 0 + θ (1 / 2)) / 2
    have hm : m ∈ uIcc (θ 0) (θ (1 / 2)) ∧ m ≠ θ 0 ∧ m ≠ θ (1 / 2) := by
      refine ⟨?_, fun h => hhalf ?_, fun h => hhalf ?_⟩
      · rcases le_total (θ 0) (θ (1 / 2)) with h | h
        · exact mem_uIcc_of_le (by simp only [m]; linarith) (by simp only [m]; linarith)
        · exact mem_uIcc_of_ge (by simp only [m]; linarith) (by simp only [m]; linarith)
      all_goals simp only [m] at h; push_cast; linarith
    obtain ⟨s, hs, hs'⟩ := intermediate_value_uIcc hθ.continuousOn hm.1
    obtain ⟨t, ht, ht'⟩ := intermediate_value_uIcc (a := (1 / 2 : ℝ)) (b := 1) hθ.continuousOn
      (show m ∈ uIcc (θ (1 / 2)) (θ 1) by rw [hper, uIcc_comm]; exact hm.1)
    rw [uIcc_of_le (by norm_num)] at hs ht
    have hlt : s < t := lt_of_le_of_ne (hs.2.trans ht.1) fun h => by
      have : s = 1 / 2 := le_antisymm hs.2 (h ▸ ht.1)
      exact hm.2.2 (this ▸ hs'.symm)
    have hs0 : s ≠ 0 := fun h => hm.2.1 (h ▸ hs'.symm)
    refine hne s t hlt ?_ 0 (by push_cast; linarith)
    linarith [lt_of_le_of_ne hs.1 hs0.symm, ht.2]
  have hsign : d = 1 ∨ d = -1 := by
    by_contra h
    push Not at h
    obtain ⟨k, hk, hmem⟩ : ∃ k : ℤ, (k = 1 ∨ k = -1) ∧
        θ 0 + k * (2 * Real.pi) ∈ uIoo (θ 0) (θ 1) := by
      rcases lt_or_gt_of_ne hd0 with hneg | hpos
      · have : (d : ℝ) ≤ -2 := by exact_mod_cast (show d ≤ -2 by omega)
        refine ⟨-1, .inr rfl, ?_⟩
        rw [uIoo_of_gt (by rw [h1]; nlinarith), mem_Ioo, h1]
        push_cast
        constructor <;> nlinarith
      · have : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
        refine ⟨1, .inl rfl, ?_⟩
        rw [uIoo_of_lt (by rw [h1]; nlinarith), mem_Ioo, h1]
        push_cast
        constructor <;> nlinarith
    obtain ⟨t, ht, ht'⟩ := intermediate_value_uIcc hθ.continuousOn (uIoo_subset_uIcc_self hmem)
    rw [uIcc_of_le zero_le_one] at ht
    have hk0 : (k : ℝ) ≠ 0 ∧ (k : ℝ) ≠ d := by
      constructor <;> exact_mod_cast (by omega)
    refine hne 0 t (ht.1.lt_of_ne fun h0 => ?_)
      ((ht.2.lt_of_ne fun h0 => ?_).trans_eq (zero_add 1).symm) k ht'
    · refine hk0.1 (mul_right_cancel₀ hπ.ne' ?_)
      rw [← h0] at ht'
      linarith
    · refine hk0.2 (mul_right_cancel₀ hπ.ne' ?_)
      rw [h0, h1] at ht'
      linarith
  refine ⟨hsign, fun a b hab hb => ?_⟩
  have hinj' : Injective θ := fun s t hst => by
    obtain ⟨n, hn⟩ := hinj s t ⟨0, by push_cast; linarith⟩
    have hshift : ∀ k : ℤ, θ (s + k) = θ s + k * (d * (2 * Real.pi)) := fun k => by
      induction k using Int.induction_on with
      | zero => simp
      | succ q ih => push_cast at ih ⊢; rw [← add_assoc, hd, ih]; ring
      | pred q ih =>
        push_cast at ih ⊢
        have := hd (s + (-(q : ℝ) - 1))
        rw [show s + (-(q : ℝ) - 1) + 1 = s + -(q : ℝ) by ring, ih] at this
        linarith
    rw [hn, hshift] at hst
    have : (n : ℝ) * (d * (2 * Real.pi)) = 0 := by linarith
    simp [hd0, Real.pi_ne_zero] at this
    simp [hn, this]
  have hab' := hd a
  rcases hθ.strictMono_of_inj hinj' with hm | hm <;> have hlt := hm hab <;>
    have hlt' := hm (show b < a + 1 from hb) <;> rcases hsign with rfl | rfl <;>
    push_cast at hab' ⊢ <;> constructor <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {U : TopologicalSpace.Opens S} {γ : SimpleClosedCurve I U} {v : S}
  {f : ℂ → S} {g : S → ℂ} {e : ℂ → S}

/-- The coordinate in the disc of a point of a puncture chart other than the centre is not zero. -/
lemma IsPuncturedDisc.inv_ne_zero (hD : IsPuncturedDisc γ v f g) (he : IsPunctureChart I U e v)
    {z : ℂ} (hz : z ≠ 0) (hzD : e z ∈ f '' closedBall 0 1) : g (e z) ≠ 0 := by
  obtain ⟨u, hu, hfu⟩ := hzD
  rw [← hfu, hD.left_inv u hu]
  intro hu0
  rw [hu0, hD.apply_zero, ← he.apply_zero] at hfu
  exact hz (he.isOpenEmbedding.injective hfu).symm

/-- A radial graph over the circle in the part of a puncture chart lying in the disc has no
periodic logarithm in the coordinate of the disc. -/
theorem IsPuncturedDisc.log_apply_add_one_ne (hD : IsPuncturedDisc γ v f g)
    (he : IsPunctureChart I U e v) (hin : ∀ z : ℂ, z.re ≤ 1 → e z ∈ f '' closedBall 0 1)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hper : Periodic ρ 1) (hlow : ∀ t, 1 / 2 ≤ ρ t)
    (hre : ∀ t, (ρ t • unitCircle t).re ≤ 1) {L : ℝ → ℂ} {s : ℝ}
    (hL : ContinuousOn L (Icc s (s + 1)))
    (hexp : ∀ t ∈ Icc s (s + 1), exp (L t) = g (e (ρ t • unitCircle t))) :
    L (s + 1) ≠ L s := by
  intro heq
  have hu : Continuous fun t => unitCircle t := unitCircle.contMDiff_toFun.continuous
  have hρ0 : ∀ t, 0 < ρ t := fun t => lt_of_lt_of_le one_half_pos (hlow t)
  let pt : ℝ × ℝ → ℂ := fun p => (Real.exp p.1 * ρ p.2) • unitCircle p.2
  let T : Set (ℝ × ℝ) := Iic 0 ×ˢ univ
  have hTc : Convex ℝ T := (convex_Iic 0).prod convex_univ
  have hpt : Continuous pt :=
    ((Real.continuous_exp.comp continuous_fst).mul (hρ.comp continuous_snd)).smul
      (hu.comp continuous_snd)
  have hptre : ∀ p ∈ T, (pt p).re ≤ 1 := fun p hp => by
    have h1 := Real.exp_le_one_iff.2 hp.1
    have h2 : (pt p).re = Real.exp p.1 * (ρ p.2 • unitCircle p.2).re := by
      simp only [pt, mul_smul, Complex.smul_re, smul_eq_mul]
    rw [h2]
    rcases le_total (ρ p.2 • unitCircle p.2).re 0 with h | h
    · nlinarith [Real.exp_pos p.1]
    · nlinarith [hre p.2]
  have hpt0 : ∀ p, pt p ≠ 0 := fun p =>
    IsPunctureChart.smul_unitCircle_ne_zero (mul_pos (Real.exp_pos _) (hρ0 _)) _
  have hcont : ContinuousOn (fun p => g (e (pt p))) T :=
    hD.continuousOn_inv.comp (he.contMDiff.continuous.comp hpt).continuousOn
      fun p hp => hin _ (hptre p hp)
  obtain ⟨Θ, hΘ, hΘe⟩ := hasLogOn_of_convex hTc hcont
    fun p hp => hD.inv_ne_zero he (hpt0 p) (hin _ (hptre p hp))
  have hmem : ∀ t : ℝ, ((0 : ℝ), t) ∈ T := fun t => ⟨le_refl (0 : ℝ), mem_univ _⟩
  have hcomp := eqOn_of_isPreconnected (isPreconnected_Icc (a := s) (b := s + 1))
    (θ := fun t => Θ (0, t)) (η := fun t => L t + (Θ (0, s) - L s))
    (hΘ.comp (by fun_prop) fun t _ => hmem t) (hL.add continuousOn_const)
    (fun t ht => by
      rw [exp_add, exp_sub, hΘe _ (hmem t), hexp t ht, hΘe _ (hmem s),
        hexp s (left_mem_Icc.2 (by linarith))]
      simp only [pt, Real.exp_zero, one_mul]
      rw [div_self (hD.inv_ne_zero he (IsPunctureChart.smul_unitCircle_ne_zero (hρ0 s) s)
        (hin _ (hre s))), mul_one])
    (left_mem_Icc.2 (by linarith)) (by ring)
  have hperiod : Θ (0, s + 1) = Θ (0, s) := by
    have := hcomp (right_mem_Icc.2 (by linarith : s ≤ s + 1))
    simpa [heq] using this
  have hshift : ∀ p ∈ T, Θ (p.1, p.2 + 1) = Θ p := by
    have hu1 : ∀ t, unitCircle (t + 1) = unitCircle t := unitCircle.periodic
    refine eqOn_of_isPreconnected hTc.isPreconnected
      (θ := fun p => Θ (p.1, p.2 + 1)) (η := Θ)
      (hΘ.comp (by fun_prop) fun p hp => ⟨hp.1, mem_univ _⟩) hΘ
      (fun p hp => ?_) (a := (0, s)) (hmem s) hperiod
    show exp (Θ (p.1, p.2 + 1)) = exp (Θ p)
    rw [hΘe (p.1, p.2 + 1) ⟨hp.1, mem_univ _⟩, hΘe p hp]
    simp only [pt, hper p.2, hu1 p.2]
  have hint : ∀ (n : ℤ) p, p ∈ T → Θ (p.1, p.2 + n) = Θ p := fun n p hp => by
    induction n using Int.induction_on with
    | zero => simp
    | succ q ih =>
      rw [← ih]; push_cast; rw [← add_assoc]
      exact hshift (p.1, p.2 + q) ⟨hp.1, mem_univ _⟩
    | pred q ih =>
      rw [← ih]; push_cast
      rw [← hshift (p.1, p.2 + (-(q : ℝ) - 1)) ⟨hp.1, mem_univ _⟩]
      congr 2
      ring
  -- a small circle around the centre of the disc
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hD.continuousOn 0 (by simp)).preimage_mem_nhdsWithin
      ((he.isOpenEmbedding.isOpenMap _ (isOpen_ball (x := (0 : ℂ)) (ε := 1 / 2))).mem_nhds
        ⟨0, mem_ball_self one_half_pos, he.apply_zero.trans hD.apply_zero.symm⟩))
  set η := min (δ / 2) 1 with hη
  have hη0 : 0 < η := lt_min (half_pos hδ) one_pos
  have hw : ∀ t, η • unitCircle t ∈ closedBall (0 : ℂ) 1 := fun t => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_unitCircle, mul_one,
      Real.norm_of_nonneg hη0.le]
    exact min_le_right _ _
  have hk : ∀ t, ∃ k ∈ ball (0 : ℂ) (1 / 2), e k = f (η • unitCircle t) := fun t =>
    hball ⟨by
      rw [mem_ball_zero_iff, norm_smul, norm_unitCircle, mul_one, Real.norm_of_nonneg hη0.le]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ), hw t⟩
  choose k hk hek using hk
  have hkc : Continuous k := he.isOpenEmbedding.isInducing.continuous_iff.2
    ((hD.continuousOn.comp_continuous (hu.const_smul η) hw).congr fun t => (hek t).symm)
  have hk0 : ∀ t, k t ≠ 0 := fun t h0 => by
    have h1 := congrArg g (hek t)
    rw [h0, he.apply_zero, ← hD.apply_zero, hD.left_inv _ (by simp), hD.left_inv _ (hw t)] at h1
    exact IsPunctureChart.smul_unitCircle_ne_zero hη0 t h1.symm
  obtain ⟨M, hM, hMe⟩ := exists_continuous_log hkc hk0
  set y : ℝ → ℝ := fun t => (M t).im / (2 * Real.pi) with hy
  set x : ℝ → ℝ := fun t => (M t).re - Real.log (ρ (y t)) with hx
  have hyc : Continuous y := (continuous_im.comp hM).div_const _
  have hxc : Continuous x :=
    (continuous_re.comp hM).sub ((hρ.comp hyc).log fun t => (hρ0 _).ne')
  have hnorm : ∀ t, Real.exp (M t).re = ‖k t‖ := fun t => by rw [← hMe, Complex.norm_exp]
  have hxT : ∀ t, (x t, y t) ∈ T := fun t => by
    refine ⟨show x t ≤ 0 from sub_nonpos.2 ?_, mem_univ _⟩
    rw [Real.le_log_iff_exp_le (hρ0 _), hnorm]
    exact (mem_ball_zero_iff.1 (hk t)).le.trans (hlow _)
  have hkeq : ∀ t, pt (x t, y t) = k t := fun t => by
    simp only [pt, hx, Real.exp_sub, Real.exp_log (hρ0 _), div_mul_cancel₀ _ (hρ0 _).ne', hy]
    rw [← hMe t]
    conv_rhs => rw [← Complex.re_add_im (M t), Complex.exp_add]
    simp only [unitCircle, Complex.real_smul, Complex.ofReal_exp]
    rw [show (2 * Real.pi : ℂ) * (((M t).im / (2 * Real.pi) : ℝ) : ℂ) = ((M t).im : ℂ) by
      push_cast; field_simp]
  have hΛ := eqOn_of_isPreconnected isPreconnected_univ
    (θ := fun t => Θ (x t, y t))
    (η := fun t : ℝ => (2 * Real.pi : ℂ) * t * Complex.I + Θ (x 0, y 0))
    (hΘ.comp (by fun_prop) fun t _ => hxT t) (by fun_prop) (fun t _ => by
      rw [exp_add, hΘe (x t, y t) (hxT t), hΘe (x 0, y 0) (hxT 0)]
      simp only [hkeq, hek, hD.left_inv _ (hw _)]
      simp [unitCircle, Complex.real_smul]
      ring) (mem_univ (0 : ℝ)) (by simp)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, y 1 = y 0 + n := by
    have h10 : k 1 = k 0 := he.isOpenEmbedding.injective (by
      rw [hek, hek, show unitCircle (1 : ℝ) = unitCircle 0 by simpa using unitCircle.periodic 0])
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 ((hMe 1).trans (h10.trans (hMe 0).symm))
    refine ⟨n, ?_⟩
    simp only [hy, hn]
    field_simp
    simp
    ring
  have hx1 : x 1 = x 0 := by
    have h10 : k 1 = k 0 := he.isOpenEmbedding.injective (by
      rw [hek, hek, show unitCircle (1 : ℝ) = unitCircle 0 by simpa using unitCircle.periodic 0])
    have hρn : ρ (y 0 + n) = ρ (y 0) := by simpa using (hper.int_mul n) (y 0)
    simp only [hx, hn, hρn]
    rw [show (M 1).re = (M 0).re from Real.exp_injective (by rw [hnorm, hnorm, h10])]
  have h1 := hΛ (mem_univ (1 : ℝ))
  simp only [hx1, hn, hint n (x 0, y 0) (hxT 0)] at h1
  simp [Real.pi_ne_zero] at h1

end Canon.Skein

end
