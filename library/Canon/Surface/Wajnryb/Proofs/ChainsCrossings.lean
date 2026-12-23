/-
The crossings of a topological chain of curves.
-/
import Canon.Bridge.Proofs.Kuperberg.SurfaceSmoothing
import Canon.Lemmas.Surface.CrossOnce
import Canon.Surface.CurveChain
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# The crossings of a chain

A chain of simple closed curves, each crossing the next once topologically, is a family of curves
crossing in charts: the curves are parametrised so that each passes its crossing with the one
before at time `0` and that with the one after at time `1 / 2`.

## Main results

* `Surface.IsSimpleClosedCurve.exists_param`: a parametrisation through two points at `0` and
  `1 / 2`.
* `Surface.CrossOnce.exists_axisChart`: a chart at a crossing adapted to parametrisations.
* `Surface.IsCurveChain.exists_axisCrossings`: the family of crossings of a chain.
-/

noncomputable section

open Set Filter Topology Function

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- A strictly increasing map of the line which commutes with the translation by one and takes
given values at `0` and `1 / 2`. -/
theorem exists_timeChange {a b : ℝ} (hab : a < b) (hba : b < a + 1) :
    ∃ f : ℝ → ℝ, Continuous f ∧ StrictMono f ∧ Surjective f ∧ f 0 = a ∧ f (1 / 2) = b ∧
      ∀ (x : ℝ) (n : ℤ), f (x + n) = f x + n := by
  set k : ℝ := b - a - 1 / 2
  let d : ℝ → ℝ := fun x => ‖(x : AddCircle (1 : ℝ))‖
  have hd : Continuous d := continuous_norm.comp (AddCircle.continuous_mk' 1)
  have hlip : ∀ x y : ℝ, |d x - d y| ≤ |x - y| := fun x y => by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← AddCircle.coe_sub, AddCircle.norm_eq]
    simpa using round_le (x - y) 0
  have hd0 : d 0 = 0 := by simp [d]
  have hd1 : d (1 / 2) = 1 / 2 := by
    simp only [d, AddCircle.norm_eq]; norm_num [round_eq]
  have hdn : ∀ (x : ℝ) (n : ℤ), d (x + n) = d x := fun x n => by
    simp only [d, AddCircle.norm_eq, inv_one, one_mul, round_add_intCast, mul_one, Int.cast_add]
    ring_nf
  have hk : |2 * k| < 1 := abs_lt.2 ⟨by simp only [k]; linarith, by simp only [k]; linarith⟩
  let f : ℝ → ℝ := fun x => a + x + 2 * k * d x
  have hf : Continuous f := by fun_prop
  have hadd : ∀ (x : ℝ) (n : ℤ), f (x + n) = f x + n := fun x n => by
    simp only [f, hdn]; ring
  have hmono : StrictMono f := fun x y hxy => by
    have h1 : |2 * k * (d y - d x)| < |y - x| := by
      rw [abs_mul]
      rcases eq_or_ne (d y - d x) 0 with h | h
      · simpa [h] using sub_ne_zero.2 hxy.ne'
      · exact (mul_lt_of_lt_one_left (abs_pos.2 h) hk).trans_le (hlip y x)
    have h2 := neg_le_abs (2 * k * (d y - d x))
    rw [abs_of_pos (sub_pos.2 hxy)] at h1
    simp only [f]
    nlinarith
  refine ⟨f, hf, hmono, fun t => ?_, by simp [f, hd0], by simp only [f, hd1, k]; ring, hadd⟩
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (a := (⌊t - a⌋ : ℝ)) (b := (⌊t - a⌋ : ℝ) + 1)
    (by linarith) hf.continuousOn (show t ∈ Icc (f ⌊t - a⌋) (f (⌊t - a⌋ + 1)) by
      have h := hadd 0 ⌊t - a⌋
      have h' := hadd 0 (⌊t - a⌋ + 1)
      push_cast at h'
      rw [zero_add] at h h'
      rw [h, h', show f 0 = a by simp [f, hd0]]
      constructor <;> linarith [Int.floor_le (t - a), Int.lt_floor_add_one (t - a)])
  exact ⟨s, hs⟩

/-- A simple closed curve is the image of the line by a map of period one, injective up to the
period, which is at given points at the times `0` and `1 / 2`. -/
theorem IsSimpleClosedCurve.exists_param {C : Set X} (hC : IsSimpleClosedCurve C) {p q : X}
    (hp : p ∈ C) (hq : q ∈ C) (hpq : p ≠ q) :
    ∃ γ : ℝ → X, Continuous γ ∧ Periodic γ 1 ∧ (∀ x y, γ x = γ y → ∃ n : ℤ, y = x + n) ∧
      range γ = C ∧ γ 0 = p ∧ γ (1 / 2) = q := by
  obtain ⟨η, hη, rfl⟩ := hC
  obtain ⟨u, rfl⟩ := hp
  obtain ⟨v, rfl⟩ := hq
  let e : ℝ → Circle := fun t => Circle.exp (2 * Real.pi * t)
  have hes : ∀ w, ∃ t, e t = w := fun w => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    exact ⟨θ / (2 * Real.pi), by simp only [e]; field_simp⟩
  have hen : ∀ (t : ℝ) (n : ℤ), e (t + n) = e t := fun t n =>
    Circle.exp_eq_exp.2 ⟨n, by ring⟩
  have hei : ∀ s t, e s = e t → ∃ n : ℤ, t = s + n := fun s t h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    exact ⟨-m, mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) (by push_cast; linarith)⟩
  obtain ⟨a, rfl⟩ := hes u
  obtain ⟨b₀, rfl⟩ := hes v
  obtain ⟨b, hab, hba, hb⟩ : ∃ b, a < b ∧ b < a + 1 ∧ e b = e b₀ := by
    refine ⟨b₀ - ⌊b₀ - a⌋, ?_, by linarith [Int.lt_floor_add_one (b₀ - a)], by
      simpa [sub_eq_add_neg] using hen b₀ (-⌊b₀ - a⌋)⟩
    refine lt_of_le_of_ne (by linarith [Int.floor_le (b₀ - a)]) fun h => hpq (congrArg η ?_)
    rw [h]
    simpa [sub_eq_add_neg] using hen b₀ (-⌊b₀ - a⌋)
  obtain ⟨f, hf, hmono, hsurj, hf0, hf1, hfn⟩ := exists_timeChange hab hba
  refine ⟨fun t => η (e (f t)), hη.continuous.comp (Circle.exp.continuous.comp
    (continuous_const.mul hf)), fun t => ?_, fun x y h => ?_, ?_, by simp only [hf0],
    by simp only [hf1, hb]⟩
  · show η (e (f (t + 1))) = _
    rw [show f (t + 1) = f t + ((1 : ℤ) : ℝ) by simpa using hfn t 1, hen]
  · obtain ⟨n, hn⟩ := hei _ _ (hη.injective h)
    exact ⟨n, hmono.injective (by rw [hn, hfn])⟩
  · refine Subset.antisymm (range_subset_iff.2 fun t => mem_range_self _) ?_
    rintro _ ⟨w, rfl⟩
    obtain ⟨t, rfl⟩ := hes w
    obtain ⟨s, rfl⟩ := hsurj t
    exact ⟨s, rfl⟩

/-- A function without zero just to the right of `0` has constant sign there. -/
theorem exists_eventually_mul_pos {g : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hg : ContinuousOn g (Ioo 0 r)) (hne : ∀ u ∈ Ioo 0 r, g u ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < s * g u := by
  have hm : Ioo 0 r ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hr
  by_cases hall : ∀ u ∈ Ioo 0 r, 0 < g u
  · exact ⟨1, .inl rfl, by filter_upwards [hm] with u hu; simpa using hall u hu⟩
  push Not at hall
  obtain ⟨u₀, hu₀, hle⟩ := hall
  refine ⟨-1, .inr rfl, ?_⟩
  filter_upwards [hm] with u hu
  by_contra h
  obtain ⟨x, hx, hx0⟩ := isPreconnected_Ioo.intermediate_value hu₀ hu hg
    (show (0 : ℝ) ∈ Icc (g u₀) (g u) from ⟨hle, by linarith⟩)
  exact hne x hx hx0

/-- A chart at a crossing of two parametrised curves in which they are the axes, the first
running to the right. -/
theorem CrossOnce.exists_axisChart [T2Space X] {a b : Set X} (h : CrossOnce a b) {α β : ℝ → X}
    {s t : ℝ} (hα : Continuous α) (hαi : ∀ x y, α x = α y → ∃ n : ℤ, y = x + n)
    (hαr : range α = a) (hβ : Continuous β) (hβi : ∀ x y, β x = β y → ∃ n : ℤ, y = x + n)
    (hβr : range β = b) (hs : α s ∈ a ∩ b) (ht : β t = α s) :
    ∃ (χ : OpenPartialHomeomorph X ℂ) (η : ℝ), (η = 1 ∨ η = -1) ∧ α s ∈ χ.source ∧
      χ (α s) = 0 ∧ (∀ z ∈ χ.source, (χ z).im = 0 ↔ z ∈ range α) ∧
      (∀ z ∈ χ.source, (χ z).re = 0 ↔ z ∈ range β) ∧
      (∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < (χ (α (s + u))).re) ∧
      ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < η * (χ (β (t + u))).im := by
  obtain ⟨φ, hφ, hab, ha, hb⟩ := h
  have hp : α s = φ (0, 0) := by simpa [hab] using hs
  have key : ∀ c : ℝ, c ≠ 0 → ∃ χ : OpenPartialHomeomorph X ℂ, α s ∈ χ.source ∧
      χ (α s) = 0 ∧ (∀ z ∈ χ.source, (χ z).im = 0 ↔ z ∈ range α) ∧
      (∀ z ∈ χ.source, (χ z).re = 0 ↔ z ∈ range β) ∧
      ∀ z : ℂ, φ (c * z.re, z.im) ∈ χ.source ∧ χ (φ (c * z.re, z.im)) = z := by
    intro c hc
    let L : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph.trans
      ((Homeomorph.mulLeft₀ c hc).prodCongr (Homeomorph.refl ℝ))
    have hψ : IsOpenEmbedding (φ ∘ L) := hφ.comp L.isOpenEmbedding
    set χ := (hψ.toOpenPartialHomeomorph (φ ∘ L)).symm with hχ
    have hval : ∀ z : ℂ, φ (c * z.re, z.im) ∈ χ.source ∧ χ (φ (c * z.re, z.im)) = z := fun z => by
      constructor
      · show φ (c * z.re, z.im) ∈ (hψ.toOpenPartialHomeomorph (φ ∘ L)).target
        rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
        exact ⟨z, rfl⟩
      · exact hψ.toOpenPartialHomeomorph_left_inv
    have hmem : ∀ z ∈ χ.source, ∃ w : ℂ, φ (c * w.re, w.im) = z ∧ χ z = w := fun z hz => by
      change z ∈ (hψ.toOpenPartialHomeomorph (φ ∘ L)).target at hz
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_target] at hz
      obtain ⟨w, rfl⟩ := hz
      exact ⟨w, rfl, (hval w).2⟩
    have h0 := hval 0
    simp only [Complex.zero_re, mul_zero, Complex.zero_im] at h0
    refine ⟨χ, hp ▸ h0.1, hp ▸ h0.2, fun z hz => ?_, fun z hz => ?_, hval⟩
    · obtain ⟨w, rfl, hw⟩ := hmem z hz
      rw [hw, hαr]
      exact ((Set.ext_iff.1 ha (c * w.re, w.im))).symm
    · obtain ⟨w, rfl, hw⟩ := hmem z hz
      rw [hw, hβr]
      refine Iff.trans ?_ ((Set.ext_iff.1 hb (c * w.re, w.im))).symm
      simp [hc]
  obtain ⟨χ, hsrc, h0, him, hre, hval⟩ := key 1 one_ne_zero
  -- the sign of a coordinate just after the crossing
  have hsign : ∀ (γ δ : ℝ → X) (r₀ : ℝ) (F : ℂ → ℝ), Continuous F → Continuous γ →
      (∀ x y, γ x = γ y → ∃ n : ℤ, y = x + n) → γ r₀ = α s →
      (∀ z ∈ χ.source, F (χ z) = 0 → z ∈ range δ) → range γ ∩ range δ ⊆ {α s} →
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ),
        0 < σ * F (χ (γ (r₀ + u))) ∧ γ (r₀ + u) ∈ χ.source := by
    intro γ δ r₀ F hF hγ hγi hγ0 hz hmeet
    have hopen : IsOpen {u : ℝ | γ (r₀ + u) ∈ χ.source} :=
      χ.open_source.preimage (hγ.comp (continuous_const.add continuous_id))
    obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 hopen 0 (by simpa [hγ0] using hsrc)
    have hin : ∀ u ∈ Ioo 0 (min r 1), γ (r₀ + u) ∈ χ.source := fun u hu => hrs (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu.1]
      exact hu.2.trans_le (min_le_left _ _))
    obtain ⟨σ, hσ, hev⟩ := exists_eventually_mul_pos (g := fun u => F (χ (γ (r₀ + u))))
      (lt_min hr one_pos) (hF.comp_continuousOn (χ.continuousOn.comp
        (hγ.comp (continuous_const.add continuous_id)).continuousOn hin)) fun u hu h => by
        have := hmeet ⟨mem_range_self _, hz _ (hin u hu) h⟩
        obtain ⟨n, hn⟩ := hγi r₀ (r₀ + u) (hγ0.trans this.symm)
        have h1 : (0 : ℝ) < n ∧ (n : ℝ) < 1 :=
          ⟨by linarith [hu.1], by linarith [hu.2.trans_le (min_le_right r 1)]⟩
        have h2 : 0 < n ∧ n < 1 := ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
        omega
    exact ⟨σ, hσ, by
      filter_upwards [hev, Ioo_mem_nhdsGT (lt_min hr one_pos)] with u hu hu'
      exact ⟨hu, hin u hu'⟩⟩
  have hmeet : range α ∩ range β ⊆ {α s} := by rw [hαr, hβr, hab, hp]
  obtain ⟨σ, hσ, hσu⟩ := hsign α β s Complex.re Complex.continuous_re hα hαi rfl
    (fun z hz => (hre z hz).1) hmeet
  obtain ⟨η, hη, hηu⟩ := hsign β α t Complex.im Complex.continuous_im hβ hβi ht
    (fun z hz => (him z hz).1) (inter_comm (range α) _ ▸ hmeet)
  obtain ⟨χ', hsrc', h0', him', hre', hval'⟩ := key σ (by rcases hσ with e | e <;> simp [e])
  have hback : ∀ z ∈ χ.source, z = φ ((χ z).re, (χ z).im) := fun z hz => by
    have h := hval (χ z)
    rw [one_mul] at h
    exact χ.injOn hz h.1 h.2.symm
  have hchange : ∀ z ∈ χ.source, χ' z = ⟨σ * (χ z).re, (χ z).im⟩ := fun z hz => by
    have h := (hval' ⟨σ * (χ z).re, (χ z).im⟩).2
    simp only at h
    rw [← mul_assoc, show σ * σ = 1 by rcases hσ with e | e <;> simp [e], one_mul] at h
    rwa [← hback z hz] at h
  refine ⟨χ', η, hη, hsrc', h0', him', hre', hσu.mono fun u hu => ?_, hηu.mono fun u hu => ?_⟩
  · rw [hchange _ hu.2]; exact hu.1
  · rw [hchange _ hu.2]; exact hu.1

/-- A simple closed curve has a second point. -/
theorem IsSimpleClosedCurve.exists_ne {C : Set X} (hC : IsSimpleClosedCurve C) (p : X) :
    ∃ q ∈ C, q ≠ p := by
  obtain ⟨η, hη, rfl⟩ := hC
  have hne : Circle.exp Real.pi ≠ (1 : Circle) := fun h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
    have h2 : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      push_cast
      exact mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    have := Int.cast_injective h2
    omega
  by_cases h : η 1 = p
  · exact ⟨_, mem_range_self (Circle.exp Real.pi), fun h' => hne (hη.injective (h'.trans h.symm))⟩
  · exact ⟨_, mem_range_self 1, h⟩

/-- **The crossings of a chain.** A chain of `m + 1` curves is a family of curves crossing in
charts, curve `k + 1` meeting curve `k` at its time `0` and that at its time `1 / 2`. -/
theorem IsCurveChain.exists_axisCrossings [T2Space X] {m : ℕ} {c : Fin (m + 1) → Set X}
    (hc : IsCurveChain c) :
    ∃ D : Canon.AxisCrossings X (Fin (m + 1)) (Fin m), (∀ i, range (D.curve i) = c i) ∧
      (∀ k, D.fst k = k.castSucc) ∧ (∀ k, D.snd k = k.succ) ∧
      (∀ k, D.fstTime k = 1 / 2) ∧ ∀ k, D.sndTime k = 0 := by
  classical
  have hcross : ∀ k : Fin m, CrossOnce (c k.castSucc) (c k.succ) := fun k =>
    hc.crossOnce _ _ (by simp)
  have hpt : ∀ k : Fin m, ∃ p, c k.castSucc ∩ c k.succ = {p} := fun k => by
    obtain ⟨φ, -, h, -⟩ := hcross k; exact ⟨_, h⟩
  choose P hP using hpt
  have hPa : ∀ k, P k ∈ c k.castSucc ∩ c k.succ := fun k => (hP k).symm ▸ mem_singleton _
  have hPlt : ∀ k l : Fin m, (k : ℕ) < l → P k ≠ P l := fun k l hlt h =>
    disjoint_left.1 (hc.disjoint k.castSucc l.succ (by simp; omega)) (hPa k).1 (h ▸ (hPa l).2)
  have hPinj : Injective P := fun k l h => by
    rcases lt_trichotomy (k : ℕ) l with hlt | heq | hlt
    exacts [absurd h (hPlt k l hlt), Fin.ext heq, absurd h.symm (hPlt l k hlt)]
  have hends : ∀ i : Fin (m + 1), ∃ p q, p ∈ c i ∧ q ∈ c i ∧ p ≠ q ∧
      (∀ k : Fin m, k.succ = i → p = P k) ∧ ∀ k : Fin m, k.castSucc = i → q = P k := by
    intro i
    by_cases hb : ∃ k : Fin m, k.succ = i
    · obtain ⟨k, rfl⟩ := hb
      by_cases ha : ∃ l : Fin m, l.castSucc = k.succ
      · obtain ⟨l, hl⟩ := ha
        exact ⟨P k, P l, (hPa k).2, hl ▸ (hPa l).1, fun h => by
          have := hPinj h; subst this; simp [Fin.ext_iff] at hl,
          fun k' hk' => by rw [Fin.succ_injective _ hk'],
          fun l' hl' => by rw [Fin.castSucc_injective _ (hl'.trans hl.symm)]⟩
      · obtain ⟨q, hq, hqne⟩ := (hc.isSimpleClosedCurve k.succ).exists_ne (P k)
        exact ⟨P k, q, (hPa k).2, hq, hqne.symm,
          fun k' hk' => by rw [Fin.succ_injective _ hk'], fun l hl => absurd ⟨l, hl⟩ ha⟩
    · by_cases ha : ∃ l : Fin m, l.castSucc = i
      · obtain ⟨l, rfl⟩ := ha
        obtain ⟨p, hp, hpne⟩ := (hc.isSimpleClosedCurve l.castSucc).exists_ne (P l)
        exact ⟨p, P l, hp, (hPa l).1, hpne, fun k hk => absurd ⟨k, hk⟩ hb,
          fun l' hl' => by rw [Fin.castSucc_injective _ hl']⟩
      · obtain ⟨η, hη, hr⟩ := hc.isSimpleClosedCurve i
        obtain ⟨q, hq, hqne⟩ := (hc.isSimpleClosedCurve i).exists_ne (η 1)
        exact ⟨η 1, q, hr ▸ mem_range_self _, hq, hqne.symm, fun k hk => absurd ⟨k, hk⟩ hb,
          fun l hl => absurd ⟨l, hl⟩ ha⟩
  choose p q hp hq hpq hpk hqk using hends
  choose γ hγ hγp hγi hγr hγ0 hγ1 using fun i =>
    (hc.isSimpleClosedCurve i).exists_param (hp i) (hq i) (hpq i)
  have hst : ∀ k : Fin m, γ k.castSucc (1 / 2) = P k ∧ γ k.succ 0 = P k := fun k =>
    ⟨(hγ1 _).trans (hqk _ k rfl), (hγ0 _).trans (hpk _ k rfl)⟩
  choose χ η hη hsrc h0 him hre hpos1 hpos2 using fun k =>
    (hcross k).exists_axisChart (hγ k.castSucc) (hγi _) (hγr _) (hγ k.succ) (hγi _) (hγr _)
      (s := 1 / 2) (t := 0) (by rw [(hst k).1]; exact hPa k) ((hst k).2.trans (hst k).1.symm)
  refine ⟨{ curve := γ, continuous_curve := hγ, periodic_curve := hγp,
            curve_injective_mod := hγi, fst := Fin.castSucc, snd := Fin.succ,
            fstTime := fun _ => 1 / 2, sndTime := fun _ => 0, sign := η, sign_eq := hη,
            fst_ne_snd := fun k => by simp [Fin.ext_iff],
            chart := χ, mem_source := hsrc, map_point := h0,
            eq_point := fun k => (hst k).2.trans (hst k).1.symm,
            im_eq_zero_iff := him, re_eq_zero_iff := hre, eventually_re_pos := hpos1,
            eventually_im_pos := hpos2,
            point_injective := fun k l h => hPinj (by
              simpa only [(hst k).1, (hst l).1] using h),
            exists_crossing := fun i j hij x y h => ?_ },
    hγr, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hx : γ i x ∈ c i ∩ c j := ⟨hγr i ▸ mem_range_self _, h ▸ hγr j ▸ mem_range_self _⟩
  rcases lt_trichotomy (i : ℕ) j with hlt | heq | hlt
  · have hj : (j : ℕ) = i + 1 := by
      by_contra hne
      exact disjoint_left.1 (hc.disjoint i j (by omega)) hx.1 hx.2
    obtain ⟨k, rfl⟩ : ∃ k : Fin m, k.castSucc = i := ⟨⟨i, by omega⟩, Fin.ext rfl⟩
    obtain rfl : j = k.succ := Fin.ext (by simpa using hj)
    exact ⟨k, (hst k).1.trans ((hP k ▸ hx : γ k.castSucc x ∈ ({P k} : Set X))).symm,
      .inl ⟨rfl, rfl⟩⟩
  · exact absurd (Fin.ext heq) hij
  · have hi : (i : ℕ) = j + 1 := by
      by_contra hne
      exact disjoint_left.1 (hc.disjoint j i (by omega)) hx.2 hx.1
    obtain ⟨k, rfl⟩ : ∃ k : Fin m, k.castSucc = j := ⟨⟨j, by omega⟩, Fin.ext rfl⟩
    obtain rfl : i = k.succ := Fin.ext (by simpa using hi)
    have hx' : γ k.succ x ∈ c k.castSucc ∩ c k.succ := ⟨hx.2, hx.1⟩
    rw [hP k] at hx'
    exact ⟨k, (hst k).1.trans hx'.symm, .inr ⟨rfl, rfl⟩⟩

end Surface
