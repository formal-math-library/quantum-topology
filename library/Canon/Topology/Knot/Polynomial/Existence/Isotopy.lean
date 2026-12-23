import Canon.Topology.Knot.Polynomial.Existence.ReadOff
import Canon.Topology.Knot.Polynomial.Existence.Disc

open Set

namespace Khovanov.A4

/-- The standard loop around the unit circle. -/
noncomputable def cis (σ : unitInterval) : ℂ := Complex.exp (↑(2 * Real.pi * (σ : ℝ)) * Complex.I)

lemma continuous_cis : Continuous cis := by unfold cis; fun_prop

lemma norm_cis (σ : unitInterval) : ‖cis σ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma cis_zero : cis 0 = 1 := by simp [cis]

lemma cis_one : cis 1 = 1 := by
  simp only [cis, Set.Icc.coe_one, mul_one]
  push_cast
  exact Complex.exp_two_pi_mul_I

/-- `w` is the increase of a continuous logarithm of the path `γ`. -/
def IncrEq (γ : unitInterval → ℂ) (w : ℂ) : Prop :=
  ∃ Γ : unitInterval → ℂ, Continuous Γ ∧ (∀ σ, Complex.exp (Γ σ) = γ σ) ∧ Γ 1 - Γ 0 = w

lemma lift_unique {Γ₁ Γ₂ : unitInterval → ℂ} (h₁ : Continuous Γ₁) (h₂ : Continuous Γ₂)
    (he : ∀ σ, Complex.exp (Γ₁ σ) = Complex.exp (Γ₂ σ)) (h0 : Γ₁ 0 = Γ₂ 0) : Γ₁ = Γ₂ :=
  Complex.isCoveringMap_exp.eq_of_comp_eq h₁ h₂ (funext fun σ => Subtype.ext (he σ)) 0 h0

lemma IncrEq.unique {γ : unitInterval → ℂ} {w w' : ℂ} (h : IncrEq γ w) (h' : IncrEq γ w') :
    w = w' := by
  obtain ⟨Γ, hc, he, rfl⟩ := h
  obtain ⟨Γ', hc', he', rfl⟩ := h'
  have e0 : Complex.exp (Γ' 0 - Γ 0) = 1 := by
    rw [Complex.exp_sub, he, he', div_self]
    rw [← he]; exact Complex.exp_ne_zero _
  have := lift_unique (Γ₂ := fun σ => Γ σ + (Γ' 0 - Γ 0)) hc' (hc.add continuous_const)
    (fun σ => by rw [Complex.exp_add, e0, mul_one, he, he']) (by ring)
  have h1 := congrFun this 1
  rw [h1]; ring

lemma IncrEq.congr {γ γ' : unitInterval → ℂ} {w : ℂ} (h : IncrEq γ w) (e : ∀ σ, γ σ = γ' σ) :
    IncrEq γ' w := by
  obtain ⟨Γ, hc, he, hw⟩ := h
  exact ⟨Γ, hc, fun σ => (he σ).trans (e σ), hw⟩

/-- Homotopy invariance of the increase along loops `σ ↦ K τ (cis σ)` avoiding `0`. -/
lemma IncrEq.homotopy {K : unitInterval → ℂ → ℂ} (hK : Continuous fun p : unitInterval × ℂ =>
    K p.1 p.2) (h0 : ∀ τ z, ‖z‖ = 1 → K τ z ≠ 0) {w : ℂ}
    (h : IncrEq (fun σ => K 0 (cis σ)) w) : IncrEq (fun σ => K 1 (cis σ)) w := by
  obtain ⟨Γ, hc, he, hw⟩ := h
  let H : C(unitInterval × unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨K p.1 (cis p.2), h0 _ _ (norm_cis _)⟩,
      (hK.comp (continuous_fst.prodMk (continuous_cis.comp continuous_snd))).subtype_mk _⟩
  let f : C(unitInterval, ℂ) := ⟨Γ, hc⟩
  have H_0 : ∀ a, H (0, a) = ⟨Complex.exp (f a), Complex.exp_ne_zero _⟩ :=
    fun a => Subtype.ext (he a).symm
  let L := Complex.isCoveringMap_exp.liftHomotopy H f H_0
  have hL : ∀ τ σ, Complex.exp (L (τ, σ)) = K τ (cis σ) := fun τ σ =>
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H f H_0) (τ, σ))
  have hL0 : ∀ σ, L (0, σ) = Γ σ := Complex.isCoveringMap_exp.liftHomotopy_zero H f H_0
  have ew : Complex.exp w = 1 := by
    rw [← hw, Complex.exp_sub, he, he]
    simp only
    rw [cis_one, cis_zero, div_self (h0 _ _ (by simp))]
  have key := lift_unique (Γ₁ := fun τ => L (τ, 1)) (Γ₂ := fun τ => L (τ, 0) + w)
    (L.continuous.comp (continuous_id.prodMk continuous_const))
    ((L.continuous.comp (continuous_id.prodMk continuous_const)).add continuous_const)
    (fun τ => by rw [Complex.exp_add, ew, mul_one, hL, hL, cis_one, cis_zero])
    (by simp only [hL0]; rw [← hw]; ring)
  refine ⟨fun σ => L (1, σ), L.continuous.comp (continuous_const.prodMk continuous_id),
    fun σ => hL 1 σ, ?_⟩
  have h1 : L (1, 1) = L (1, 0) + w := congrFun key 1
  change L (1, 1) - L (1, 0) = w
  rw [h1]; ring

lemma IncrEq.homotopy_iff {K : unitInterval → ℂ → ℂ} (hK : Continuous fun p :
    unitInterval × ℂ => K p.1 p.2) (h0 : ∀ τ z, ‖z‖ = 1 → K τ z ≠ 0) {w : ℂ} :
    IncrEq (fun σ => K 0 (cis σ)) w ↔ IncrEq (fun σ => K 1 (cis σ)) w := by
  refine ⟨IncrEq.homotopy hK h0, fun h => ?_⟩
  have := IncrEq.homotopy (K := fun τ => K (unitInterval.symm τ))
    (hK.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))
    (fun τ z hz => h0 _ z hz) (by simpa using h)
  simpa using this

/-- Straight-line homotopy between loops closer to each other than the first is to `0`. -/
lemma IncrEq.line {F G : ℂ → ℂ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ z, ‖z‖ = 1 → ‖G z - F z‖ < ‖F z‖) {w : ℂ} :
    IncrEq (fun σ => F (cis σ)) w ↔ IncrEq (fun σ => G (cis σ)) w := by
  have := IncrEq.homotopy_iff (K := fun τ z => F z + ((τ : ℝ) : ℂ) * (G z - F z))
    (by fun_prop) (fun τ z hz he => by
      have h1 : ‖F z‖ ≤ ‖G z - F z‖ := by
        have hF := congrArg norm (eq_neg_of_add_eq_zero_left he)
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg τ.2.1] at hF
        rw [hF]
        exact mul_le_of_le_one_left (norm_nonneg (G z - F z)) τ.2.2
      exact absurd (h z hz) (not_lt.2 h1)) (w := w)
  simpa using this

/-- The determinant of the frame `(α, β)` of `ℂ = ℝ²`. -/
noncomputable def det (α β : ℂ) : ℝ := (starRingEnd ℂ α * β).im

/-- The increase of a continuous logarithm along the loop `z.re * α - z.im * β`, where `z` runs once
around the unit circle and the frame `(α, β)` has determinant `d`. The linear map here has
determinant `-d`, so the increase is `2πi` for `d < 0` and `-2πi` for `d > 0`. -/
noncomputable def wlin (d : ℝ) : ℂ :=
  if d < 0 then 2 * Real.pi * Complex.I else -(2 * Real.pi * Complex.I)

lemma incr_P {P : ℂ} (hP : P ≠ 0) : IncrEq (fun σ => P * cis σ) (2 * Real.pi * Complex.I) := by
  refine ⟨fun σ => Complex.log P + ↑(2 * Real.pi * (σ : ℝ)) * Complex.I, by fun_prop,
    fun σ => ?_, ?_⟩
  · rw [Complex.exp_add, Complex.exp_log hP]; rfl
  · simp

lemma incr_N {N : ℂ} (hN : N ≠ 0) :
    IncrEq (fun σ => N * starRingEnd ℂ (cis σ)) (-(2 * Real.pi * Complex.I)) := by
  refine ⟨fun σ => Complex.log N - ↑(2 * Real.pi * (σ : ℝ)) * Complex.I, by fun_prop,
    fun σ => ?_, ?_⟩
  · show Complex.exp (_ - _) = N * starRingEnd ℂ (cis σ)
    rw [Complex.exp_sub, Complex.exp_log hN, cis, ← Complex.exp_conj, div_eq_mul_inv,
      ← Complex.exp_neg]
    congr 2
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  · simp

lemma incr_linear {δ : ℝ} (hδ : 0 < δ) {α β : ℂ} (hd : det α β ≠ 0) :
    IncrEq (fun σ => (δ : ℂ) * ((cis σ).re * α - (cis σ).im * β)) (wlin (det α β)) := by
  set P : ℂ := δ * (α + Complex.I * β) / 2
  set N : ℂ := δ * (α - Complex.I * β) / 2
  have hPN : ∀ z : ℂ, (δ : ℂ) * (z.re * α - z.im * β) = P * z + N * starRingEnd ℂ z := by
    intro z
    apply Complex.ext <;> simp [P, N, Complex.mul_re, Complex.mul_im] <;> ring
  have hsq : ‖P‖ ^ 2 - ‖N‖ ^ 2 = - δ ^ 2 * det α β := by
    simp only [Complex.sq_norm, Complex.normSq_apply, P, N, det]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hδ2 : 0 < δ ^ 2 := by positivity
  unfold wlin
  split_ifs with h
  · have hlt : ‖N‖ < ‖P‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by nlinarith)
    have hP : P ≠ 0 := norm_pos_iff.1 (lt_of_le_of_lt (norm_nonneg _) hlt)
    refine ((IncrEq.line (F := fun z => P * z) (G := fun z => P * z + N * starRingEnd ℂ z)
      (by fun_prop) (by fun_prop) (fun z hz => ?_)).1 (incr_P hP)).congr
      (fun σ => (hPN _).symm)
    simpa [norm_mul, hz] using hlt
  · have hlt : ‖P‖ < ‖N‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by
      have : 0 < det α β := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hd)
      nlinarith)
    have hN : N ≠ 0 := norm_pos_iff.1 (lt_of_le_of_lt (norm_nonneg _) hlt)
    refine ((IncrEq.line (F := fun z => N * starRingEnd ℂ z)
      (G := fun z => P * z + N * starRingEnd ℂ z)
      (by fun_prop) (by fun_prop) (fun z hz => ?_)).1 (incr_N hN)).congr
      (fun σ => (hPN _).symm)
    simpa [norm_mul, hz] using hlt

lemma wlin_inj {d d' : ℝ} (hd : d ≠ 0) (hd' : d' ≠ 0) (h : wlin d = wlin d') :
    SignType.sign d = SignType.sign d' := by
  have hI : (2 * Real.pi * Complex.I) ≠ -(2 * Real.pi * Complex.I) := by
    intro e
    have := congrArg Complex.im e
    simp at this
    linarith [Real.pi_pos]
  unfold wlin at h
  rcases lt_or_gt_of_ne hd with h1 | h1 <;> rcases lt_or_gt_of_ne hd' with h2 | h2
  · rw [sign_neg h1, sign_neg h2]
  · simp [h1, not_lt.2 h2.le] at h; exact absurd h hI
  · simp [h2, not_lt.2 h1.le] at h; exact absurd h.symm hI
  · rw [sign_pos h1, sign_pos h2]

lemma det_ne_zero_left {α β : ℂ} (hd : det α β ≠ 0) : α ≠ 0 := by
  rintro rfl; simp [det] at hd

lemma lower_bound (α β : ℂ) (h k : ℝ) :
    (|h| + |k|) * |det α β| ≤ ‖(h : ℂ) * α - k * β‖ * (‖α‖ + ‖β‖) := by
  set Y : ℂ := (h : ℂ) * α - k * β
  have e1 : (starRingEnd ℂ Y * β).im = h * det α β := by
    simp [Y, det, Complex.mul_re, Complex.mul_im]; ring
  have e2 : (starRingEnd ℂ Y * α).im = k * det α β := by
    simp [Y, det, Complex.mul_re, Complex.mul_im]; ring
  have b1 := Complex.abs_im_le_norm (starRingEnd ℂ Y * β)
  have b2 := Complex.abs_im_le_norm (starRingEnd ℂ Y * α)
  rw [e1, abs_mul, norm_mul, Complex.norm_conj] at b1
  rw [e2, abs_mul, norm_mul, Complex.norm_conj] at b2
  nlinarith

/-- Near a transverse pair of branches, `a (s + h) - b (t + k)` is closer to its linear part than
the linear part is to `0`. -/
lemma key {a b : ℝ → ℂ} {α β : ℂ} {s t : ℝ} (ha : HasDerivAt a α s) (hb : HasDerivAt b β t)
    (hd : det α β ≠ 0) : ∃ ρ > 0, ∀ h k : ℝ, |h| < ρ → |k| < ρ → (h ≠ 0 ∨ k ≠ 0) →
      ‖(a (s + h) - a s) - (b (t + k) - b t) - ((h : ℂ) * α - k * β)‖ <
        ‖(h : ℂ) * α - k * β‖ := by
  set M := ‖α‖ + ‖β‖
  have hM : 0 < M := by
    have := norm_pos_iff.2 (det_ne_zero_left hd); positivity
  set ε := |det α β| / (2 * M)
  have hε : 0 < ε := by have := abs_pos.2 hd; positivity
  obtain ⟨ρa, hρa, Ha⟩ := Metric.eventually_nhds_iff.1
    ((hasDerivAt_iff_isLittleO_nhds_zero.1 ha).def hε)
  obtain ⟨ρb, hρb, Hb⟩ := Metric.eventually_nhds_iff.1
    ((hasDerivAt_iff_isLittleO_nhds_zero.1 hb).def hε)
  refine ⟨min ρa ρb, lt_min hρa hρb, fun h k hh hk hne => ?_⟩
  have ea := Ha (y := h) (by simpa using lt_of_lt_of_le hh (min_le_left _ _))
  have eb := Hb (y := k) (by simpa using lt_of_lt_of_le hk (min_le_right _ _))
  simp only [Real.norm_eq_abs, Complex.real_smul] at ea eb
  have hsum : 0 < |h| + |k| := by
    rcases hne with h0 | h0
    · have := abs_pos.2 h0; positivity
    · have := abs_pos.2 h0; positivity
  have lb := lower_bound α β h k
  have hE : ‖(a (s + h) - a s) - (b (t + k) - b t) - ((h : ℂ) * α - k * β)‖ ≤
      ε * (|h| + |k|) := by
    calc _ = ‖(a (s + h) - a s - h * α) - (b (t + k) - b t - k * β)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
      _ ≤ ε * |h| + ε * |k| := add_le_add ea eb
      _ = _ := by ring
  have h2 : ε * (2 * M) = |det α β| := by simp only [ε]; field_simp
  refine lt_of_le_of_lt hE ?_
  by_contra hc
  rw [not_lt] at hc
  have lb' : (|h| + |k|) * (ε * (2 * M)) ≤ ‖(h : ℂ) * α - k * β‖ * M := by rw [h2]; exact lb
  nlinarith [mul_le_mul_of_nonneg_right hc hM.le, mul_pos (mul_pos hsum hM) hε]

lemma abs_re_im_le {z : ℂ} (hz : ‖z‖ = 1) : |z.re| ≤ 1 ∧ |z.im| ≤ 1 :=
  ⟨hz ▸ Complex.abs_re_le_norm z, hz ▸ Complex.abs_im_le_norm z⟩

lemma re_ne_or_im_ne {z : ℂ} (hz : ‖z‖ = 1) : z.re ≠ 0 ∨ z.im ≠ 0 := by
  by_contra h
  push Not at h
  have : z = 0 := Complex.ext h.1 h.2
  simp [this] at hz

/-- One coordinate of the shrinking of a parameter rectangle onto a small square. -/
lemma coord {φ : ℝ ≃ₜ ℝ} (hφ : StrictMono φ) {s ρ δ r c l : ℝ} (hδ : 0 < δ) (hδρ : δ < ρ)
    (hr : 0 < r) (hr1 : φ s + r < φ (s + ρ)) (hr2 : φ (s - ρ) < φ s - r) (hc : |c| ≤ 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    |φ.symm (φ (s + δ * c) + l * (φ s + r * c - φ (s + δ * c))) - s| < ρ ∧
      (φ (s + δ * c) + l * (φ s + r * c - φ (s + δ * c)) = φ s → c = 0) := by
  set x := φ (s + δ * c)
  set U := x + l * (φ s + r * c - x)
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  have hx1 : φ (s - ρ) < x := hφ (by nlinarith)
  have hx2 : x < φ (s + ρ) := hφ (by nlinarith)
  have hy1 : φ (s - ρ) < φ s + r * c := by nlinarith
  have hy2 : φ s + r * c < φ (s + ρ) := by nlinarith
  have hUe : U = (1 - l) * x + l * (φ s + r * c) := by simp only [U]; ring
  have hl0' : 0 ≤ 1 - l := by linarith
  have hU1 : φ (s - ρ) < U := by
    rw [hUe]; nlinarith [mul_nonneg hl0' (sub_pos.2 hx1).le, mul_nonneg hl0 (sub_pos.2 hy1).le]
  have hU2 : U < φ (s + ρ) := by
    rw [hUe]; nlinarith [mul_nonneg hl0' (sub_pos.2 hx2).le, mul_nonneg hl0 (sub_pos.2 hy2).le]
  refine ⟨abs_sub_lt_iff.2 ⟨?_, ?_⟩, fun hU => ?_⟩
  · have := hφ.lt_iff_lt.1 (show φ (φ.symm U) < φ (s + ρ) by simpa using hU2); linarith
  · have := hφ.lt_iff_lt.1 (show φ (s - ρ) < φ (φ.symm U) by simpa using hU1); linarith
  · rw [hUe] at hU
    rcases lt_trichotomy c 0 with h | h | h
    · have hx : x < φ s := hφ (by nlinarith)
      have hrc := mul_pos hr (neg_pos.2 h)
      have t1 := mul_nonneg hl0' (sub_pos.2 hx).le
      have t2 := mul_nonneg hl0 hrc.le
      have e : (1 - l) * (φ s - x) = 0 := by linarith
      rcases mul_eq_zero.1 e with h1 | h1
      · have : l = 1 := by linarith
        subst this; linarith
      · linarith
    · exact h
    · have hx : φ s < x := hφ (by nlinarith)
      have hrc := mul_pos hr h
      have t1 := mul_nonneg hl0' (sub_pos.2 hx).le
      have t2 := mul_nonneg hl0 hrc.le
      have e : (1 - l) * (x - φ s) = 0 := by linarith
      rcases mul_eq_zero.1 e with h1 | h1
      · have : l = 1 := by linarith
        subst this; linarith
      · linarith

/-- Crossing signs are invariant: `g` an isotopy of injective plane maps from the identity,
carrying the branches `a`, `b` to `A ∘ φ`, `B ∘ ψ`. -/
theorem sign_det_eq (g : unitInterval → ℂ → ℂ)
    (hg : Continuous fun p : unitInterval × ℂ => g p.1 p.2)
    (hinj : ∀ τ, Function.Injective (g τ)) (hg0 : ∀ z, g 0 z = z) {a b A B : ℝ → ℂ}
    (ca : Continuous a) (cb : Continuous b) (cA : Continuous A) (cB : Continuous B)
    {φ ψ : ℝ ≃ₜ ℝ} (hφ : StrictMono φ) (hψ : StrictMono ψ) (hA : ∀ u, g 1 (a u) = A (φ u))
    (hB : ∀ v, g 1 (b v) = B (ψ v)) {s t : ℝ} (hab : a s = b t) {α β α' β' : ℂ}
    (ha : HasDerivAt a α s) (hb : HasDerivAt b β t) (hA' : HasDerivAt A α' (φ s))
    (hB' : HasDerivAt B β' (ψ t)) (hd : det α β ≠ 0) (hd' : det α' β' ≠ 0) :
    SignType.sign (det α β) = SignType.sign (det α' β') := by
  obtain ⟨ρ, hρ, hk⟩ := key ha hb hd
  have uniq : ∀ u v, |u - s| < ρ → |v - t| < ρ → a u = b v → u = s ∧ v = t := by
    intro u v hu hv he
    by_contra hne
    have hne' : u - s ≠ 0 ∨ v - t ≠ 0 := by
      by_contra h'; push Not at h'; exact hne ⟨by linarith [h'.1], by linarith [h'.2]⟩
    have := hk (u - s) (v - t) hu hv hne'
    rw [add_sub_cancel, add_sub_cancel, he, hab] at this
    simp at this
    rw [← norm_neg, neg_sub] at this
    exact lt_irrefl _ this
  set δ := ρ / 2
  have hδ : 0 < δ := by positivity
  have hδρ : δ < ρ := by simp only [δ]; linarith
  have cφ : Continuous φ := φ.continuous
  have cψ : Continuous ψ := ψ.continuous
  have s1 : IncrEq (fun σ => a (s + δ * (cis σ).re) - b (t + δ * (cis σ).im))
      (wlin (det α β)) := by
    refine (IncrEq.line (F := fun z => (δ : ℂ) * (z.re * α - z.im * β))
      (G := fun z => a (s + δ * z.re) - b (t + δ * z.im)) (by fun_prop) (by fun_prop)
      (fun z hz => ?_)).1 (incr_linear hδ hd)
    obtain ⟨h1, h2⟩ := abs_re_im_le hz
    have := hk (δ * z.re) (δ * z.im)
      (by rw [abs_mul, abs_of_pos hδ]; nlinarith) (by rw [abs_mul, abs_of_pos hδ]; nlinarith)
      (by rcases re_ne_or_im_ne hz with h | h
          · exact Or.inl (mul_ne_zero hδ.ne' h)
          · exact Or.inr (mul_ne_zero hδ.ne' h))
    rw [hab] at this
    convert this using 2
    · push_cast; ring
    · push_cast; ring
  have s2 : IncrEq (fun σ => A (φ (s + δ * (cis σ).re)) - B (ψ (t + δ * (cis σ).im)))
      (wlin (det α β)) := by
    have := IncrEq.homotopy (K := fun τ z => g τ (a (s + δ * z.re)) - g τ (b (t + δ * z.im)))
      (by
        have c1 := hg.comp (continuous_fst.prodMk
          (ca.comp (by fun_prop : Continuous fun p : unitInterval × ℂ => s + δ * p.2.re)))
        have c2 := hg.comp (continuous_fst.prodMk
          (cb.comp (by fun_prop : Continuous fun p : unitInterval × ℂ => t + δ * p.2.im)))
        exact c1.sub c2)
      (fun τ z hz he => by
        obtain ⟨h1, h2⟩ := abs_re_im_le hz
        have := uniq _ _ (by rw [add_sub_cancel_left, abs_mul, abs_of_pos hδ]; nlinarith)
          (by rw [add_sub_cancel_left, abs_mul, abs_of_pos hδ]; nlinarith)
          (hinj τ (sub_eq_zero.1 he))
        rcases re_ne_or_im_ne hz with h | h
        · exact mul_ne_zero hδ.ne' h (by linarith [this.1])
        · exact mul_ne_zero hδ.ne' h (by linarith [this.2]))
      (s1.congr (fun σ => by simp only [hg0]))
    exact this.congr (fun σ => by simp only [hA, hB])
  obtain ⟨ρ', hρ', hk'⟩ := key hA' hB' hd'
  set r := min (ρ' / 2) (min (min ((φ (s + ρ) - φ s) / 2) ((φ s - φ (s - ρ)) / 2))
    (min ((ψ (t + ρ) - ψ t) / 2) ((ψ t - ψ (t - ρ)) / 2)))
  have p1 := hφ (show s < s + ρ by linarith)
  have p2 := hφ (show s - ρ < s by linarith)
  have p3 := hψ (show t < t + ρ by linarith)
  have p4 := hψ (show t - ρ < t by linarith)
  have hr : 0 < r := by
    simp only [r, lt_min_iff]; refine ⟨by positivity, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have r1 : r ≤ ρ' / 2 := min_le_left _ _
  have r2 : r ≤ (φ (s + ρ) - φ s) / 2 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have r3 : r ≤ (φ s - φ (s - ρ)) / 2 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have r4 : r ≤ (ψ (t + ρ) - ψ t) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have r5 : r ≤ (ψ t - ψ (t - ρ)) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have s3 : IncrEq (fun σ => A (φ s + r * (cis σ).re) - B (ψ t + r * (cis σ).im))
      (wlin (det α β)) := by
    have := IncrEq.homotopy (K := fun l z =>
        A (φ (s + δ * z.re) + l * (φ s + r * z.re - φ (s + δ * z.re))) -
        B (ψ (t + δ * z.im) + l * (ψ t + r * z.im - ψ (t + δ * z.im)))) (by fun_prop)
      (fun l z hz he => by
        obtain ⟨h1, h2⟩ := abs_re_im_le hz
        obtain ⟨q1, q2⟩ := coord hφ hδ hδρ hr (by linarith) (by linarith) h1 l.2.1 l.2.2
        obtain ⟨q3, q4⟩ := coord hψ hδ hδρ hr (by linarith) (by linarith) h2 l.2.1 l.2.2
        rw [sub_eq_zero, ← φ.apply_symm_apply (φ (s + δ * z.re) + _),
          ← ψ.apply_symm_apply (ψ (t + δ * z.im) + _), ← hA, ← hB] at he
        obtain ⟨e1, e2⟩ := uniq _ _ q1 q3 (hinj 1 he)
        have f1 := q2 (by have := congrArg φ e1; rwa [Homeomorph.apply_symm_apply] at this)
        have f2 := q4 (by have := congrArg ψ e2; rwa [Homeomorph.apply_symm_apply] at this)
        rcases re_ne_or_im_ne hz with h | h
        · exact h f1
        · exact h f2)
      (s2.congr (fun σ => by simp))
    exact this.congr (fun σ => by simp)
  have hAB : A (φ s) = B (ψ t) := by rw [← hA, ← hB, hab]
  have s4 : IncrEq (fun σ => (r : ℂ) * ((cis σ).re * α' - (cis σ).im * β')) (wlin (det α β)) := by
    refine (IncrEq.line (F := fun z => (r : ℂ) * (z.re * α' - z.im * β'))
      (G := fun z => A (φ s + r * z.re) - B (ψ t + r * z.im)) (by fun_prop) (by fun_prop)
      (fun z hz => ?_)).2 s3
    obtain ⟨h1, h2⟩ := abs_re_im_le hz
    have := hk' (r * z.re) (r * z.im)
      (by rw [abs_mul, abs_of_pos hr]; nlinarith) (by rw [abs_mul, abs_of_pos hr]; nlinarith)
      (by rcases re_ne_or_im_ne hz with h | h
          · exact Or.inl (mul_ne_zero hr.ne' h)
          · exact Or.inr (mul_ne_zero hr.ne' h))
    rw [hAB] at this
    convert this using 2
    · push_cast; ring
    · push_cast; ring
  exact wlin_inj hd hd' (s4.unique (incr_linear hr hd'))

open PlaneDiagram

/-- Coordinates `ℝ × ℝ → ℂ`. -/
noncomputable abbrev toC : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap

lemma det_toC (v w : ℝ × ℝ) : det (toC v) (toC w) = v.1 * w.2 - v.2 * w.1 := by
  simp [det, Complex.equivRealProdCLM_symm_apply, Complex.mul_im]; ring

lemma hasDerivAt_toC (D : PlaneDiagram) (i : Fin D.n) (s : ℝ) :
    HasDerivAt (fun u => toC (D.toFun i u).1) (toC (D.velocity i s)) s :=
  toC.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_proj i s)

lemma continuous_toC (D : PlaneDiagram) (i : Fin D.n) :
    Continuous fun u => toC (D.toFun i u).1 :=
  toC.continuous.comp ((D.smooth i).continuous.fst)

/-- The crossing sign of two branches is kept by a diagram isotopy. -/
theorem crossingSign_isotopy {D D' : PlaneDiagram}
    (h : unitInterval → ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ))
    (hc : Continuous (fun p : unitInterval × ((ℝ × ℝ) × ℝ) => h p.1 p.2))
    (h0 : h 0 = Homeomorph.refl _) (hfib : ∀ t y y', (h t y).1 = (h t y').1 ↔ y.1 = y'.1)
    (σ : Fin D.n ≃ Fin D'.n) (φ : Fin D.n → ℝ ≃ₜ ℝ) (hmono : ∀ i, StrictMono (φ i))
    (hL : ∀ i s, h 1 (D.toFun i s) = D'.toFun (σ i) (φ i s)) {i j : Fin D.n} {s t : ℝ}
    (hx : (D.toFun i s).1 = (D.toFun j t).1) (hne : D.toFun i s ≠ D.toFun j t) :
    D'.crossingSign (σ i) (φ i s) (σ j) (φ j t) = D.crossingSign i s j t := by
  let ofC : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  have hto (x : ℝ × ℝ) : ofC (toC x) = x := ofC.apply_symm_apply x
  have hof (z : ℂ) : toC (ofC z) = z := ofC.symm_apply_apply z
  let g : unitInterval → ℂ → ℂ := fun τ z => toC (h τ (ofC z, 0)).1
  have hg1 (u : Fin D.n) (v : ℝ) :
      g 1 (toC (D.toFun u v).1) = toC (D'.toFun (σ u) (φ u v)).1 := by
    simp only [g, hto]
    rw [← hL]
    exact congrArg (fun y => toC y) ((hfib 1 _ _).2 rfl)
  have hd' : (D'.toFun (σ i) (φ i s)).1 = (D'.toFun (σ j) (φ j t)).1 := by
    rw [← hL, ← hL, hfib]; exact hx
  have hne' : D'.toFun (σ i) (φ i s) ≠ D'.toFun (σ j) (φ j t) := by
    rw [← hL, ← hL]; exact fun e => hne ((h 1).injective e)
  unfold crossingSign
  rw [← det_toC, ← det_toC]
  refine (sign_det_eq g ?_ ?_ ?_ (continuous_toC D i) (continuous_toC D j)
    (continuous_toC D' (σ i)) (continuous_toC D' (σ j)) (hmono i) (hmono j)
    (hg1 i) (hg1 j) (congrArg toC hx) (hasDerivAt_toC D i s) (hasDerivAt_toC D j t)
    (hasDerivAt_toC D' (σ i) (φ i s)) (hasDerivAt_toC D' (σ j) (φ j t)) ?_ ?_).symm
  · exact toC.continuous.comp (continuous_fst.comp (hc.comp (continuous_fst.prodMk
      ((ofC.continuous.comp continuous_snd).prodMk continuous_const))))
  · intro τ z z' e
    have e1 := (hfib τ _ _).1 (ofC.symm.injective e)
    simpa using ofC.injective e1
  · intro z; simp only [g, h0]; exact ofC.symm_apply_apply z
  · rw [det_toC]; exact D.transverse i j s t hx hne
  · rw [det_toC]; exact D'.transverse _ _ _ _ hd' hne'

end Khovanov.A4

namespace Khovanov.PlaneDiagram

/-- Isotopic diagrams have isomorphic oriented codes. -/
theorem code_isotopic {D D' : PlaneDiagram} (hD : D.Isotopic D') :
    Nonempty (Code.LinkCode.OIso D.orient D'.orient) := by
  obtain ⟨h, hc, h0, hfib, σ, hφ⟩ := hD
  choose φ hmono hper hL using hφ
  exact nonempty_oIso_of_map (h 1).toEquiv (fun y y' => (hfib 1 y y').1) σ
    (fun i => (φ i).toEquiv) hL hmono hper (fun y y' => (hfib 1 y y').2)
    (fun p => A4.crossingSign_isotopy h hc h0 (fun t y y' => (hfib t y y').1) σ φ hmono hL
      (Pass.cross_eq_iff.1 (cross_partner p)).symm (Pass.pt_ne_of_ne (partner_ne p).symm))

end Khovanov.PlaneDiagram
