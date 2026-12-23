import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CrossingChart
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.TipPair
import Canon.Other.Proofs.Lemmas.Skein.Torus.Squash

/-!
# Straightening a strand beside the core

In the coordinates of the tube a short strand over the core is deformed, without meeting the core,
into one that lies over one point of the core, follows a line of the disc with a small tip to one
side, and is framed along the core. During the deformation the strand stays a graph over a line of
the disc and its framing stays transverse.

## Main definitions

* `Canon.SolidTorus.straightPoint`, `Canon.SolidTorus.straightFrame`

## Main results

* `Canon.SolidTorus.IsCrossingChart.exists_straightening`
-/

noncomputable section

open Set Function Real
open scoped ContDiff Manifold ComplexConjugate
open Canon.Skein.Torus (squashWeight contDiff_squashWeight squashWeight_eq_one)

namespace Canon.SolidTorus

lemma squashWeight_of_two_le {x : ℝ} (hx : 2 ≤ |x|) : squashWeight x = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith [sq_abs x, abs_nonneg x])

/-- The height of a small tip at the side `σ`. -/
def tipProfile (σ ρ x : ℝ) : ℝ := σ * (ρ * tipHeight (x / ρ))

lemma contDiff_tipProfile (σ ρ : ℝ) : ContDiff ℝ ∞ (tipProfile σ ρ) :=
  contDiff_const.mul (contDiff_const.mul (contDiff_tipHeight.comp (contDiff_id.div_const ρ)))

lemma abs_tipProfile_le {σ ρ : ℝ} (hσ : |σ| = 1) (hρ : 0 < ρ) (x : ℝ) :
    |tipProfile σ ρ x| ≤ ρ / 2 := by
  obtain ⟨h₁, h₂⟩ := tipHeight_mem_Icc (x / ρ)
  rw [tipProfile, abs_mul, hσ, one_mul, abs_of_nonneg (mul_nonneg hρ.le h₁)]
  nlinarith

lemma tipProfile_eq_zero {σ ρ x : ℝ} (hρ : 0 < ρ) (h : ρ / 2 ≤ |x|) : tipProfile σ ρ x = 0 := by
  rw [tipProfile, tipHeight_eq_zero (by rw [abs_div, abs_of_pos hρ, le_div_iff₀ hρ]; linarith),
    mul_zero, mul_zero]

lemma deriv_tipProfile {σ ρ : ℝ} (hρ : ρ ≠ 0) (x : ℝ) :
    deriv (tipProfile σ ρ) x = σ * deriv tipHeight (x / ρ) := by
  refine HasDerivAt.deriv ?_
  have h := (((contDiff_tipHeight.differentiable (by simp) (x / ρ)).hasDerivAt.comp x
    ((hasDerivAt_id x).div_const ρ)).const_mul ρ).const_mul σ
  refine h.congr_deriv ?_
  field_simp

lemma deriv_tipProfile_eq_zero {σ ρ x : ℝ} (hρ : 0 < ρ) (h : ρ / 2 < |x|) :
    deriv (tipProfile σ ρ) x = 0 := by
  have he : tipProfile σ ρ =ᶠ[nhds x] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h] with y hy
    exact tipProfile_eq_zero hρ hy.le
  rw [he.deriv_eq, deriv_const]

lemma exists_deriv_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {c : ℝ}
    (h0 : ∀ x, c < |x| → deriv f x = 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv f x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -c) (b := c)).exists_bound_of_continuousOn
    ((hf.continuous_deriv (by simp)).continuousOn)
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : |x| ≤ c
  · exact ((Real.norm_eq_abs _).symm.le.trans (hC x (abs_le.1 hx))).trans (le_max_left _ _)
  · rw [h0 x (not_le.1 hx), abs_zero]
    exact le_max_right _ _

/-- The weight of the straight coordinates at the time `s` and the place `x`. -/
def straightWeight (δ s x : ℝ) : ℝ := smoothTransition (2 * s) * squashWeight (x / δ)

/-- The weight of the framing along the core. -/
def coreWeight (δ s x : ℝ) : ℝ := smoothTransition (2 * s - 1) * squashWeight (2 * (x / δ))

variable (ψ : ℝ × ℝ → ℝ × ℂ) (w : ℂ) (κ σ δ ρ : ℝ)

/-- The deformed strand in the cover of the tube, at the time `p.1` and the place `p.2`. -/
def straightPoint (p : ℝ × ℝ) : ℝ × ℂ :=
  (1 - straightWeight δ p.1 p.2) • ψ (p.2, tipProfile σ ρ p.2) +
    straightWeight δ p.1 p.2 •
      ((ψ 0).1, w * planeMap (κ * Complex.I) (p.2, tipProfile σ ρ p.2))

/-- The framing of the deformed strand. -/
def straightFrame (p : ℝ × ℝ) : ℝ × ℂ :=
  (1 - coreWeight δ p.1 p.2) •
      ((1 - straightWeight δ p.1 p.2) • fderiv ℝ ψ (p.2, tipProfile σ ρ p.2) (0, 1) +
        straightWeight δ p.1 p.2 • ((fderiv ℝ ψ 0 (0, 1)).1, w * (κ * Complex.I))) +
    coreWeight δ p.1 p.2 • ((2 * π, 0) : ℝ × ℂ)

variable {ψ w κ σ δ ρ}

lemma straightWeight_mem (δ s x : ℝ) : straightWeight δ s x ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
      (smoothTransition.le_one _)⟩

lemma coreWeight_mem (δ s x : ℝ) : coreWeight δ s x ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
      (smoothTransition.le_one _)⟩

lemma contDiff_straightWeight (δ : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => straightWeight δ p.1 p.2 :=
  (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)).mul
    (contDiff_squashWeight.comp (contDiff_snd.div_const δ))

lemma contDiff_coreWeight (δ : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℝ => coreWeight δ p.1 p.2 :=
  (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).mul
    (contDiff_squashWeight.comp (contDiff_const.mul (contDiff_snd.div_const δ)))

lemma straightWeight_of_two_mul_le (hδ : 0 < δ) (s : ℝ) {x : ℝ} (h : 2 * δ ≤ |x|) :
    straightWeight δ s x = 0 := by
  rw [straightWeight, squashWeight_of_two_le (by rwa [abs_div, abs_of_pos hδ, le_div_iff₀ hδ]),
    mul_zero]

lemma straightWeight_of_abs_le (hδ : 0 < δ) (s : ℝ) {x : ℝ} (h : |x| ≤ δ) :
    straightWeight δ s x = smoothTransition (2 * s) := by
  rw [straightWeight, squashWeight_eq_one (by rw [abs_div, abs_of_pos hδ, div_le_one hδ]; exact h),
    mul_one]

lemma coreWeight_of_le (hδ : 0 < δ) (s : ℝ) {x : ℝ} (h : δ ≤ |x|) : coreWeight δ s x = 0 := by
  rw [coreWeight, squashWeight_of_two_le (by
    rw [abs_mul, abs_two, abs_div, abs_of_pos hδ]
    linarith [(le_div_iff₀ hδ).2 (by linarith : 1 * δ ≤ |x|)]), mul_zero]

/-- At the time zero the strand is the given one. -/
lemma straight_zero (x : ℝ) :
    straightPoint ψ w κ σ δ ρ (0, x) = ψ (x, tipProfile σ ρ x) ∧
      straightFrame ψ w κ σ δ ρ (0, x) = fderiv ℝ ψ (x, tipProfile σ ρ x) (0, 1) := by
  simp [straightPoint, straightFrame, straightWeight, coreWeight, smoothTransition.zero_of_nonpos]

/-- Away from the middle nothing moves. -/
lemma straight_of_two_mul_le (hδ : 0 < δ) (hρ : 0 < ρ) (hρδ : ρ ≤ δ) (s : ℝ) {x : ℝ}
    (h : 2 * δ ≤ |x|) :
    straightPoint ψ w κ σ δ ρ (s, x) = ψ (x, 0) ∧
      straightFrame ψ w κ σ δ ρ (s, x) = fderiv ℝ ψ (x, 0) (0, 1) := by
  simp [straightPoint, straightFrame, straightWeight_of_two_mul_le hδ s h,
    coreWeight_of_le hδ s (by linarith : δ ≤ |x|),
    tipProfile_eq_zero (σ := σ) hρ (by linarith : ρ / 2 ≤ |x|)]

/-- At the time one the middle is straight and framed by a turn along the core. -/
lemma straight_one (hδ : 0 < δ) {x : ℝ} (h : |x| ≤ δ / 2) :
    straightPoint ψ w κ σ δ ρ (1, x) =
        ((ψ 0).1, w * planeMap (κ * Complex.I) (x, tipProfile σ ρ x)) ∧
      straightFrame ψ w κ σ δ ρ (1, x) = (2 * π, 0) := by
  have hu : coreWeight δ 1 x = 1 := by
    rw [coreWeight, squashWeight_eq_one (by
      rw [abs_mul, abs_two, abs_div, abs_of_pos hδ]
      linarith [(div_le_iff₀ hδ).2 (by linarith : |x| ≤ 1 / 2 * δ)]),
      smoothTransition.one_of_one_le (by norm_num), mul_one]
  simp [straightPoint, straightFrame, hu,
    straightWeight_of_abs_le hδ 1 (by linarith : |x| ≤ δ),
    smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2)]

/-- The deformed strand is smooth where the coordinates are. -/
lemma contDiffAt_straight {r : ℝ} (hψ : ∀ q, ‖q‖ < r → ContDiffAt ℝ ∞ ψ q) {p : ℝ × ℝ}
    (hp : ‖((p.2, tipProfile σ ρ p.2) : ℝ × ℝ)‖ < r) :
    ContDiffAt ℝ ∞ (straightPoint ψ w κ σ δ ρ) p ∧
      ContDiffAt ℝ ∞ (straightFrame ψ w κ σ δ ρ) p := by
  have hq : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.2, tipProfile σ ρ p.2) :=
    contDiff_snd.prodMk ((contDiff_tipProfile σ ρ).comp contDiff_snd)
  have hr := (contDiff_straightWeight δ).contDiffAt (x := p)
  have hu := (contDiff_coreWeight δ).contDiffAt (x := p)
  have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ => (((ψ 0).1,
      w * planeMap (κ * Complex.I) (p.2, tipProfile σ ρ p.2)) : ℝ × ℂ) :=
    contDiff_const.prodMk (contDiff_const.mul ((planeMap _).contDiff.comp hq))
  refine ⟨((contDiffAt_const.sub hr).smul ((hψ _ hp).comp p hq.contDiffAt)).add
    (hr.smul hz.contDiffAt), ?_⟩
  refine ((contDiffAt_const.sub hu).smul ((((contDiffAt_const.sub hr).smul ?_)).add
    (hr.smul contDiffAt_const))).add (hu.smul contDiffAt_const)
  exact (((hψ _ hp).fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const).comp p hq.contDiffAt

/-- Independence of two plane vectors from a non-zero area. -/
lemma linearIndependent_of_area {X Y : ℝ × ℂ} {w : ℂ}
    (h : (conj (X.2 / w) * (Y.2 / w)).im ≠ 0) : LinearIndependent ℝ ![X, Y] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  have h2 : (s : ℂ) * (X.2 / w) + (t : ℂ) * (Y.2 / w) = 0 := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div,
      show (s : ℂ) * X.2 + (t : ℂ) * Y.2 = 0 by simpa [Complex.real_smul] using congrArg Prod.snd e,
      zero_div]
  set p := X.2 / w
  set q := Y.2 / w
  have h3 := congrArg Complex.re h2
  have h4 := congrArg Complex.im h2
  simp at h3 h4
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h
  constructor
  · have : s * (p.re * q.im + -p.im * q.re) = 0 := by linear_combination q.im * h3 - q.re * h4
    exact (mul_eq_zero.1 this).resolve_right h
  · have : t * (p.re * q.im + -p.im * q.re) = 0 := by linear_combination p.re * h4 - p.im * h3
    exact (mul_eq_zero.1 this).resolve_right h

/-- The area of a strand and a framing close to a linear strand and its framing. -/
lemma im_conj_mul_ne_zero {P v e z : ℂ} {C V W ε m : ℝ} (hP : (conj P * v).im = v.im)
    (hP' : ‖P‖ ≤ 1 + W) (he : ‖e‖ ≤ ε * C) (hz : ‖z - v‖ ≤ ε) (hεC : ε * C ≤ 1)
    (hv : ‖v‖ ≤ V) (hvm : m ≤ |v.im|) (hm : 0 < m)
    (hsmall : ε * ((C * V + (2 + W)) / m) ≤ 1 / 2) :
    (conj (P + e) * z).im ≠ 0 := by
  intro h0
  have e2 : v.im = -((conj e * v).im + (conj (P + e) * (z - v)).im) := by
    rw [← hP]
    have : conj (P + e) * z = conj P * v + conj e * v + conj (P + e) * (z - v) := by
      simp only [map_add]; ring
    rw [this, Complex.add_im, Complex.add_im] at h0
    linarith
  have hn : ‖P + e‖ ≤ 2 + W := (norm_add_le _ _).trans (by linarith)
  have e3 : |v.im| ≤ ε * (C * V + (2 + W)) := by
    rw [e2, abs_neg]
    refine ((abs_add_le _ _).trans (add_le_add (Complex.abs_im_le_norm _)
      (Complex.abs_im_le_norm _))).trans ?_
    simp only [norm_mul, Complex.norm_conj]
    calc ‖e‖ * ‖v‖ + ‖P + e‖ * ‖z - v‖ ≤ ε * C * V + (2 + W) * ε :=
          add_le_add (mul_le_mul he hv (norm_nonneg _) ((norm_nonneg e).trans he))
            (mul_le_mul hn hz (norm_nonneg _) ((norm_nonneg _).trans hn))
      _ = _ := by ring
  have e4 : m ≤ m / 2 := calc
    m ≤ |v.im| := hvm
    _ ≤ ε * ((C * V + (2 + W)) / m) * m := by
        rw [mul_assoc, div_mul_cancel₀ _ hm.ne']; exact e3
    _ ≤ 1 / 2 * m := mul_le_mul_of_nonneg_right hsmall hm.le
    _ = m / 2 := by ring
  linarith

/-- The framing is transverse where its linear part and the velocity span an area. -/
lemma linearIndependent_straight {s x : ℝ} {X : ℝ × ℂ} (hw : w ≠ 0)
    (hψ : DifferentiableAt ℝ ψ (x, tipProfile σ ρ x)) (hu : coreWeight δ s x ∈ Icc (0 : ℝ) 1)
    (harea : (conj (X.2 / w) *
      ((1 - straightWeight δ s x) •
          fderiv ℝ (fun q => (ψ q).2 / w) (x, tipProfile σ ρ x) (0, 1) +
        straightWeight δ s x • ((κ : ℂ) * Complex.I))).im ≠ 0)
    (hne : X.2 ≠ 0) :
    LinearIndependent ℝ ![X, straightFrame ψ w κ σ δ ρ (s, x)] := by
  rcases hu.2.eq_or_lt with hu1 | hu1
  · have e : straightFrame ψ w κ σ δ ρ (s, x) = ((2 * π, 0) : ℝ × ℂ) := by
      simp [straightFrame, hu1]
    rw [e, LinearIndependent.pair_iff]
    intro p q hpq
    have h2 := congrArg Prod.snd hpq
    simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, Prod.snd_zero] at h2
    obtain rfl : p = 0 := (smul_eq_zero.1 h2).resolve_right hne
    have h1 := congrArg Prod.fst hpq
    simp [pi_ne_zero] at h1
    exact ⟨rfl, h1⟩
  · refine linearIndependent_of_area (w := w) ?_
    have hsnd : fderiv ℝ (fun q => (ψ q).2 / w) (x, tipProfile σ ρ x) (0, 1) =
        (fderiv ℝ ψ (x, tipProfile σ ρ x) (0, 1)).2 / w := by
      have hd : HasFDerivAt (fun q => w⁻¹ • (ψ q).2) _ (x, tipProfile σ ρ x) :=
        ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp (x, tipProfile σ ρ x)
          hψ.hasFDerivAt).const_smul (w⁻¹ : ℂ)
      rw [show (fun q => (ψ q).2 / w) = fun q => w⁻¹ • (ψ q).2 from
        funext fun q => by simp [div_eq_inv_mul], hd.fderiv]
      simp [div_eq_inv_mul]
    have e : (straightFrame ψ w κ σ δ ρ (s, x)).2 / w = (1 - coreWeight δ s x) •
        ((1 - straightWeight δ s x) • ((fderiv ℝ ψ (x, tipProfile σ ρ x) (0, 1)).2 / w) +
          straightWeight δ s x • ((κ : ℂ) * Complex.I)) := by
      simp [straightFrame, Complex.real_smul]
      field_simp
    rw [e, Complex.real_smul, mul_left_comm, Complex.im_ofReal_mul]
    exact mul_ne_zero (by linarith) (hsnd ▸ harea)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {τ : Circle × ℂ → M} {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- The deformed strands are graphs over a line of the disc with transverse framings, and their
distance from the core bounds the distance from the middle. -/
theorem IsCrossingChart.exists_straightening {a : ℂ} {δ₀ : ℝ}
    (h : IsCrossingChart I τ φ ψ w a δ₀) :
    ∃ r > 0, r ≤ δ₀ ∧ ∃ K > 0, ∀ κ σ δ ρ s : ℝ, |κ| = 1 → 0 < κ * a.im → |σ| = 1 → 0 < ρ →
      ρ ≤ δ → 3 * δ ≤ r →
      InjOn (fun x => (straightPoint ψ w κ σ δ ρ (s, x)).2 / w) (Ioo (-r) r) ∧
      ∀ x, |x| < r →
        ‖((x, tipProfile σ ρ x) : ℝ × ℝ)‖ < r ∧
        ‖((x, tipProfile σ ρ x) : ℝ × ℝ)‖ ≤ K * ‖(straightPoint ψ w κ σ δ ρ (s, x)).2 / w‖ ∧
        LinearIndependent ℝ ![deriv (fun y => straightPoint ψ w κ σ δ ρ (s, y)) x,
          straightFrame ψ w κ σ δ ρ (s, x)] := by
  obtain ⟨G, hG0, hG⟩ := exists_deriv_bound contDiff_tipHeight (c := 1 / 2) fun x hx => by
    have he : tipHeight =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
      exact tipHeight_eq_zero hy.le
    rw [he.deriv_eq, deriv_const]
  obtain ⟨X, hX0, hX⟩ := exists_deriv_bound contDiff_squashWeight (c := 2) fun x hx => by
    have he : squashWeight =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
      exact squashWeight_of_two_le hy.le
    rw [he.deriv_eq, deriv_const]
  set m := min |a.im| 1
  have hm : 0 < m := lt_min (abs_pos.2 h.im_ne_zero) one_pos
  set V := ‖a‖ + 1
  have hV : 1 ≤ V := le_add_of_nonneg_left (norm_nonneg a)
  set C := 1 + G + 3 * X
  have hC : 1 ≤ C := by linarith
  set K := (V + 1) / m + 1
  have hK : 1 ≤ K := le_add_of_nonneg_left (by positivity)
  set B := C * (1 + V / m) + K + (C * V + (2 + G * V)) / m + C + 1
  have hB : 0 < B := by positivity
  obtain ⟨r, hr, hrδ, hlin⟩ := h.exists_linear_bound (ε := 1 / (2 * B)) (by positivity)
  refine ⟨r, hr, hrδ, 2 * K, by positivity, fun κ σ δ ρ s hκ hκa hσ hρ hρδ hδr => ?_⟩
  set ε := 1 / (2 * B)
  have hε : 0 < ε := by positivity
  have hεB : ε * B = 1 / 2 := by simp only [ε]; field_simp
  have hεle : ∀ c, c ≤ B → ε * c ≤ 1 / 2 := fun c hc => hεB ▸ mul_le_mul_of_nonneg_left hc hε.le
  have hδ : 0 < δ := hρ.trans_le hρδ
  set f : ℝ × ℝ → ℂ := fun q => (ψ q).2 / w
  set g := tipProfile σ ρ
  have hg' : ∀ x, |deriv g x| ≤ G := fun x => by
    rw [deriv_tipProfile hρ.ne', abs_mul, hσ, one_mul]
    exact hG _
  -- the second vector at the weight `c`
  set v : ℝ → ℂ := fun c => (1 - c : ℝ) * a + (c : ℝ) * (κ * Complex.I)
  have hvim : ∀ c ∈ Icc (0 : ℝ) 1, m ≤ |(v c).im| := fun c hc => by
    have e : |(v c).im| = |κ * (v c).im| := by rw [abs_mul, hκ, one_mul]
    rw [e]
    refine le_trans ?_ (le_abs_self _)
    have hκ2 : κ * κ = 1 := by rw [← abs_mul_abs_self, hκ, one_mul]
    have hab : κ * a.im = |a.im| := by rw [← abs_of_pos hκa, abs_mul, hκ, one_mul]
    have e2 : κ * (v c).im = (1 - c) * |a.im| + c * (κ * κ) := by
      simp [v, ← hab]; ring
    rw [e2, hκ2, mul_one]
    nlinarith [min_le_left |a.im| 1, min_le_right |a.im| 1, hc.1, hc.2]
  have hvnorm : ∀ c ∈ Icc (0 : ℝ) 1, ‖v c‖ ≤ V := fun c hc => by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hc.2])]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hc.1])
    · simp only [norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, hκ,
        abs_of_nonneg hc.1]
      linarith [hc.2]
  have hmix : ∀ c : ℝ, ∀ q : ℝ × ℝ, (1 - c) • planeMap a q + c • planeMap (κ * Complex.I) q =
      planeMap (v c) q := fun c q => by
    simp [v, Complex.real_smul]; ring
  set R : ℝ → ℝ := straightWeight δ s
  set F : ℝ → ℂ := fun x => (1 - R x) • f (x, g x) + R x • planeMap (κ * Complex.I) (x, g x)
  have hF : ∀ x, (straightPoint ψ w κ σ δ ρ (s, x)).2 / w = F x := fun x => by
    simp [straightPoint, F, R, f, g, Complex.real_smul]
    field_simp [h.scale_ne_zero]
  have hnorm : ∀ x, |x| < r → ‖((x, g x) : ℝ × ℝ)‖ < r := fun x hx => by
    rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨hx, (abs_tipProfile_le hσ hρ x).trans_lt (by linarith)⟩
  -- either the weight is constant, or the tip is flat
  have hcase : ∀ x, (R x = smoothTransition (2 * s) ∧ deriv R x = 0) ∨
      (δ ≤ |x| ∧ g x = 0 ∧ deriv g x = 0) := fun x => by
    by_cases hx : |x| < δ
    · refine .inl ⟨straightWeight_of_abs_le hδ s hx.le, ?_⟩
      have he : R =ᶠ[nhds x] fun _ => smoothTransition (2 * s) := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
        exact straightWeight_of_abs_le hδ s hy.le
      rw [he.deriv_eq, deriv_const]
    · exact .inr ⟨not_lt.1 hx, tipProfile_eq_zero hρ (by linarith [not_lt.1 hx]),
        deriv_tipProfile_eq_zero hρ (by linarith [not_lt.1 hx])⟩
  have hR : ∀ x, HasDerivAt R (deriv R x) x := fun x =>
    (((contDiff_straightWeight δ).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) x).hasDerivAt
  have hR' : ∀ x, |deriv R x| * ‖((x, g x) : ℝ × ℝ)‖ ≤ 3 * X := fun x => by
    rcases hcase x with ⟨-, h0⟩ | ⟨-, hgx, -⟩
    · rw [h0, abs_zero, zero_mul]; positivity
    by_cases hx : |x| ≤ 3 * δ
    · have e : deriv R x =
          smoothTransition (2 * s) * (deriv squashWeight (x / δ) * (1 / δ)) :=
        ((((contDiff_squashWeight.differentiable (by simp)) (x / δ)).hasDerivAt.comp x
          ((hasDerivAt_id x).div_const δ)).const_mul _).deriv
      rw [e, Prod.norm_def, hgx, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs,
        abs_mul, abs_mul, abs_of_nonneg (smoothTransition.nonneg _),
        abs_of_pos (by positivity : 0 < 1 / δ), show 3 * X = 1 * (X * (1 / δ)) * (3 * δ) by
          field_simp]
      exact mul_le_mul (mul_le_mul (smoothTransition.le_one _)
        (mul_le_mul_of_nonneg_right (hX _) (by positivity)) (by positivity) zero_le_one) hx
        (abs_nonneg _) (by positivity)
    · have he : R =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
          (show 2 * δ < |x| by linarith)] with y hy
        exact straightWeight_of_two_mul_le hδ s hy.le
      rw [he.deriv_eq, deriv_const, abs_zero, zero_mul]; positivity
  -- the derivative is close to that of the linear strand
  have hFd : ∀ x, |x| < r → ∃ e : ℂ, ‖e‖ ≤ ε * C ∧
      HasDerivAt F (planeMap (v (R x)) (1, deriv g x) + e) x := fun x hx => by
    have hq := hnorm x hx
    have hfd : HasDerivAt (fun y => f (y, g y)) (fderiv ℝ f (x, g x) (1, deriv g x)) x :=
      (((h.smooth _ (hq.trans_le hrδ)).snd.div_const w).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun y => (y, g y)) x
        ((hasDerivAt_id x).prodMk ((contDiff_tipProfile σ ρ).differentiable (by simp) x).hasDerivAt)
    have hLd : HasDerivAt (fun y => planeMap (κ * Complex.I) (y, g y))
        (planeMap (κ * Complex.I) (1, deriv g x)) x :=
      (planeMap _).hasFDerivAt.comp_hasDerivAt (f := fun y => (y, g y)) x
        ((hasDerivAt_id x).prodMk ((contDiff_tipProfile σ ρ).differentiable (by simp) x).hasDerivAt)
    have hd := (((hR x).const_sub 1).fun_smul hfd).fun_add ((hR x).fun_smul hLd)
    refine ⟨(1 - R x) • (fderiv ℝ f (x, g x) (1, deriv g x) - planeMap a (1, deriv g x)) +
      deriv R x • (planeMap a (x, g x) - f (x, g x)), ?_, hd.congr_deriv ?_⟩
    · obtain ⟨h1, h2⟩ := hlin _ hq
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_sub_rev (planeMap a _)]
      have hn : ‖((1, deriv g x) : ℝ × ℝ)‖ ≤ 1 + G := by
        rw [Prod.norm_def, norm_one, Real.norm_eq_abs]
        exact max_le (by linarith) ((hg' x).trans (by linarith))
      have hR1 : |1 - R x| ≤ 1 := by
        obtain ⟨u1, u2⟩ := straightWeight_mem δ s x
        rw [abs_le]; constructor <;> linarith
      calc _ ≤ 1 * (ε * (1 + G)) + |deriv R x| * (ε * ‖((x, g x) : ℝ × ℝ)‖) :=
            add_le_add (mul_le_mul hR1 ((h2 _).trans (mul_le_mul_of_nonneg_left hn hε.le))
              (norm_nonneg _) zero_le_one) (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
        _ ≤ ε * C := by nlinarith [hR' x]
    · have hflat : deriv R x • planeMap (κ * Complex.I) (x, g x) =
          deriv R x • planeMap a (x, g x) := by
        rcases hcase x with ⟨-, h0⟩ | ⟨-, hgx, -⟩
        · simp [h0]
        · simp [hgx]
      rw [← hmix, ← sub_eq_zero]
      have e := sub_eq_zero.2 hflat
      simp only [Complex.real_smul] at e ⊢
      push_cast at e ⊢
      linear_combination e
  refine ⟨?_, fun x hx => ⟨hnorm x hx, ?_, ?_⟩⟩
  · -- a linear functional increases along the strand
    set c := smoothTransition (2 * s)
    have hc : c ∈ Icc (0 : ℝ) 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    set t := (v c).re / (v c).im
    have ht : |t| ≤ V / m := by
      rw [abs_div]
      exact div_le_div₀ (by linarith) ((Complex.abs_re_le_norm _).trans (hvnorm c hc)) hm
        (hvim c hc)
    set l : ℂ →L[ℝ] ℝ := Complex.reCLM - t • Complex.imCLM
    have hl : ∀ z : ℂ, l z = z.re - t * z.im := fun z => by simp [l]
    have hmono : StrictMonoOn (fun x => l (F x)) (Ioo (-r) r) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun x hx => ?_) fun x hx => ?_
      · obtain ⟨e, -, he⟩ := hFd x (abs_lt.2 hx)
        exact (l.continuous.continuousAt.comp he.continuousAt).continuousWithinAt
      · rw [interior_Ioo] at hx
        obtain ⟨e, he, hd⟩ := hFd x (abs_lt.2 hx)
        have hd' : HasDerivAt (fun x => l (F x)) _ x := l.hasFDerivAt.comp_hasDerivAt x hd
        rw [hd'.deriv, map_add]
        have hlin1 : l (planeMap (v (R x)) (1, deriv g x)) = 1 := by
          rcases hcase x with ⟨hRx, -⟩ | ⟨-, -, hg0⟩
          · rw [hRx, planeMap_apply, hl]
            have : (v c).im ≠ 0 := abs_pos.1 (hm.trans_le (hvim c hc))
            simp [t]
            field_simp
            ring
          · rw [hg0, planeMap_apply, hl]
            simp
        have hle : |l e| ≤ ε * (C * (1 + V / m)) := by
          rw [hl]
          refine (abs_sub _ _).trans ?_
          rw [abs_mul]
          calc |e.re| + |t| * |e.im| ≤ ‖e‖ + V / m * ‖e‖ := add_le_add (Complex.abs_re_le_norm e)
                (mul_le_mul ht (Complex.abs_im_le_norm e) (abs_nonneg _) (by positivity))
            _ ≤ ε * C + V / m * (ε * C) := by gcongr
            _ = _ := by ring
        have hB' := hεle (C * (1 + V / m)) (by
          simp only [B]
          linarith [show 0 ≤ (C * V + (2 + G * V)) / m by positivity])
        rw [hlin1]
        linarith [abs_le.1 hle]
    intro x hx y hy e
    refine hmono.injOn hx hy ?_
    simp only [hF] at e
    exact congrArg l e
  · -- the distance from the core
    obtain ⟨h1, -⟩ := hlin _ (hnorm x hx)
    have hc := straightWeight_mem δ s x
    set q : ℝ × ℝ := (x, g x)
    have he : ‖F x - planeMap (v (R x)) q‖ ≤ ε * ‖q‖ := by
      rw [← hmix, show F x - ((1 - R x) • planeMap a q + R x • planeMap (κ * Complex.I) q) =
        (1 - R x) • (f q - planeMap a q) by simp only [F, smul_sub]; abel, norm_smul,
        Real.norm_of_nonneg (by linarith [hc.2] : 0 ≤ 1 - R x)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hc.1])).trans h1
    rw [hF]
    set z := planeMap (v (R x)) q
    have hz : ‖z‖ ≤ ‖F x‖ + ε * ‖q‖ := by
      have := norm_le_norm_add_norm_sub' z (F x)
      rw [norm_sub_rev] at this
      linarith
    have him : |g x| * m ≤ ‖z‖ := by
      refine le_trans ?_ (Complex.abs_im_le_norm z)
      rw [show z.im = g x * (v (R x)).im by simp [z, q], abs_mul]
      exact mul_le_mul_of_nonneg_left (hvim _ hc) (abs_nonneg _)
    have hre : |x| ≤ ‖z‖ + |g x| * V := by
      have e : (x : ℂ) = z - (g x : ℂ) * v (R x) := by simp [z, q]
      rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hvnorm _ hc) (abs_nonneg _)
    have hq : ‖q‖ ≤ K * ‖z‖ := by
      have hg1 : |g x| ≤ ‖z‖ / m := (le_div_iff₀ hm).2 him
      have e : K * ‖z‖ = ‖z‖ + V * (‖z‖ / m) + ‖z‖ / m := by simp only [K]; ring
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, e]
      have hzm : 0 ≤ ‖z‖ / m := by positivity
      refine max_le ?_ ?_ <;> nlinarith [norm_nonneg z, abs_nonneg (g x)]
    have hεK := hεle K (by
      simp only [B]
      linarith [show 0 ≤ C * (1 + V / m) by positivity,
        show 0 ≤ (C * V + (2 + G * V)) / m by positivity])
    nlinarith [norm_nonneg q, norm_nonneg (F x), norm_nonneg z]
  · -- the framing stays transverse
    obtain ⟨e, he, hd⟩ := hFd x hx
    set c := R x
    have hc := straightWeight_mem δ s x
    set z₁ := planeMap (v c) (1, deriv g x) + e
    have hPd : HasDerivAt (fun y => straightPoint ψ w κ σ δ ρ (s, y))
        (deriv (fun y => straightPoint ψ w κ σ δ ρ (s, y)) x) x :=
      (((contDiffAt_straight (fun q hq => h.smooth q (hq.trans_le hrδ))
        (p := (s, x)) (hnorm x hx)).1.comp x
          (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by simp)).hasDerivAt
    have hz₁ : (deriv (fun y => straightPoint ψ w κ σ δ ρ (s, y)) x).2 / w = z₁ := by
      have h1 := ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt x hPd).div_const w
      exact h1.unique (hd.congr_of_eventuallyEq (.of_forall hF))
    have hP : (conj (planeMap (v c) (1, deriv g x)) * v c).im = (v c).im := by
      simp [Complex.mul_im]
      ring
    have hP' : ‖planeMap (v c) (1, deriv g x)‖ ≤ 1 + G * V := by
      rw [planeMap_apply]
      refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hg' x) (hvnorm c hc) (norm_nonneg _) hG0
    have hB₁ := hεle ((C * V + (2 + G * V)) / m) (by
      simp only [B]
      linarith [show 0 ≤ C * (1 + V / m) by positivity])
    have hB₂ := hεle C (by
      simp only [B]
      linarith [show 0 ≤ C * (1 + V / m) by positivity,
        show 0 ≤ (C * V + (2 + G * V)) / m by positivity])
    have hwedge : ∀ z₂ : ℂ, ‖z₂ - v c‖ ≤ ε → (conj z₁ * z₂).im ≠ 0 := fun z₂ hz₂ =>
      im_conj_mul_ne_zero hP hP' he hz₂ (by linarith) (hvnorm c hc) (hvim c hc) hm hB₁
    refine linearIndependent_straight h.scale_ne_zero
      (((h.smooth _ ((hnorm x hx).trans_le hrδ))).differentiableAt (by simp))
      (coreWeight_mem δ s x) ?_ fun h0 => ?_
    · rw [hz₁]
      refine hwedge _ ?_
      obtain ⟨-, h2⟩ := hlin _ (hnorm x hx)
      have e' : (1 - c) • fderiv ℝ f (x, g x) (0, 1) + c • ((κ : ℂ) * Complex.I) - v c =
          (1 - c) • (fderiv ℝ f (x, g x) (0, 1) - planeMap a (0, 1)) := by
        simp [v, Complex.real_smul]
        ring
      rw [e', norm_smul, Real.norm_of_nonneg (by linarith [hc.2] : 0 ≤ 1 - c)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hc.1])).trans ((h2 _).trans ?_)
      simp [Prod.norm_def]
    · rw [h0, zero_div] at hz₁
      exact hwedge (v c) (by simpa using hε.le) (by simp [← hz₁])

end Canon.SolidTorus

end
