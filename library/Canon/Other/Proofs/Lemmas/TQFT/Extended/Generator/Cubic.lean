import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Monotone

/-!
# Families of cubics

The zero set of `-y ^ 3 + A t * y + K t` is regular if its double roots are crossed with non-zero
speed. A function of height, time and position moving affinely from one function to a second one
is regular if the two are and, at the points where a slice is critical, their difference has an
extremum wherever it vanishes.

## Main definitions

* `Bord2.cubicFn A K`, `Bord2.IsCubicRegular A K`: the cubics and their regularity.
* `Bord2.ramp u v`: the smooth step between two times.
* `Bord2.blendFn G G'`: the family from `G` to `G'`.
* `Bord2.CubicBand a a'`: cubic curves between the zeros of `-y ^ 3 + a * y` and of
  `-y ^ 3 + a' * y`, with `CubicBand.profile` and `CubicBand.mirror`.
* `Bord2.CubicBand.blend`: the surface profile of the family between two of them.

## Main results

* `Bord2.isRegularFunction_blendFn`, `Bord2.isRegularFunction_blend_cubic`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon.Bord2

open Real (smoothTransition)

/-- The smooth step from `0` to `1` between the times `u` and `v`. -/
def ramp (u v t : ℝ) : ℝ := smoothTransition ((t - u) / (v - u))

variable {u v u' v' t : ℝ}

theorem contDiff_ramp (u v : ℝ) : ContDiff ℝ ∞ (ramp u v) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem hasDerivAt_ramp (u v t : ℝ) : HasDerivAt (ramp u v) (deriv (ramp u v) t) t :=
  ((contDiff_ramp u v).differentiable (by simp) t).hasDerivAt

theorem ramp_mem (u v t : ℝ) : ramp u v t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem ramp_of_le (h : u ≤ v) (ht : t ≤ u) : ramp u v t = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem ramp_of_ge (h : u < v) (ht : v ≤ t) : ramp u v t = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

theorem deriv_ramp (u v t : ℝ) :
    deriv (ramp u v) t = deriv smoothTransition ((t - u) / (v - u)) * (1 / (v - u)) := by
  refine HasDerivAt.deriv ?_
  exact (((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt).comp t
    (((hasDerivAt_id t).sub_const u).div_const (v - u))

theorem deriv_ramp_nonneg (h : u < v) : 0 ≤ deriv (ramp u v) t := by
  rw [deriv_ramp]
  exact mul_nonneg (deriv_smoothTransition_nonneg _) (one_div_nonneg.2 (by linarith))

theorem deriv_ramp_pos (h : u < t) (h' : t < v) : 0 < deriv (ramp u v) t := by
  rw [deriv_ramp]
  exact mul_pos (deriv_smoothTransition_pos (div_pos (by linarith) (by linarith))
    ((div_lt_one (by linarith)).2 (by linarith))) (one_div_pos.2 (by linarith))

theorem deriv_ramp_eq_zero (h : u < v) (ht : t ≤ u ∨ v ≤ t) : deriv (ramp u v) t = 0 := by
  rw [deriv_ramp, deriv_smoothTransition_eq_zero (ht.imp
    (fun ht ↦ div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    fun ht ↦ (one_le_div (by linarith)).2 (by linarith)), zero_mul]

/-- A later step lies below an earlier one. -/
theorem ramp_le_ramp (h : u < v) (h' : u' < v') (hu : u' ≤ u) (hv : v' ≤ v) :
    ramp u v t ≤ ramp u' v' t := by
  rcases le_total t u with ht | ht
  · rw [ramp_of_le h.le ht]
    exact (ramp_mem _ _ _).1
  rcases le_total v' t with ht' | ht'
  · rw [ramp_of_ge h' ht']
    exact (ramp_mem _ _ _).2
  refine smoothTransition.monotone ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 hv) (sub_nonneg.2 ht),
    mul_nonneg (sub_nonneg.2 hu) (show 0 ≤ v - t by linarith)]

/-- The cubic of two functions of time. -/
def cubicFn (A K : ℝ → ℝ) (x : ℝ × ℝ) : ℝ := -x.2 ^ 3 + A x.1 * x.2 + K x.1

/-- The cubic of a number. -/
def cubicEnd (a y : ℝ) : ℝ := -y ^ 3 + a * y

/-- The double roots of a cubic are crossed with non-zero speed. -/
def IsCubicRegular (A K : ℝ → ℝ) : Prop :=
  ∀ t y, A t = 3 * y ^ 2 → K t = -2 * y ^ 3 → deriv A t * y + deriv K t ≠ 0

variable {A A' K K' : ℝ → ℝ}

theorem contDiff_cubicFn (hA : ContDiff ℝ ∞ A) (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (cubicFn A K) :=
  (((contDiff_snd.pow 3).neg).add ((hA.comp contDiff_fst).mul contDiff_snd)).add
    (hK.comp contDiff_fst)

theorem fderiv_cubicFn (hA : ContDiff ℝ ∞ A) (hK : ContDiff ℝ ∞ K) (t y : ℝ) :
    fderiv ℝ (cubicFn A K) (t, y) (1, 0) = deriv A t * y + deriv K t ∧
      fderiv ℝ (cubicFn A K) (t, y) (0, 1) = -(3 * y ^ 2) + A t := by
  obtain ⟨h₁, h₂⟩ := hasDerivAt_slices (contDiff_cubicFn hA hK) t y
  refine ⟨h₁.unique ?_, h₂.unique ?_⟩
  · exact (((hA.differentiable (by simp) t).hasDerivAt.mul_const y).const_add (-y ^ 3)).add
      (hK.differentiable (by simp) t).hasDerivAt
  · have h := (((hasDerivAt_id' y).pow 3).neg.add ((hasDerivAt_id' y).const_mul (A t))).add_const
      (K t)
    exact h.congr_deriv (by simp)

theorem isRegularFunction_cubicFn (hA : ContDiff ℝ ∞ A) (hK : ContDiff ℝ ∞ K)
    (h : IsCubicRegular A K) : IsRegularFunction (cubicFn A K) := by
  refine ⟨contDiff_cubicFn hA hK, fun ⟨t, y⟩ hx h0 ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := fderiv_cubicFn hA hK t y
  rw [h0] at h₁ h₂
  simp only [zero_apply, cubicFn] at h₁ h₂ hx
  have e : A t = 3 * y ^ 2 := by linarith
  exact h t y e (by rw [e] at hx; linarith) h₁.symm

/-- Negating the constant terms reflects the curve in position. -/
theorem IsCubicRegular.neg (h : IsCubicRegular A K) : IsCubicRegular A fun t ↦ -K t := by
  intro t y e₁ e₂ e₃
  rw [deriv.fun_neg] at e₃
  refine h t (-y) (by rw [e₁]; ring) (by linear_combination -e₂) ?_
  linear_combination -e₃

/-- The family moving affinely in height from `G` to `G'`. -/
def blendFn {E : Type*} (G G' : E → ℝ) (x : ℝ × E) : ℝ :=
  (1 - smoothTransition x.1) * G x.2 + smoothTransition x.1 * G' x.2

/-- A family is regular if its ends are and their difference has an extremum wherever it vanishes
at a critical point of a slice. -/
theorem isRegularFunction_blendFn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G G' : E → ℝ} (hG : IsRegularFunction G) (hG' : IsRegularFunction G')
    (h : ∀ c ∈ Ioo (0 : ℝ) 1, ∀ x, fderiv ℝ (fun z ↦ (1 - c) * G z + c * G' z) x = 0 →
      G x = G' x → IsLocalExtr (fun z ↦ G' z - G z) x) :
    IsRegularFunction (blendFn G G') := by
  have hσ : ContDiff ℝ ∞ fun x : ℝ × E ↦ smoothTransition x.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have hF : ContDiff ℝ ∞ (blendFn G G') :=
    ((contDiff_const.sub hσ).mul (hG.contDiff.comp contDiff_snd)).add
      (hσ.mul (hG'.contDiff.comp contDiff_snd))
  refine ⟨hF, fun ⟨s, x⟩ hx h0 ↦ ?_⟩
  have dG := (hG.contDiff.differentiable (by simp) x).hasFDerivAt
  have dG' := (hG'.contDiff.differentiable (by simp) x).hasFDerivAt
  have hd := (hF.differentiable (by simp) (s, x)).hasFDerivAt
  rw [h0] at hd
  have hc : HasFDerivAt (fun z ↦ (1 - smoothTransition s) * G z + smoothTransition s * G' z)
      (0 : E →L[ℝ] ℝ) x := by
    have := hd.comp x ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))
    simpa [blendFn, Function.comp_def] using this
  have e := hc.unique ((dG.const_mul (1 - smoothTransition s)).add
    (dG'.const_mul (smoothTransition s)))
  simp only [blendFn] at hx
  by_cases hs : s ∈ Ioo (0 : ℝ) 1
  · have hs' : HasDerivAt (fun r ↦ blendFn G G' (r, x)) 0 s := by
      have := hd.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
      simpa [Function.comp_def] using this
    have hσ' := ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) s).hasDerivAt
    have hu := hs'.unique (((hσ'.const_sub 1).mul_const (G x)).add (hσ'.mul_const (G' x)))
    have hG₀ : G x = G' x := by
      have : deriv smoothTransition s * (G' x - G x) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left (deriv_smoothTransition_pos hs.1 hs.2).ne']
    have hσ1 : smoothTransition s ∈ Ioo (0 : ℝ) 1 :=
      ⟨smoothTransition.pos_of_pos hs.1, smoothTransition.lt_one_of_lt_one hs.2⟩
    have hext := (h _ hσ1 x hc.fderiv hG₀).hasFDerivAt_eq_zero (dG'.sub dG)
    rw [sub_eq_zero] at hext
    rw [hext, ← add_smul, sub_add_cancel, one_smul] at e
    rw [← hG₀, ← add_mul, sub_add_cancel, one_mul] at hx
    exact hG.fderiv_ne_zero x hx e.symm
  · rcases not_and_or.1 hs with hs | hs <;> rw [not_lt] at hs
    · rw [smoothTransition.zero_of_nonpos hs] at e hx
      simp at e hx
      exact hG.fderiv_ne_zero x hx e.symm
    · rw [smoothTransition.one_of_one_le hs] at e hx
      simp at e hx
      exact hG'.fderiv_ne_zero x hx e.symm

/-- A combination of two families is the family of the combinations. -/
theorem blendFn_combination {E : Type*} (G G' H H' : E → ℝ) (c : ℝ) :
    (fun x ↦ (1 - c) * blendFn G G' x + c * blendFn H H' x) =
      blendFn (fun z ↦ (1 - c) * G z + c * H z) fun z ↦ (1 - c) * G' z + c * H' z :=
  funext fun x ↦ by unfold blendFn; ring

/-- A combination of two cubics is the cubic of the combinations. -/
theorem cubicFn_combination (A K A' K' : ℝ → ℝ) (c : ℝ) :
    (fun x ↦ (1 - c) * cubicFn A K x + c * cubicFn A' K' x) =
      cubicFn (fun t ↦ (1 - c) * A t + c * A' t) fun t ↦ (1 - c) * K t + c * K' t :=
  funext fun x ↦ by unfold cubicFn; ring

/-- The family between two cubics with linear terms at most `1` is regular if their difference
keeps one sign in the strip between `-1` and `1`. -/
theorem isRegularFunction_blend_cubic (hA : ContDiff ℝ ∞ A) (hK : ContDiff ℝ ∞ K)
    (hA' : ContDiff ℝ ∞ A') (hK' : ContDiff ℝ ∞ K') (h : IsCubicRegular A K)
    (h' : IsCubicRegular A' K') (hle : ∀ t, A t ≤ 1 ∧ A' t ≤ 1)
    (hΔ : (∀ t y, |y| < 1 → 0 ≤ (A' t - A t) * y + (K' t - K t)) ∨
      ∀ t y, |y| < 1 → (A' t - A t) * y + (K' t - K t) ≤ 0) :
    IsRegularFunction (blendFn (cubicFn A K) (cubicFn A' K')) := by
  refine isRegularFunction_blendFn (isRegularFunction_cubicFn hA hK h)
    (isRegularFunction_cubicFn hA' hK' h') fun c hc ⟨t, y⟩ h0 he ↦ ?_
  rw [cubicFn_combination] at h0
  have e := (fderiv_cubicFn ((contDiff_const.mul hA).add (contDiff_const.mul hA'))
    ((contDiff_const.mul hK).add (contDiff_const.mul hK')) t y
    (A := fun t ↦ (1 - c) * A t + c * A' t)
    (K := fun t ↦ (1 - c) * K t + c * K' t)).2
  rw [h0] at e
  simp only [zero_apply] at e
  have hy : |y| < 1 := by
    rw [abs_lt]
    constructor <;>
      nlinarith [mul_le_mul_of_nonneg_left (hle t).1 (sub_nonneg.2 hc.2.le),
        mul_le_mul_of_nonneg_left (hle t).2 hc.1.le]
  have hU : ∀ᶠ z : ℝ × ℝ in 𝓝 (t, y), |z.2| < 1 :=
    continuous_snd.abs.continuousAt.eventually (eventually_lt_nhds hy)
  have hval : ∀ z : ℝ × ℝ, cubicFn A' K' z - cubicFn A K z =
      (A' z.1 - A z.1) * z.2 + (K' z.1 - K z.1) := fun z ↦ by unfold cubicFn; ring
  have h00 : cubicFn A' K' (t, y) - cubicFn A K (t, y) = 0 := by rw [he, sub_self]
  rcases hΔ with hΔ | hΔ
  · left
    filter_upwards [hU] with z hz
    rw [h00, hval]
    exact hΔ z.1 z.2 hz
  · right
    filter_upwards [hU] with z hz
    rw [h00, hval]
    exact hΔ z.1 z.2 hz

/-- The roots of a cubic with small coefficients are at most `2` in absolute value. -/
theorem abs_le_two_of_cubic {a k y : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (hk : k ∈ Icc (-1 : ℝ) 1)
    (h : -y ^ 3 + a * y + k = 0) : |y| ≤ 2 := by
  rw [abs_le]
  constructor <;> by_contra! hy
  · nlinarith [mul_nonneg (sub_nonneg.2 ha.2) (show 0 ≤ -y by linarith), hk.1, hk.2,
      mul_pos (show 0 < -y - 2 by linarith) (show 0 < -y by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.2 ha.2) (show 0 ≤ y by linarith), hk.1, hk.2,
      mul_pos (show 0 < y - 2 by linarith) (show 0 < y by linarith)]

/-- A cubic curve between the zeros of `-y ^ 3 + a * y` and those of `-y ^ 3 + a' * y`. -/
structure CubicBand (a a' : ℝ) where
  /-- The linear term. -/
  linTerm : ℝ → ℝ
  /-- The constant term. -/
  constTerm : ℝ → ℝ
  /-- The length. -/
  length : ℝ
  length_nonneg : 0 ≤ length
  contDiff_linTerm : ContDiff ℝ ∞ linTerm
  contDiff_constTerm : ContDiff ℝ ∞ constTerm
  regular : IsCubicRegular linTerm constTerm
  linTerm_mem : ∀ t, linTerm t ∈ Icc (-1 : ℝ) 1
  constTerm_mem : ∀ t, constTerm t ∈ Icc (-1 : ℝ) 1
  before : ∀ t ≤ (1 / 8 : ℝ), linTerm t = a ∧ constTerm t = 0
  after : ∀ t, length - 1 / 8 ≤ t → linTerm t = a' ∧ constTerm t = 0

namespace CubicBand

variable {a a' : ℝ} (B C : CubicBand a a')

/-- The function of a cubic curve. -/
abbrev fn : ℝ × ℝ → ℝ := cubicFn B.linTerm B.constTerm

theorem abs_le_two {y : ℝ} {t : ℝ} (h : B.fn (t, y) = 0) : |y| ≤ 2 :=
  abs_le_two_of_cubic (B.linTerm_mem t) (B.constTerm_mem t) h

/-- The curve profile of a cubic curve. -/
def profile : CurveProfile (cubicEnd a) (cubicEnd a') where
  fn := B.fn
  length := B.length
  length_nonneg := B.length_nonneg
  regular := isRegularFunction_cubicFn B.contDiff_linTerm B.contDiff_constTerm B.regular
  exists_bound := ⟨2, fun _ hx ↦ B.abs_le_two hx⟩
  exists_collar := ⟨1 / 8, by norm_num, fun t y ht ↦ by
      rw [fn, cubicFn, cubicEnd, (B.before t ht.le).1, (B.before t ht.le).2, add_zero],
    fun t y ht ↦ by
      rw [fn, cubicFn, cubicEnd, (B.after t ht.le).1, (B.after t ht.le).2, add_zero]⟩

/-- The curve reflected in position. -/
def mirror : CubicBand a a' where
  linTerm := B.linTerm
  constTerm t := -B.constTerm t
  length := B.length
  length_nonneg := B.length_nonneg
  contDiff_linTerm := B.contDiff_linTerm
  contDiff_constTerm := B.contDiff_constTerm.neg
  regular := B.regular.neg
  linTerm_mem := B.linTerm_mem
  constTerm_mem t := ⟨neg_le_neg (B.constTerm_mem t).2, neg_le.1 (B.constTerm_mem t).1⟩
  before t ht := ⟨(B.before t ht).1, by rw [(B.before t ht).2, neg_zero]⟩
  after t ht := ⟨(B.after t ht).1, by rw [(B.after t ht).2, neg_zero]⟩

/-- The surface profile of the family between two cubic curves. -/
def blend (h : IsRegularFunction (blendFn B.fn C.fn)) : SurfaceProfile B.profile C.profile where
  fn := blendFn B.fn C.fn
  regular := h
  exists_bound := ⟨2, fun x hx ↦ by
    obtain ⟨s, t, y⟩ := x
    have h₀ := smoothTransition.nonneg s
    have h₁ := smoothTransition.le_one s
    have hA := B.linTerm_mem t
    have hA' := C.linTerm_mem t
    have hK := B.constTerm_mem t
    have hK' := C.constTerm_mem t
    refine abs_le_two_of_cubic
      (a := (1 - smoothTransition s) * B.linTerm t + smoothTransition s * C.linTerm t)
      (k := (1 - smoothTransition s) * B.constTerm t + smoothTransition s * C.constTerm t)
      ((convex_Icc (-1 : ℝ) 1) hA hA' (sub_nonneg.2 h₁) h₀ (sub_add_cancel _ _))
      ((convex_Icc (-1 : ℝ) 1) hK hK' (sub_nonneg.2 h₁) h₀ (sub_add_cancel _ _)) ?_
    simp only [blendFn, fn, cubicFn] at hx
    linear_combination hx⟩
  exists_bottom := ⟨0, fun s t y hs ↦ by
    simp [blendFn, profile, smoothTransition.zero_of_nonpos hs.le]⟩
  exists_top := ⟨1, fun s t y hs ↦ by
    simp [blendFn, profile, smoothTransition.one_of_one_le hs.le]⟩
  exists_left := ⟨1 / 8, by norm_num, fun s t y ht ↦ by
    simp only [blendFn, fn, cubicFn, (B.before t ht.le).1, (B.before t ht.le).2,
      (C.before t ht.le).1, (C.before t ht.le).2, cubicEnd]
    ring_nf⟩
  exists_right := ⟨max B.length C.length, fun s t y ht ↦ by
    have hB : B.length - 1 / 8 ≤ t := by linarith [le_max_left B.length C.length]
    have hC : C.length - 1 / 8 ≤ t := by linarith [le_max_right B.length C.length]
    simp only [blendFn, fn, cubicFn, (B.after t hB).1, (B.after t hB).2,
      (C.after t hC).1, (C.after t hC).2, cubicEnd]
    ring_nf⟩

end CubicBand

end Canon.Bord2
