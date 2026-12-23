import Canon.Skein.Surface.ArcCurve
import Mathlib.Analysis.Complex.Convex

noncomputable section

namespace BigonWidening

open Set Topology Real

/-- The Möbius map `z ↦ (1 + z)/(1 - z)`: the open disc onto the right half-plane.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
def mob (z : ℂ) : ℂ := (1 + z) / (1 - z)

/-- The inverse Möbius map `w ↦ (w - 1)/(w + 1)`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
def mobInv (w : ℂ) : ℂ := (w - 1) / (w + 1)

/-- `|1 - z|² > 0` for `z ≠ 1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem normSq_one_sub_pos {z : ℂ} (hz : z ≠ 1) : 0 < Complex.normSq (1 - z) :=
  Complex.normSq_pos.2 (sub_ne_zero.2 (Ne.symm hz))

/-- `|w + 1|² > 0` for `w ≠ -1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem normSq_add_one_pos {w : ℂ} (hw : w ≠ -1) : 0 < Complex.normSq (w + 1) :=
  Complex.normSq_pos.2 fun h => hw (eq_neg_of_add_eq_zero_left h)

/-- `Re (mob z) · |1 - z|² = 1 - |z|²`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem mob_re_mul (z : ℂ) (hz : z ≠ 1) :
    (mob z).re * Complex.normSq (1 - z) = 1 - Complex.normSq z := by
  have h := (normSq_one_sub_pos hz).ne'
  rw [mob, Complex.div_re]; field_simp; simp [Complex.normSq_apply]; ring

/-- `Im (mob z) · |1 - z|² = 2 Im z`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem mob_im_mul (z : ℂ) (hz : z ≠ 1) :
    (mob z).im * Complex.normSq (1 - z) = 2 * z.im := by
  have h := (normSq_one_sub_pos hz).ne'
  rw [mob, Complex.div_im]; field_simp; simp; ring

/-- `|mobInv w|² · |w + 1|² = |w + 1|² - 4 Re w` for `w ≠ -1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem mobInv_normSq_mul (w : ℂ) (hw : w ≠ -1) :
    Complex.normSq (mobInv w) * Complex.normSq (w + 1) = Complex.normSq (w + 1) - 4 * w.re := by
  have h := (normSq_add_one_pos hw).ne'
  rw [mobInv, Complex.normSq_div]; field_simp; simp [Complex.normSq_apply]; ring

/-- `Im (mobInv w) · |w + 1|² = 2 Im w`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem mobInv_im_mul (w : ℂ) (hw : w ≠ -1) :
    (mobInv w).im * Complex.normSq (w + 1) = 2 * w.im := by
  have h := (normSq_add_one_pos hw).ne'
  rw [mobInv, Complex.div_im]; field_simp; simp; ring

/-- `mob ∘ mobInv = id` away from `-1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem mob_mobInv {w : ℂ} (hw : w ≠ -1) : mob (mobInv w) = w := by
  have h : w + 1 ≠ 0 := fun h => hw (eq_neg_of_add_eq_zero_left h)
  rw [mob, mobInv]; field_simp; ring

/-- `mobInv ∘ mob = id` away from `1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem mobInv_mob {z : ℂ} (hz : z ≠ 1) : mobInv (mob z) = z := by
  have h : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  rw [mob, mobInv]; field_simp; ring

/-- `mobInv` never takes the value `1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem mobInv_ne_one {w : ℂ} (hw : w ≠ -1) : mobInv w ≠ 1 := by
  have h : w + 1 ≠ 0 := fun h => hw (eq_neg_of_add_eq_zero_left h)
  rw [mobInv, Ne, div_eq_one_iff_eq h]; intro h'
  have : (-2 : ℂ) = 0 := by linear_combination h'
  norm_num at this

/-- `mob z ≠ 0` for `z ≠ ±1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem mob_ne_zero {z : ℂ} (h₁ : z ≠ 1) (h₂ : z ≠ -1) : mob z ≠ 0 :=
  div_ne_zero (fun h => h₂ (eq_neg_of_add_eq_zero_right h)) (sub_ne_zero.2 (Ne.symm h₁))

/-- A point of the closed right half-plane is not `-1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem ne_neg_one_of_re_nonneg {w : ℂ} (hw : 0 ≤ w.re) : w ≠ -1 := by
  rintro rfl; norm_num at hw

/-- `|z|² < 1 ↔ ‖z‖ < 1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem normSq_lt_one_iff {z : ℂ} : Complex.normSq z < 1 ↔ ‖z‖ < 1 := by
  rw [Complex.normSq_eq_norm_sq, sq_lt_one_iff₀ (norm_nonneg _)]

/-- `|z|² = 1 ↔ ‖z‖ = 1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem normSq_eq_one_iff {z : ℂ} : Complex.normSq z = 1 ↔ ‖z‖ = 1 := by
  rw [Complex.normSq_eq_norm_sq, pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero]

/-- A point of the open disc is not `1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem ne_one_of_norm_lt {z : ℂ} (hz : ‖z‖ < 1) : z ≠ 1 := by rintro rfl; simp at hz

/-- `mob` takes the open disc into the open right half-plane.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem re_mob_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (mob z).re := by
  have h := mob_re_mul z (ne_one_of_norm_lt hz)
  have hN := normSq_one_sub_pos (ne_one_of_norm_lt hz)
  have h1 := normSq_lt_one_iff.2 hz
  nlinarith

/-- `mob` takes the circle minus `1` into the imaginary axis.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem re_mob_eq_zero {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) : (mob z).re = 0 := by
  have h := mob_re_mul z h1
  rw [normSq_eq_one_iff.2 hz, sub_self] at h
  exact (mul_eq_zero.1 h).resolve_right (normSq_one_sub_pos h1).ne'

/-- `mobInv` takes the open right half-plane into the open disc.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem norm_mobInv_lt {w : ℂ} (hw : 0 < w.re) : ‖mobInv w‖ < 1 := by
  have h := mobInv_normSq_mul w (ne_neg_one_of_re_nonneg hw.le)
  have hN := normSq_add_one_pos (ne_neg_one_of_re_nonneg hw.le)
  rw [← normSq_lt_one_iff]; nlinarith

/-- `mobInv` takes the imaginary axis into the unit circle.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem norm_mobInv_eq {w : ℂ} (hw : w.re = 0) : ‖mobInv w‖ = 1 := by
  have h := mobInv_normSq_mul w (ne_neg_one_of_re_nonneg hw.ge)
  have hN := normSq_add_one_pos (ne_neg_one_of_re_nonneg hw.ge)
  rw [← normSq_eq_one_iff]
  rw [hw, mul_zero, sub_zero] at h
  exact (mul_eq_right₀ hN.ne').1 h

/-- `φ` restricted to `s` is an embedding if `φ` is continuous on `s` and has a left inverse
continuous on `φ '' s`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem isEmbedding_domRestrict {s : Set ℂ} {φ ψ : ℂ → ℂ} (hφ : ContinuousOn φ s)
    (hψ : ContinuousOn ψ (φ '' s)) (h : ∀ z ∈ s, ψ (φ z) = z) : IsEmbedding (s.domRestrict φ) := by
  let e : s → φ '' s := fun z => ⟨φ z, mem_image_of_mem _ z.2⟩
  have he : Continuous e := hφ.domRestrict.subtype_mk _
  have hg : Continuous fun w : φ '' s => ψ w := hψ.domRestrict
  have hc : (fun w : φ '' s => ψ w) ∘ e = Subtype.val := funext fun z => h z z.2
  have hi : IsInducing e := IsInducing.of_comp he hg (hc ▸ IsInducing.subtypeVal)
  refine ⟨IsInducing.subtypeVal.comp hi, fun a b hab => ?_⟩
  have := congrArg ψ hab
  simp only [domRestrict_apply] at this
  exact Subtype.ext (by rw [← h a a.2, ← h b b.2]; exact this)

/-- The component of `x` in `s` is `A` if `A ⊆ s` is preconnected and an open `u ∋ x` cuts
`s ∩ u = A` off from the rest of `s`, covered by an open `v` disjoint from `u`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem connectedComponentIn_eq_of {Y : Type*} [TopologicalSpace Y] {s A u v : Set Y} {x : Y}
    (hA : IsPreconnected A) (hx : x ∈ A) (hAs : A ⊆ s) (hu : IsOpen u) (hv : IsOpen v)
    (huv : Disjoint u v) (hs : s ⊆ u ∪ v) (hsu : s ∩ u ⊆ A) (hxu : x ∈ u) :
    connectedComponentIn s x = A := by
  refine Subset.antisymm (fun y hy => hsu ⟨connectedComponentIn_subset _ _ hy, ?_⟩)
    (hA.subset_connectedComponentIn hx hAs)
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hu hv huv
    ((connectedComponentIn_subset _ _).trans hs) ⟨x, mem_connectedComponentIn (hAs hx), hxu⟩ hy

/-- `mob` is continuous away from `1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem continuousOn_mob : ContinuousOn mob {z | z ≠ 1} :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hz => sub_ne_zero.2 (Ne.symm hz)

/-- `mobInv` is continuous away from `-1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem continuousOn_mobInv : ContinuousOn mobInv {w | w ≠ -1} :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hw h => hw (eq_neg_of_add_eq_zero_left h)

/-- A set with a preconnected image under a map with a continuous left inverse is preconnected.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem isPreconnected_of_leftInvOn {A : Set ℂ} {φ ψ : ℂ → ℂ} (hL : IsPreconnected (φ '' A))
    (hψ : ContinuousOn ψ (φ '' A)) (h : ∀ z ∈ A, ψ (φ z) = z) : IsPreconnected A := by
  have e : ψ '' (φ '' A) = A := by rw [image_image]; exact (image_congr h).trans (image_id' _)
  rw [← e]; exact hL.image _ hψ

/-- A horizontal line `Im w = r` is preconnected.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem isPreconnected_im_eq (r : ℝ) : IsPreconnected {w : ℂ | w.im = r} := by
  have e : {w : ℂ | w.im = r} = {w | w.im ≤ r} ∩ {w | r ≤ w.im} := by
    ext; simp [le_antisymm_iff]
  rw [e]; exact ((convex_halfSpace_im_le r).inter (convex_halfSpace_im_ge r)).isPreconnected

/-- `φ` restricted to `s` is a proper map if `φ` is continuous on `s`, has a left inverse continuous
on `φ '' s`, and `φ '' s` is closed: it is then a closed embedding.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem isProperMap_domRestrict {s : Set ℂ} {φ ψ : ℂ → ℂ} (hφ : ContinuousOn φ s)
    (hψ : ContinuousOn ψ (φ '' s)) (h : ∀ z ∈ s, ψ (φ z) = z) (hc : IsClosed (φ '' s)) :
    IsProperMap (s.domRestrict φ) :=
  (IsClosedEmbedding.mk (isEmbedding_domRestrict hφ hψ h)
    (by rw [range_domRestrict]; exact hc)).isProperMap

/-- `mob` takes the closed disc minus `1` into the closed right half-plane.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem re_mob_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) (h1 : z ≠ 1) : 0 ≤ (mob z).re := by
  have h := mob_re_mul z h1
  have hN := normSq_one_sub_pos h1
  have h2 : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  nlinarith

/-- `z² = 1 ↔ z = ±1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem sq_eq_one_iff' {z : ℂ} : z ^ 2 = 1 ↔ z = 1 ∨ z = -1 := by
  rw [sq, mul_self_eq_one_iff]

/-- `mob` takes the closed disc minus `±1` into the slit plane (the domain of `log`).
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem mob_mem_slitPlane {z : ℂ} (hz : ‖z‖ ≤ 1) (h1 : z ≠ 1) (h2 : z ≠ -1) :
    mob z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases (re_mob_nonneg hz h1).lt_or_eq with h | h
  · exact Or.inl h
  · refine Or.inr fun him => mob_ne_zero h1 h2 (Complex.ext ?_ ?_) <;> simp [← h, him]

/-- A point of the circle other than `±1` is off the real line.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem im_ne_zero_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) (h2 : z ≠ -1) :
    z.im ≠ 0 := by
  intro h
  have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
  rw [e, Complex.norm_real, Real.norm_eq_abs] at hz
  rcases (abs_eq zero_le_one).1 hz with h' | h'
  · exact h1 (by rw [e, h']; simp)
  · exact h2 (by rw [e, h']; simp)

/-- `ψ = mobInv ∘ exp`, the left inverse of `log ∘ mob`, is continuous where `Re exp ≥ 0`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem continuousOn_psi :
    ContinuousOn (fun w => mobInv (Complex.exp w)) {w | 0 ≤ (Complex.exp w).re} :=
  continuousOn_mobInv.comp Complex.continuous_exp.continuousOn fun _ hw =>
    ne_neg_one_of_re_nonneg hw

/-- `mobInv ∘ exp ∘ log ∘ mob = id` away from `±1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem psi_phi {z : ℂ} (h1 : z ≠ 1) (h2 : z ≠ -1) :
    mobInv (Complex.exp (Complex.log (mob z))) = z := by
  rw [Complex.exp_log (mob_ne_zero h1 h2), mobInv_mob h1]

/-- `Re exp(log(mob z)) ≥ 0` on the closed disc minus `±1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem re_exp_phi_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) (h1 : z ≠ 1) (h2 : z ≠ -1) :
    0 ≤ (Complex.exp (Complex.log (mob z))).re := by
  rw [Complex.exp_log (mob_ne_zero h1 h2)]; exact re_mob_nonneg hz h1

/-- A point off the real line is not `1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem ne_one_of_im_ne {z : ℂ} (h : z.im ≠ 0) : z ≠ 1 := by rintro rfl; simp at h

/-- A point off the real line is not `-1`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem ne_neg_one_of_im_ne {z : ℂ} (h : z.im ≠ 0) : z ≠ -1 := by rintro rfl; simp at h

/-- `log ∘ mob` takes the upper half circle onto the line `Im w = π/2`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem image_arc_upper :
    (fun z => Complex.log (mob z)) '' {z : ℂ | ‖z‖ = 1 ∧ 0 < z.im} = {w | w.im = π / 2} := by
  ext w
  constructor
  · rintro ⟨z, ⟨hz, him⟩, rfl⟩
    have h1 := ne_one_of_im_ne him.ne'
    have h := mob_im_mul z h1
    have hN := normSq_one_sub_pos h1
    show (Complex.log (mob z)).im = π / 2
    rw [Complex.log_im, Complex.arg_eq_pi_div_two_iff]
    exact ⟨re_mob_eq_zero hz h1, by nlinarith⟩
  · intro (hw : w.im = π / 2)
    have hre : (Complex.exp w).re = 0 := by simp [Complex.exp_re, hw]
    have him : 0 < (Complex.exp w).im := by simp [Complex.exp_im, hw, Real.exp_pos]
    have hne := ne_neg_one_of_re_nonneg hre.ge
    have h := mobInv_im_mul _ hne
    have hN := normSq_add_one_pos hne
    refine ⟨mobInv (Complex.exp w), ⟨norm_mobInv_eq hre, by nlinarith⟩, ?_⟩
    show Complex.log (mob (mobInv (Complex.exp w))) = w
    rw [mob_mobInv hne, Complex.log_exp (by linarith [pi_pos]) (by linarith [pi_pos])]

/-- `log ∘ mob` takes the lower half circle onto the line `Im w = -π/2`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem image_arc_lower :
    (fun z => Complex.log (mob z)) '' {z : ℂ | ‖z‖ = 1 ∧ z.im < 0} = {w | w.im = -(π / 2)} := by
  ext w
  constructor
  · rintro ⟨z, ⟨hz, him⟩, rfl⟩
    have h1 := ne_one_of_im_ne him.ne
    have h := mob_im_mul z h1
    have hN := normSq_one_sub_pos h1
    show (Complex.log (mob z)).im = -(π / 2)
    rw [Complex.log_im, Complex.arg_eq_neg_pi_div_two_iff]
    exact ⟨re_mob_eq_zero hz h1, by nlinarith⟩
  · intro (hw : w.im = -(π / 2))
    have hre : (Complex.exp w).re = 0 := by simp [Complex.exp_re, hw]
    have him : (Complex.exp w).im < 0 := by simp [Complex.exp_im, hw, Real.exp_pos]
    have hne := ne_neg_one_of_re_nonneg hre.ge
    have h := mobInv_im_mul _ hne
    have hN := normSq_add_one_pos hne
    refine ⟨mobInv (Complex.exp w), ⟨norm_mobInv_eq hre, by nlinarith⟩, ?_⟩
    show Complex.log (mob (mobInv (Complex.exp w))) = w
    rw [mob_mobInv hne, Complex.log_exp (by linarith [pi_pos]) (by linarith [pi_pos])]

/-- One side of the strip bigon: the arc `A ∋ z` of the circle is the component of `z`, and
`log ∘ mob` embeds it onto the line `L`, the component of `C` it meets.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem bigon_side {C A L u v : Set ℂ} {z : ℂ} (hz : z ∈ A)
    (hA : A ⊆ Metric.sphere 0 1 \ {z | z ^ 2 = 1}) (hu : IsOpen u) (hv : IsOpen v)
    (huv : Disjoint u v) (hs : Metric.sphere 0 1 \ {z | z ^ 2 = 1} ⊆ u ∪ v)
    (hsu : (Metric.sphere 0 1 \ {z | z ^ 2 = 1}) ∩ u ⊆ A) (hzu : z ∈ u)
    (himg : (fun z => Complex.log (mob z)) '' A = L)
    (hL : IsPreconnected L) (hLC : connectedComponentIn C (Complex.log (mob z)) = L) :
    IsEmbedding ((connectedComponentIn (Metric.sphere 0 1 \ {z | z ^ 2 = 1}) z).domRestrict
        fun z => Complex.log (mob z)) ∧
      (fun z => Complex.log (mob z)) ''
        connectedComponentIn (Metric.sphere 0 1 \ {z | z ^ 2 = 1}) z =
        connectedComponentIn C (Complex.log (mob z)) := by
  have hA' : ∀ z ∈ A, ‖z‖ ≤ 1 ∧ z ≠ 1 ∧ z ≠ -1 := fun z hz => by
    obtain ⟨h₁, h₂⟩ := hA hz
    rw [mem_ofPred_eq, sq_eq_one_iff', not_or] at h₂
    exact ⟨(mem_sphere_zero_iff_norm.1 h₁).le, h₂⟩
  have hφ : ContinuousOn (fun z => Complex.log (mob z)) A :=
    (continuousOn_mob.mono fun z hz => (hA' z hz).2.1).clog fun z hz =>
      mob_mem_slitPlane (hA' z hz).1 (hA' z hz).2.1 (hA' z hz).2.2
  have hψ : ContinuousOn (fun w => mobInv (Complex.exp w)) ((fun z => Complex.log (mob z)) '' A) :=
    continuousOn_psi.mono fun _ ⟨z, hz, e⟩ => e ▸ re_exp_phi_nonneg (hA' z hz).1 (hA' z hz).2.1
      (hA' z hz).2.2
  have hinv : ∀ z ∈ A, mobInv (Complex.exp (Complex.log (mob z))) = z := fun z hz =>
    psi_phi (hA' z hz).2.1 (hA' z hz).2.2
  have hcomp : connectedComponentIn (Metric.sphere 0 1 \ {z | z ^ 2 = 1}) z = A :=
    connectedComponentIn_eq_of (isPreconnected_of_leftInvOn (himg ▸ hL) hψ hinv) hz hA hu hv
      huv hs hsu hzu
  rw [hcomp, hLC, himg]
  exact ⟨isEmbedding_domRestrict hφ hψ hinv, rfl⟩

/-- `log ∘ mob` takes the closed disc minus `±1` onto the closed strip `|Im w| ≤ π/2`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem image_logMob_closedBall :
    (fun z => Complex.log (mob z)) '' (Metric.closedBall (0 : ℂ) 1 \ {z | z ^ 2 = 1}) =
      {w | -(π / 2) ≤ w.im ∧ w.im ≤ π / 2} := by
  have hpi := pi_pos
  ext w
  constructor
  · rintro ⟨z, ⟨hz, h2⟩, rfl⟩
    rw [mem_ofPred_eq, sq_eq_one_iff', not_or] at h2
    have h := Complex.abs_arg_le_pi_div_two_iff.2
      (re_mob_nonneg (mem_closedBall_zero_iff.1 hz) h2.1)
    show -(π / 2) ≤ (Complex.log (mob z)).im ∧ (Complex.log (mob z)).im ≤ π / 2
    rw [Complex.log_im]; exact abs_le.1 h
  · rintro ⟨h₁, h₂⟩
    have hre : 0 ≤ (Complex.exp w).re := by
      rw [Complex.exp_re]
      exact mul_nonneg (Real.exp_pos _).le (cos_nonneg_of_mem_Icc ⟨h₁, h₂⟩)
    have hne := ne_neg_one_of_re_nonneg hre
    refine ⟨mobInv (Complex.exp w), ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩, ?_⟩
    · rcases hre.lt_or_eq with h | h
      · exact (norm_mobInv_lt h).le
      · exact (norm_mobInv_eq h.symm).le
    · rw [mem_ofPred_eq, sq_eq_one_iff', not_or]
      refine ⟨mobInv_ne_one hne, fun h => Complex.exp_ne_zero w ?_⟩
      have h' : Complex.exp w + 1 ≠ 0 := fun h0 => hne (eq_neg_of_add_eq_zero_left h0)
      rw [mobInv, div_eq_iff h'] at h
      linear_combination h / 2
    · show Complex.log (mob (mobInv (Complex.exp w))) = w
      rw [mob_mobInv hne, Complex.log_exp (by linarith) (by linarith)]

/-- The stray point `3i`, above both lines.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
def stray : ℂ := ⟨0, 3⟩

/-- The lines-and-point set `C`: the two lines `Im w = ±π/2` together with the stray point `3i`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
def linesAndPoint : Set ℂ := {w | w.im = π / 2 ∨ w.im = -(π / 2)} ∪ {stray}

/-- The strip `|Im w| < π/2` is a bigon of the two lines with the stray point `3i`: the point lies
in `C` but off the closed strip, so it meets no side.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem isComplementaryBigon_linesAndPoint :
    IsComplementaryBigon linesAndPoint {w | -(π / 2) < w.im ∧ w.im < π / 2} := by
  have hpi := pi_pos
  have hpi4 := pi_le_four
  have hstray : stray.im = 3 := rfl
  have hstrip : IsPreconnected {w : ℂ | -(π / 2) < w.im ∧ w.im < π / 2} :=
    ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)).isPreconnected
  have hD : ∀ z ∈ Metric.closedBall (0 : ℂ) 1 \ {z | z ^ 2 = 1}, ‖z‖ ≤ 1 ∧ z ≠ 1 ∧ z ≠ -1 :=
    fun z hz => by
      obtain ⟨h₁, h₂⟩ := hz
      rw [mem_ofPred_eq, sq_eq_one_iff', not_or] at h₂
      exact ⟨mem_closedBall_zero_iff.1 h₁, h₂⟩
  have hnm : ∀ w : ℂ, -(π / 2) < w.im → w.im < π / 2 → w ∉ linesAndPoint := by
    rintro w h₁ h₂ ((h | h) | h)
    · rw [show w.im = π / 2 from h] at h₂; linarith
    · rw [show w.im = -(π / 2) from h] at h₁; linarith
    · rw [mem_singleton_iff.1 h, hstray] at h₂; linarith
  refine ⟨⟨0, hnm 0 (by simp; linarith) (by simp; linarith), ?_⟩,
    fun z => Complex.log (mob z), ?_, ?_, ?_, ?_, fun z hz => ?_⟩
  · refine (connectedComponentIn_eq_of (u := {w : ℂ | -(π / 2) < w.im ∧ w.im < π / 2})
      (v := {w : ℂ | π / 2 < w.im} ∪ {w | w.im < -(π / 2)}) hstrip (by simp; linarith)
      (fun w hw => hnm w hw.1 hw.2)
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
      ((isOpen_lt continuous_const Complex.continuous_im).union
        (isOpen_lt Complex.continuous_im continuous_const))
      ?_ ?_ (fun w hw => hw.2) (by simp; linarith)).symm
    · refine disjoint_left.2 fun w ⟨h₁, h₂⟩ h => ?_
      rcases h with (h : π / 2 < w.im) | (h : w.im < -(π / 2)) <;> linarith
    · intro w hw
      have hw' : ¬ (w.im = π / 2 ∨ w.im = -(π / 2)) := fun h => hw (Or.inl h)
      simp only [not_or] at hw'
      rcases lt_or_gt_of_ne hw'.1 with h | h
      · rcases lt_or_gt_of_ne hw'.2 with h' | h'
        · exact Or.inr (Or.inr h')
        · exact Or.inl ⟨h', h⟩
      · exact Or.inr (Or.inl h)
  · exact (continuousOn_mob.mono fun z hz => (hD z hz).2.1).clog fun z hz =>
      mob_mem_slitPlane (hD z hz).1 (hD z hz).2.1 (hD z hz).2.2
  · refine isProperMap_domRestrict ((continuousOn_mob.mono fun z hz => (hD z hz).2.1).clog
      fun z hz => mob_mem_slitPlane (hD z hz).1 (hD z hz).2.1 (hD z hz).2.2)
      (continuousOn_psi.mono fun _ ⟨z, hz, e⟩ => e ▸ re_exp_phi_nonneg (hD z hz).1 (hD z hz).2.1
        (hD z hz).2.2) (fun z hz => psi_phi (hD z hz).2.1 (hD z hz).2.2) ?_
    rw [image_logMob_closedBall]
    exact (isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const)
  · have hB : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z‖ ≤ 1 ∧ z ≠ 1 ∧ z ≠ -1 := fun z hz => by
      have h := mem_ball_zero_iff.1 hz
      refine ⟨h.le, ne_one_of_norm_lt h, ?_⟩
      rintro rfl; simp at h
    refine isEmbedding_domRestrict ((continuousOn_mob.mono fun z hz => (hB z hz).2.1).clog
      fun z hz => mob_mem_slitPlane (hB z hz).1 (hB z hz).2.1 (hB z hz).2.2)
      (continuousOn_psi.mono fun _ ⟨z, hz, e⟩ => e ▸ re_exp_phi_nonneg (hB z hz).1 (hB z hz).2.1
        (hB z hz).2.2) fun z hz => psi_phi (hB z hz).2.1 (hB z hz).2.2
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2
        (Or.inl (re_mob_pos (mem_ball_zero_iff.1 hz))))
      show -(π / 2) < (Complex.log (mob z)).im ∧ (Complex.log (mob z)).im < π / 2
      rw [Complex.log_im]; exact h
    · rintro ⟨h₁, h₂⟩
      have hre : 0 < (Complex.exp w).re := by
        rw [Complex.exp_re]; exact mul_pos (Real.exp_pos _) (cos_pos_of_mem_Ioo ⟨h₁, h₂⟩)
      refine ⟨mobInv (Complex.exp w), mem_ball_zero_iff.2 (norm_mobInv_lt hre), ?_⟩
      show Complex.log (mob (mobInv (Complex.exp w))) = w
      rw [mob_mobInv (ne_neg_one_of_re_nonneg hre.le),
        Complex.log_exp (by linarith) (by linarith)]
  · have hzn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz.1
    have h₂ := hz.2
    rw [mem_ofPred_eq, sq_eq_one_iff', not_or] at h₂
    have him := im_ne_zero_of_norm_eq_one hzn h₂.1 h₂.2
    have hsub : ∀ y : ℂ, ‖y‖ = 1 → y.im ≠ 0 → y ∈ Metric.sphere 0 1 \ {z | z ^ 2 = 1} := by
      intro y hy hpy
      refine ⟨mem_sphere_zero_iff_norm.2 hy, ?_⟩
      rw [mem_ofPred_eq, sq_eq_one_iff', not_or]
      exact ⟨ne_one_of_im_ne hpy, ne_neg_one_of_im_ne hpy⟩
    have hcover : Metric.sphere (0 : ℂ) 1 \ {z | z ^ 2 = 1} ⊆
        {z | 0 < z.im} ∪ {z | z.im < 0} := fun y ⟨hy, hy₂⟩ => by
      rw [mem_ofPred_eq, sq_eq_one_iff', not_or] at hy₂
      exact (lt_or_gt_of_ne (im_ne_zero_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hy)
        hy₂.1 hy₂.2)).symm
    have huo : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hlo : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
    have hdisj : Disjoint {z : ℂ | 0 < z.im} {z | z.im < 0} :=
      disjoint_left.2 fun y (h₁ : 0 < y.im) (h₂ : y.im < 0) => lt_asymm h₁ h₂
    rcases lt_or_gt_of_ne him with h | h
    · have hzA : z ∈ {z : ℂ | ‖z‖ = 1 ∧ z.im < 0} := ⟨hzn, h⟩
      have hφz : Complex.log (mob z) ∈ {w : ℂ | w.im = -(π / 2)} :=
        image_arc_lower ▸ mem_image_of_mem _ hzA
      refine bigon_side hzA (fun y hy => hsub y hy.1 hy.2.ne) hlo huo hdisj.symm
        (hcover.trans (union_comm _ _).le)
        (fun y ⟨hy, hy'⟩ => ⟨mem_sphere_zero_iff_norm.1 hy.1, hy'⟩)
        h image_arc_lower (isPreconnected_im_eq _) ?_
      refine connectedComponentIn_eq_of (isPreconnected_im_eq _) hφz
        (fun w hw => Or.inl (Or.inr hw)) hlo huo hdisj.symm ?_ ?_ (show _ < (0 : ℝ) from ?_)
      · rintro w ((h₁ | h₁) | h₁)
        · exact Or.inr (show 0 < w.im by rw [show w.im = π / 2 from h₁]; linarith)
        · exact Or.inl (show w.im < 0 by rw [show w.im = -(π / 2) from h₁]; linarith)
        · exact Or.inr (show 0 < w.im by rw [mem_singleton_iff.1 h₁, hstray]; norm_num)
      · rintro w ⟨(h₁ | h₁) | h₁, (h₂ : w.im < 0)⟩
        · rw [show w.im = π / 2 from h₁] at h₂; linarith
        · exact h₁
        · rw [mem_singleton_iff.1 h₁, hstray] at h₂; norm_num at h₂
      · rw [show (Complex.log (mob z)).im = -(π / 2) from hφz]; linarith
    · have hzA : z ∈ {z : ℂ | ‖z‖ = 1 ∧ 0 < z.im} := ⟨hzn, h⟩
      have hφz : Complex.log (mob z) ∈ {w : ℂ | w.im = π / 2} :=
        image_arc_upper ▸ mem_image_of_mem _ hzA
      refine bigon_side hzA (fun y hy => hsub y hy.1 hy.2.ne') huo hlo hdisj hcover
        (fun y ⟨hy, hy'⟩ => ⟨mem_sphere_zero_iff_norm.1 hy.1, hy'⟩) h image_arc_upper
        (isPreconnected_im_eq _) ?_
      refine connectedComponentIn_eq_of (u := {w : ℂ | 0 < w.im ∧ w.im < 5 / 2})
        (v := {w : ℂ | w.im < 0} ∪ {w | 5 / 2 < w.im}) (isPreconnected_im_eq _) hφz
        (fun w hw => Or.inl (Or.inl hw))
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const))
        ((isOpen_lt Complex.continuous_im continuous_const).union
          (isOpen_lt continuous_const Complex.continuous_im)) ?_ ?_ ?_ ?_
      · refine disjoint_left.2 fun w ⟨h₁, h₂⟩ h => ?_
        rcases h with (h : w.im < 0) | (h : 5 / 2 < w.im) <;> linarith
      · rintro w ((h₁ | h₁) | h₁)
        · exact Or.inl (show 0 < w.im ∧ w.im < 5 / 2 by
            rw [show w.im = π / 2 from h₁]; constructor <;> linarith)
        · exact Or.inr (Or.inl (show w.im < 0 by rw [show w.im = -(π / 2) from h₁]; linarith))
        · exact Or.inr (Or.inr (show 5 / 2 < w.im by
            rw [mem_singleton_iff.1 h₁, hstray]; norm_num))
      · rintro w ⟨(h₁ | h₁) | h₁, (h₂ : 0 < w.im ∧ w.im < 5 / 2)⟩
        · exact h₁
        · rw [show w.im = -(π / 2) from h₁] at h₂; linarith [h₂.1]
        · rw [mem_singleton_iff.1 h₁, hstray] at h₂; norm_num at h₂
      · show 0 < (Complex.log (mob z)).im ∧ (Complex.log (mob z)).im < 5 / 2
        rw [show (Complex.log (mob z)).im = π / 2 from hφz]; constructor <;> linarith

/-- The component of `3i` in `C` is the point `{3i}`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem connectedComponentIn_linesAndPoint_stray :
    connectedComponentIn linesAndPoint stray = {stray} := by
  have hpi := pi_pos
  have hpi4 := pi_le_four
  have hstray : stray.im = 3 := rfl
  refine connectedComponentIn_eq_of (u := {w : ℂ | 5 / 2 < w.im})
    (v := {w : ℂ | w.im < 5 / 2}) isPreconnected_singleton rfl
    (singleton_subset_iff.2 (Or.inr rfl)) (isOpen_lt continuous_const Complex.continuous_im)
    (isOpen_lt Complex.continuous_im continuous_const)
    (disjoint_left.2 fun w (h₁ : 5 / 2 < w.im) (h₂ : w.im < 5 / 2) => lt_asymm h₁ h₂) ?_ ?_ ?_
  · rintro w ((h | h) | h)
    · right; show w.im < 5 / 2; rw [show w.im = π / 2 from h]; linarith
    · right; show w.im < 5 / 2; rw [show w.im = -(π / 2) from h]; linarith
    · left; show 5 / 2 < w.im; rw [mem_singleton_iff.1 h, hstray]; norm_num
  · rintro w ⟨(h | h) | h, (hu : 5 / 2 < w.im)⟩
    · rw [show w.im = π / 2 from h] at hu; linarith
    · rw [show w.im = -(π / 2) from h] at hu; linarith
    · exact h
  · show 5 / 2 < stray.im
    rw [hstray]; norm_num

/-- `C` is no system of lines: its component `{3i}` is not homeomorphic to `ℝ`.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem linesAndPoint_not_lines :
    ¬ ∀ x ∈ linesAndPoint, Nonempty (connectedComponentIn linesAndPoint x ≃ₜ ℝ) := by
  intro h
  obtain ⟨e⟩ := h stray (Or.inr rfl)
  have key : ∀ y ∈ connectedComponentIn linesAndPoint stray, y = stray := by
    rw [connectedComponentIn_linesAndPoint_stray]
    exact fun y hy => hy
  exact zero_ne_one (e.symm.injective
    (Subtype.ext ((key _ (e.symm 0).2).trans (key _ (e.symm 1).2).symm)))

/-- The witness together: the strip is a bigon of `C`, as an ideal polygon with two boundary
punctures, and `C` is no system of lines.
See more: abdiel-frohman-frobenius, p. 17, prose.
Catalogue: qt-def-bigon. -/
theorem isComplementaryBigon_outside_range :
    IsComplementaryBigon linesAndPoint {w | -(π / 2) < w.im ∧ w.im < π / 2} ∧
      IsComplementaryIdealPolygon linesAndPoint {w | -(π / 2) < w.im ∧ w.im < π / 2} 2 ∧
      ¬ ∀ x ∈ linesAndPoint, Nonempty (connectedComponentIn linesAndPoint x ≃ₜ ℝ) :=
  ⟨isComplementaryBigon_linesAndPoint, isComplementaryBigon_linesAndPoint,
    linesAndPoint_not_lines⟩

end BigonWidening
