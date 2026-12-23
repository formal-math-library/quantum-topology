/-
Points of the pages of the open book of the torus knot of type (4, 3).
-/
import Canon.Lemmas.Manifold3.UnknotSurgery
import Canon.Skein.DAHADeformation.Proofs.ConjectureProofs.TorusKnot.Skeins
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The pages through the torus knot

Points of the sphere with both coordinates non-zero are written `(√(1-r) u e³, √r u e⁴)` with
`|u| = |e| = 1` and `0 < r < 1`.  The phase `e` of `w z̄` is the page, and `(u, r)` is a point of an
annulus, in which the knot is the point `u = 1`, `r = 1/2`.  The annulus is the unit disc without
its centre, the weight of radius `ρ` being `r = ρ / (4 - 3ρ)`, so that the knot is at `4/5`; the
Möbius map `discRatio` carries the disc of radius `4` onto it, with `-2 ↦ 0` and `2 ↦ 4/5`.

## Main definitions and results

* `ConjectureProofs.DAHA.bookVec`, `ConjectureProofs.DAHA.bookInv`.
* `ConjectureProofs.DAHA.mem_carrier_knot43_iff`: the equations of the knot.
* `ConjectureProofs.DAHA.bookInv_bookVec`, `ConjectureProofs.DAHA.bookVec_bookInv`.
-/

open Set Function Metric Knot.SphereTube Manifold3.UnknotSurgery
open scoped Real ComplexConjugate ContDiff

noncomputable section

namespace ConjectureProofs.DAHA

/-- The coordinates of the knot. -/
theorem coord_knot43 (t : ℝ) :
    zCoord (knot43 0 t : EuclideanSpace ℝ (Fin 4)) =
        ((√2)⁻¹ : ℝ) * Complex.exp ((t : ℂ) * Complex.I) ^ 3 ∧
      wCoord (knot43 0 t : EuclideanSpace ℝ (Fin 4)) =
        ((√2)⁻¹ : ℝ) * Complex.exp ((t : ℂ) * Complex.I) ^ 4 := by
  rw [knot43, Knot.SphereTube.torusKnot_apply_eq_tube]
  show zCoord (tubeFun 0 _) = _ ∧ wCoord (tubeFun 0 _) = _
  rw [zCoord_tubeFun, wCoord_tubeFun, twist_zero, rho, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  simp only [Complex.norm_exp_ofReal_mul_I]
  norm_num
  constructor <;> ring_nf

/-- The knot is `|z| = |w|`, `(z / |z|)⁴ = (w / |w|)³`. -/
theorem mem_carrier_knot43_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ knot43.carrier ↔
      ‖zCoord (x : EuclideanSpace ℝ (Fin 4))‖ = ‖wCoord (x : EuclideanSpace ℝ (Fin 4))‖ ∧
        phase (zCoord (x : EuclideanSpace ℝ (Fin 4))) ^ 4 =
          phase (wCoord (x : EuclideanSpace ℝ (Fin 4))) ^ 3 := by
  have hs : (0 : ℝ) < (√2)⁻¹ := by positivity
  have hk := coord_knot43
  rw [Knot.Link.carrier_eq_range]
  constructor
  · rintro ⟨t, rfl⟩
    rw [(hk t).1, (hk t).2, phase_real_mul hs, phase_real_mul hs]
    simp only [norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, phase, one_pow,
      Complex.ofReal_one, div_one, true_and]
    ring
  · rintro ⟨hn, hp⟩
    set z := zCoord (x : EuclideanSpace ℝ (Fin 4))
    set w := wCoord (x : EuclideanSpace ℝ (Fin 4))
    have h1 := norm_sq_coords x
    have hz : ‖z‖ = (√2)⁻¹ := by
      rw [← Real.sqrt_inv, eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _)]
      rw [← hn] at h1
      linarith
    have hw : ‖w‖ = (√2)⁻¹ := hn ▸ hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (hz ▸ hs.ne')
    have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (hw ▸ hs.ne')
    have ha := phase_ne_zero hz0
    have hb := phase_ne_zero hw0
    -- the parameter is the quotient of the phases
    obtain ⟨t, ht⟩ : ∃ t : ℝ, Complex.exp ((t : ℂ) * Complex.I) = phase w / phase z :=
      (Complex.norm_eq_one_iff _).1 (by rw [norm_div, norm_phase hz0, norm_phase hw0, div_one])
    have e3 : (phase w / phase z) ^ 3 = phase z := by
      rw [div_pow, ← hp]; field_simp
    have e4 : (phase w / phase z) ^ 4 = phase w := by
      rw [pow_succ, e3, mul_div_cancel₀ _ ha]
    refine ⟨t, Subtype.ext ?_⟩
    rw [← ofCoords_zCoord_wCoord (knot43 0 t : EuclideanSpace ℝ (Fin 4)), (hk t).1, (hk t).2, ht,
      e3, e4, ← hz]
    rw [← hn] at hw
    conv_rhs => rw [← ofCoords_zCoord_wCoord (x : EuclideanSpace ℝ (Fin 4))]
    congr 1
    · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz0))
    · rw [hn]
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw0))

/-- The Möbius map of the disc of radius `4` onto the unit disc with `-2 ↦ 0`, `2 ↦ 4/5`. -/
def discRatio (z : ℂ) : ℂ := (2 * z + 4) / (z + 8)

/-- The inverse of `discRatio`. -/
def discRatioInv (v : ℂ) : ℂ := (8 * v - 4) / (2 - v)

/-- The pole of `discRatio` lies outside the disc of radius `4`. -/
theorem add_eight_ne_zero {z : ℂ} (hz : ‖z‖ < 4) : z + 8 ≠ 0 := fun h => by
  rw [eq_neg_of_add_eq_zero_left h, norm_neg] at hz
  norm_num at hz

/-- The pole of the inverse lies outside the unit disc. -/
theorem two_sub_ne_zero {v : ℂ} (hv : ‖v‖ < 1) : 2 - v ≠ 0 := fun h => by
  rw [← sub_eq_zero.1 h] at hv
  norm_num at hv

/-- The disc of radius `4` goes into the unit disc. -/
theorem norm_discRatio_lt {z : ℂ} (hz : ‖z‖ < 4) : ‖discRatio z‖ < 1 := by
  rw [discRatio, norm_div, div_lt_one (norm_pos_iff.2 (add_eight_ne_zero hz)),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  have h : z.re ^ 2 + z.im ^ 2 < 16 := by
    have h2 : ‖z‖ ^ 2 < 4 ^ 2 := pow_lt_pow_left₀ hz (norm_nonneg _) two_ne_zero
    rw [Complex.sq_norm, Complex.normSq_apply] at h2
    linarith
  simp [Complex.normSq_apply]
  nlinarith

/-- The inverse undoes `discRatio`. -/
theorem discRatioInv_discRatio {z : ℂ} (hz : ‖z‖ < 4) : discRatioInv (discRatio z) = z := by
  have h := add_eight_ne_zero hz
  have h2 := two_sub_ne_zero (norm_discRatio_lt hz)
  rw [discRatioInv, div_eq_iff h2, discRatio]
  field_simp
  ring

/-- The inverse carries the unit disc into the disc of radius `4`. -/
theorem norm_discRatioInv_lt {v : ℂ} (hv : ‖v‖ < 1) : ‖discRatioInv v‖ < 4 := by
  rw [discRatioInv, norm_div, div_lt_iff₀ (norm_pos_iff.2 (two_sub_ne_zero hv)),
    ← sq_lt_sq₀ (norm_nonneg _) (by positivity), mul_pow, Complex.sq_norm, Complex.sq_norm]
  have h : v.re ^ 2 + v.im ^ 2 < 1 := by
    have h2 : ‖v‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hv (norm_nonneg _) two_ne_zero
    rw [Complex.sq_norm, Complex.normSq_apply] at h2
    linarith
  simp [Complex.normSq_apply]
  nlinarith

/-- `discRatio` undoes its inverse. -/
theorem discRatio_discRatioInv {v : ℂ} (hv : ‖v‖ < 1) : discRatio (discRatioInv v) = v := by
  have h := add_eight_ne_zero (norm_discRatioInv_lt hv)
  rw [discRatio, div_eq_iff h, discRatioInv]
  have := two_sub_ne_zero hv
  field_simp
  ring

/-- The weight of the radius `ρ` of the annulus. -/
def bookWeight (ρ : ℝ) : ℝ := ρ / (4 - 3 * ρ)

/-- The weight of a radius in `(0, 1)` is in `(0, 1)`. -/
theorem bookWeight_mem {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    0 < bookWeight ρ ∧ bookWeight ρ < 1 :=
  ⟨div_pos h0 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- The phase `e^{iη}`. -/
def page (η : ℝ) : ℂ := Complex.exp ((η : ℂ) * Complex.I)

/-- A phase has modulus one. -/
theorem norm_page (η : ℝ) : ‖page η‖ = 1 := Complex.norm_exp_ofReal_mul_I η

/-- The point of the page `η` over the point `v` of the punctured unit disc. -/
def bookVec (v : ℂ) (η : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  ofCoords ((√(1 - bookWeight ‖v‖) : ℂ) * (phase v * page η ^ 3))
    ((√(bookWeight ‖v‖) : ℂ) * (phase v * page η ^ 4))

/-- The point of the annulus and the tangent of half the page of a point of the sphere. -/
def bookInv (y : EuclideanSpace ℝ (Fin 4)) : ℂ × ℝ :=
  (discRatioInv (((4 * ‖wCoord y‖ ^ 2 / (1 + 3 * ‖wCoord y‖ ^ 2) : ℝ) : ℂ) *
      (phase (zCoord y) ^ 4 * conj (phase (wCoord y)) ^ 3)),
    Real.tan ((Complex.log (wCoord y * conj (zCoord y))).im / 2))

variable {v : ℂ}

/-- The points of the pages lie on the sphere. -/
theorem bookVec_mem_sphere (h0 : v ≠ 0) (h1 : ‖v‖ < 1) (η : ℝ) :
    bookVec v η ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  obtain ⟨ha, hb⟩ := bookWeight_mem (norm_pos_iff.2 h0) h1
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    Manifold3.UnknotSurgery.norm_sq_eq, bookVec, zCoord_ofCoords, wCoord_ofCoords]
  simp [norm_phase h0, norm_page, Real.sq_sqrt ha.le, Real.sq_sqrt (sub_pos.2 hb).le]

/-- The phase of a page read from a point of it. -/
theorem wCoord_mul_conj_bookVec (h0 : v ≠ 0) (η : ℝ) :
    wCoord (bookVec v η) * conj (zCoord (bookVec v η)) =
      ((√(bookWeight ‖v‖) * √(1 - bookWeight ‖v‖) : ℝ) : ℂ) * page η := by
  have hu : phase v * conj (phase v) = 1 := by
    rw [Complex.mul_conj', norm_phase h0]; norm_num
  have he : page η * conj (page η) = 1 := by
    rw [Complex.mul_conj', norm_page]; norm_num
  rw [bookVec, zCoord_ofCoords, wCoord_ofCoords]
  simp only [map_mul, map_pow, Complex.conj_ofReal, Complex.ofReal_mul]
  linear_combination
    ((√(bookWeight ‖v‖) : ℂ) * (√(1 - bookWeight ‖v‖) : ℂ) * page η ^ 4 * conj (page η) ^ 3) * hu +
    ((√(bookWeight ‖v‖) : ℂ) * (√(1 - bookWeight ‖v‖) : ℂ) * page η *
      (page η ^ 2 * conj (page η) ^ 2 + page η * conj (page η) + 1)) * he

/-- The pages `-π < η < π` lie in the slit plane. -/
theorem bookVec_mem_slit (h0 : v ≠ 0) (h1 : ‖v‖ < 1) {η : ℝ} (hη : η ∈ Ioo (-π) π) :
    wCoord (bookVec v η) * conj (zCoord (bookVec v η)) ∈ Complex.slitPlane ∧
      Complex.arg (wCoord (bookVec v η) * conj (zCoord (bookVec v η))) = η := by
  obtain ⟨ha, hb⟩ := bookWeight_mem (norm_pos_iff.2 h0) h1
  have hc : 0 < √(bookWeight ‖v‖) * √(1 - bookWeight ‖v‖) :=
    mul_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 (sub_pos.2 hb))
  rw [wCoord_mul_conj_bookVec h0]
  have harg : Complex.arg (((√(bookWeight ‖v‖) * √(1 - bookWeight ‖v‖) : ℝ) : ℂ) * page η) = η := by
    rw [Complex.arg_real_mul _ hc, page, Complex.arg_exp_mul_I,
      toIocMod_eq_self Real.two_pi_pos |>.2 ⟨hη.1, by linarith [hη.2]⟩]
  refine ⟨Complex.mem_slitPlane_iff_arg.2 ⟨by rw [harg]; exact hη.2.ne, ?_⟩, harg⟩
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') (Complex.exp_ne_zero _)

/-- A point of the pages is on the knot only over `4/5`. -/
theorem bookVec_mem_carrier_iff (h0 : v ≠ 0) (h1 : ‖v‖ < 1) (η : ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hx : (x : EuclideanSpace ℝ (Fin 4)) = bookVec v η) :
    x ∈ knot43.carrier ↔ v = 4 / 5 := by
  obtain ⟨ha, hb⟩ := bookWeight_mem (norm_pos_iff.2 h0) h1
  have hp : ∀ c : ℝ, 0 < c → ∀ k : ℕ,
      phase ((c : ℂ) * (phase v * page η ^ k)) = phase v * page η ^ k := fun c hc k => by
    rw [phase_real_mul hc]
    unfold phase
    rw [norm_mul, norm_pow, norm_page, one_pow, mul_one, ← phase, norm_phase h0]
    simp
  rw [mem_carrier_knot43_iff, hx, bookVec, zCoord_ofCoords, wCoord_ofCoords,
    hp _ (Real.sqrt_pos.2 (sub_pos.2 hb)), hp _ (Real.sqrt_pos.2 ha)]
  simp only [norm_mul, norm_pow, norm_phase h0, norm_page, Complex.norm_real, one_pow, mul_one,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [Real.sqrt_inj (sub_pos.2 hb).le ha.le]
  have hne : page η ^ 12 ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  constructor
  · rintro ⟨hr, hph⟩
    have hρ : ‖v‖ = 4 / 5 := by
      rw [bookWeight] at hr
      have h2 : ‖v‖ / (4 - 3 * ‖v‖) = 1 / 2 := by linarith
      rw [div_eq_iff (by linarith)] at h2
      linarith
    have hu : phase v = 1 :=
      mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 3 (phase_ne_zero h0)) hne)
        (show phase v * (phase v ^ 3 * page η ^ 12) = 1 * (phase v ^ 3 * page η ^ 12) by
          linear_combination hph)
    rw [phase, div_eq_one_iff_eq (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)), hρ] at hu
    rw [hu]
    norm_num
  · rintro rfl
    refine ⟨by norm_num [bookWeight], ?_⟩
    rw [show phase (4 / 5 : ℂ) = 1 by norm_num [phase]]
    ring

/-- The point of the annulus read from a point of a page. -/
theorem bookInv_bookVec_fst (h0 : v ≠ 0) (h1 : ‖v‖ < 1) (η : ℝ) :
    (bookInv (bookVec v η)).1 = discRatioInv v := by
  obtain ⟨ha, hb⟩ := bookWeight_mem (norm_pos_iff.2 h0) h1
  rw [bookInv, bookVec, zCoord_ofCoords, wCoord_ofCoords,
    phase_real_mul (Real.sqrt_pos.2 (sub_pos.2 hb)), phase_real_mul (Real.sqrt_pos.2 ha)]
  have hn : ‖phase v * page η ^ 3‖ = 1 ∧ ‖phase v * page η ^ 4‖ = 1 := by
    simp [norm_phase h0, norm_page]
  have hu : phase v * conj (phase v) = 1 := by
    rw [Complex.mul_conj', norm_phase h0]; norm_num
  have he : page η * conj (page η) = 1 := by
    rw [Complex.mul_conj', norm_page]; norm_num
  have e : phase (phase v * page η ^ 3) ^ 4 * conj (phase (phase v * page η ^ 4)) ^ 3 =
      phase v := by
    rw [show phase (phase v * page η ^ 3) = phase v * page η ^ 3 by
        unfold phase at hn ⊢; rw [hn.1]; simp,
      show phase (phase v * page η ^ 4) = phase v * page η ^ 4 by
        unfold phase at hn ⊢; rw [hn.2]; simp]
    calc (phase v * page η ^ 3) ^ 4 * conj (phase v * page η ^ 4) ^ 3
        = phase v * (phase v * conj (phase v)) ^ 3 * (page η * conj (page η)) ^ 12 := by
          simp only [map_mul, map_pow]; ring
      _ = phase v := by rw [hu, he]; ring
  have hr : ‖(√(bookWeight ‖v‖) : ℂ) * (phase v * page η ^ 4)‖ ^ 2 = bookWeight ‖v‖ := by
    rw [norm_mul, hn.2, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ha.le]
  show discRatioInv _ = discRatioInv v
  rw [e, hr]
  congr 1
  have hρ : 4 * bookWeight ‖v‖ / (1 + 3 * bookWeight ‖v‖) = ‖v‖ := by
    have hd : 4 - 3 * ‖v‖ ≠ 0 := by linarith
    rw [bookWeight, ← mul_div_assoc, ← mul_div_assoc, one_add_div hd,
      div_div_div_cancel_right₀ hd, sub_add_cancel, mul_div_cancel_left₀ _ four_ne_zero]
  rw [hρ, phase, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0))]

/-- The coordinates of a point of a page. -/
theorem bookInv_bookVec (h0 : v ≠ 0) (h1 : ‖v‖ < 1) {η : ℝ} (hη : η ∈ Ioo (-π) π) :
    bookInv (bookVec v η) = (discRatioInv v, Real.tan (η / 2)) := by
  refine Prod.ext (bookInv_bookVec_fst h0 h1 η) ?_
  rw [bookInv, Complex.log_im, (bookVec_mem_slit h0 h1 hη).2]

/-- A point off the knot whose `w z̄` lies in the slit plane is on a page. -/
theorem bookVec_bookInv (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hg : wCoord (x : EuclideanSpace ℝ (Fin 4)) * conj (zCoord (x : EuclideanSpace ℝ (Fin 4))) ∈
      Complex.slitPlane) (hx : x ∉ knot43.carrier) :
    ∃ v : ℂ, v ≠ 0 ∧ ‖v‖ < 1 ∧ v ≠ 4 / 5 ∧
      bookVec v (2 * Real.arctan (bookInv (x : EuclideanSpace ℝ (Fin 4))).2) = x := by
  set z := zCoord (x : EuclideanSpace ℝ (Fin 4))
  set w := wCoord (x : EuclideanSpace ℝ (Fin 4))
  have hzw := mul_ne_zero_iff.1 (Complex.slitPlane_ne_zero hg)
  have hw0 : w ≠ 0 := hzw.1
  have hz0 : z ≠ 0 := fun h => hzw.2 (by rw [h, map_zero])
  have h1 := norm_sq_coords x
  set r := ‖w‖ ^ 2 with hr_def
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by
    have : 0 < ‖z‖ ^ 2 := by positivity
    linarith
  set ρ := 4 * r / (1 + 3 * r)
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by rw [div_lt_one (by positivity)]; linarith
  set a := phase z
  set b := phase w
  set v : ℂ := (ρ : ℂ) * (a ^ 4 * conj b ^ 3) with hv_def
  have hab : ‖a ^ 4 * conj b ^ 3‖ = 1 := by
    simp [a, b, norm_phase hz0, norm_phase hw0]
  have hv : ‖v‖ = ρ := by rw [norm_mul, hab, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  have hpv : phase v = a ^ 4 * conj b ^ 3 := by
    rw [hv_def, phase_real_mul hρ0]
    unfold phase at hab ⊢
    rw [hab]
    simp
  have hwt : bookWeight ρ = r := by
    simp only [bookWeight, ρ]
    field_simp
    ring
  set g := w * conj z
  have harg : g.arg ∈ Ioo (-π) π :=
    ⟨Complex.neg_pi_lt_arg g, (Complex.arg_le_pi g).lt_of_ne (Complex.mem_slitPlane_iff_arg.1 hg).1⟩
  have he : 2 * Real.arctan (bookInv (x : EuclideanSpace ℝ (Fin 4))).2 = g.arg := by
    show 2 * Real.arctan (Real.tan ((Complex.log g).im / 2)) = _
    rw [Complex.log_im, Real.arctan_tan (by linarith [harg.1]) (by linarith [harg.2])]
    ring
  have hpage : page g.arg = b * conj a := by
    have h := Complex.norm_mul_exp_arg_mul_I g
    have hg' : ((‖g‖ : ℝ) : ℂ) = (‖w‖ : ℂ) * (‖z‖ : ℂ) := by
      rw [norm_mul, Complex.norm_conj, Complex.ofReal_mul]
    rw [page]
    refine mul_left_cancel₀ (hg' ▸ mul_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw0))
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz0)) : ((‖g‖ : ℝ) : ℂ) ≠ 0) (h.trans ?_)
    simp only [g, b, a, phase, map_div₀, Complex.conj_ofReal, hg']
    have := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw0)
    have := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz0)
    field_simp
  have ha : a * conj a = 1 := by rw [Complex.mul_conj', norm_phase hz0]; norm_num
  have hb : b * conj b = 1 := by rw [Complex.mul_conj', norm_phase hw0]; norm_num
  have hvec : bookVec v g.arg = x := by
    rw [bookVec, hv, hwt, hpv, hpage]
    conv_rhs => rw [← ofCoords_zCoord_wCoord (x : EuclideanSpace ℝ (Fin 4))]
    congr 1
    · rw [show √(1 - r) = ‖z‖ by rw [← h1]; simp [r, z],
        show a ^ 4 * conj b ^ 3 * (b * conj a) ^ 3 = a by
          calc _ = a * (a * conj a) ^ 3 * (b * conj b) ^ 3 := by ring
            _ = a := by rw [ha, hb]; ring]
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz0))
    · rw [show √r = ‖w‖ by simp [r],
        show a ^ 4 * conj b ^ 3 * (b * conj a) ^ 4 = b by
          calc _ = b * (a * conj a) ^ 4 * (b * conj b) ^ 3 := by ring
            _ = b := by rw [ha, hb]; ring]
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw0))
  refine ⟨v, norm_ne_zero_iff.1 (hv ▸ hρ0.ne'), hv ▸ hρ1, fun h45 => hx ?_, he ▸ hvec⟩
  exact (bookVec_mem_carrier_iff (norm_ne_zero_iff.1 (hv ▸ hρ0.ne')) (hv ▸ hρ1) _ x hvec.symm).2 h45

end ConjectureProofs.DAHA

end
