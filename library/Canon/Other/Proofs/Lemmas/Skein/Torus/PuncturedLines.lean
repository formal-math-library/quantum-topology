import Canon.Other.Proofs.Lemmas.Skein.CurveIsotopy
import Canon.Other.Proofs.Skein.Torus.Threaded

/-!
# Straight lines and round loops in the punctured torus

For a primitive slope `(p, q)` the map `z ↦ z₁ ^ q / z₂ ^ p` is constant on the lines of that slope
and tells them apart. A line of the slope avoids the puncture unless its value is that of the
puncture, so all such lines are isotopic in the punctured torus, and so are all small round loops
round the puncture. The classes of the lines, threaded, and the powers of the class of the loop
give the family that is a basis of the skein algebra of the punctured torus.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set

namespace Canon.Skein.Torus

variable {p q : ℤ}

/-- The map to the circle whose fibres are the lines of slope `(p, q)`, for `p`, `q` coprime. -/
def slopeMap (p q : ℤ) (z : Torus) : Circle := z.1 ^ q * (z.2 ^ p)⁻¹

/-- The value of the slope map at a point given by its angles. -/
lemma slopeMap_exp (p q : ℤ) (x y : ℝ) :
    slopeMap p q (Circle.exp x, Circle.exp y) = Circle.exp (q * x - p * y) := by
  simp only [slopeMap, ← Circle.exp_intCast_mul, ← Circle.exp_neg, ← Circle.exp_add, sub_eq_add_neg]

/-- The slope map is multiplicative. -/
lemma slopeMap_mul (p q : ℤ) (z w : Torus) :
    slopeMap p q (z * w) = slopeMap p q z * slopeMap p q w := by
  simp only [slopeMap, Prod.fst_mul, Prod.snd_mul, mul_zpow, mul_inv]
  exact mul_mul_mul_comm _ _ _ _

/-- The slope map is continuous. -/
lemma continuous_slopeMap (p q : ℤ) : Continuous (slopeMap p q) :=
  (continuous_fst.zpow q).mul (continuous_snd.zpow p).inv

/-- The slope map along a line of any slope. -/
lemma slopeMap_line (p q : ℤ) (a : Torus) (r s : ℤ) (t : ℝ) :
    slopeMap p q (line a r s t) =
      slopeMap p q a * Circle.exp (2 * π * (((q * r - p * s : ℤ) : ℝ) * t)) := by
  rw [show line a r s t = a * (Circle.exp (2 * π * r * t), Circle.exp (2 * π * s * t)) from rfl,
    slopeMap_mul, slopeMap_exp]
  push_cast
  ring_nf

/-- The points of a primitive line are a fibre of its slope map. -/
lemma range_curve_eq (a : Torus) (h : IsCoprime p q) :
    (curve a p q h).range = {z | slopeMap p q z = slopeMap p q a} := by
  ext z
  refine ⟨?_, fun hz => ?_⟩
  · rintro ⟨t, rfl⟩
    show slopeMap p q (line a p q t) = _
    rw [slopeMap_line, mul_comm q p, sub_self]
    simp
  · obtain ⟨u, v, huv⟩ := h
    obtain ⟨x, hx⟩ : ∃ x, Circle.exp x = z.1 * a.1⁻¹ := ⟨_, Circle.exp_arg _⟩
    obtain ⟨y, hy⟩ : ∃ y, Circle.exp y = z.2 * a.2⁻¹ := ⟨_, Circle.exp_arg _⟩
    have hzw : z = a * (Circle.exp x, Circle.exp y) := by
      rw [hx, hy]; exact Prod.ext (by simp) (by simp)
    have hm : Circle.exp (q * x - p * y) = 1 := by
      have e : slopeMap p q a * Circle.exp (q * x - p * y) = slopeMap p q a * 1 := by
        rw [← slopeMap_exp, ← slopeMap_mul, ← hzw, mul_one]; exact hz
      exact mul_left_cancel e
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 hm
    have huv' : (u : ℝ) * p + v * q = 1 := mod_cast huv
    refine ⟨(u * x + v * y) / (2 * π), ?_⟩
    have h2 : ∀ c : ℝ, 2 * π * c * ((u * x + v * y) / (2 * π)) = c * (u * x + v * y) := fun c => by
      field_simp
    show line a p q _ = z
    rw [hzw]
    refine Prod.ext ?_ ?_ <;>
      simp only [line, Prod.fst_mul, Prod.snd_mul, h2] <;>
      refine congrArg (_ * ·) (Circle.exp_eq_exp.2 ?_)
    · exact ⟨-(v * m), by push_cast; linear_combination x * huv' - v * hm⟩
    · exact ⟨u * m, by push_cast; linear_combination y * huv' + u * hm⟩

/-- A point at which the slope map of a primitive slope has the value `exp c`. -/
def slopePoint (p q : ℤ) (c : ℝ) : Torus :=
  (Circle.exp ((Int.gcdB p q : ℝ) * c), Circle.exp (-((Int.gcdA p q : ℝ) * c)))

/-- The slope map at the chosen point. -/
lemma slopeMap_slopePoint (h : IsCoprime p q) (c : ℝ) :
    slopeMap p q (slopePoint p q c) = Circle.exp c := by
  have e : (1 : ℤ) = p * Int.gcdA p q + q * Int.gcdB p q := by
    have := Int.gcd_eq_gcd_ab p q
    rwa [Int.isCoprime_iff_gcd_eq_one.1 h, Nat.cast_one] at this
  have e' : (1 : ℝ) = p * Int.gcdA p q + q * Int.gcdB p q := mod_cast e
  rw [slopePoint, slopeMap_exp]
  congr 1
  linear_combination -c * e'

/-- The chosen point depends smoothly on the value. -/
lemma contMDiff_slopePoint (p q : ℤ) :
    ContMDiff 𝓘(ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (slopePoint p q) :=
  (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff).prodMk
    (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).neg.contMDiff)

/-- The argument of the slope map at the puncture. -/
def punctureValue (p q : ℤ) : ℝ := ((q - p : ℤ) : ℝ) * π

/-- The slope map at the puncture. -/
lemma slopeMap_puncture (p q : ℤ) : slopeMap p q puncture = Circle.exp (punctureValue p q) := by
  rw [puncture, slopeMap_exp, punctureValue]
  congr 1
  push_cast
  ring

/-- A line whose value is not that of the puncture avoids it. -/
lemma curve_ne_puncture (a : Torus) (h : IsCoprime p q)
    (ha : slopeMap p q a ≠ slopeMap p q puncture) (t : ℝ) : curve a p q h t ≠ puncture := fun e =>
  ha (((Set.ext_iff.1 (range_curve_eq a h) puncture).1 ⟨t, e⟩).symm)

/-- The line of a primitive slope with the value `exp c`, for `c` strictly between two
consecutive arguments of the value of the puncture. -/
def offsetLine (h : IsCoprime p q) (c : ℝ)
    (hc : c ∈ Ioo (punctureValue p q) (punctureValue p q + 2 * π)) :
    SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured :=
  restrictToPunctured (curve (slopePoint p q c) p q h) <| curve_ne_puncture _ h <| by
    rw [slopeMap_slopePoint h, slopeMap_puncture]
    intro e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
    have h1 : (0 : ℝ) < m * (2 * π) := by linarith [hc.1]
    have h2 : (m : ℝ) * (2 * π) < 1 * (2 * π) := by linarith [hc.2]
    have h1' : (0 : ℝ) < m := pos_of_mul_pos_left h1 (by positivity)
    have h2' : (m : ℝ) < 1 := lt_of_mul_lt_mul_right h2 (by positivity)
    have h1'' : 0 < m := mod_cast h1'
    have h2'' : m < 1 := mod_cast h2'
    omega

/-- The points of an offset line. -/
lemma range_offsetLine (h : IsCoprime p q) (c : ℝ)
    (hc : c ∈ Ioo (punctureValue p q) (punctureValue p q + 2 * π)) :
    Subtype.val '' (offsetLine h c hc).range = {z | slopeMap p q z = Circle.exp c} := by
  rw [← slopeMap_slopePoint h c, ← range_curve_eq _ h]
  exact (range_comp _ _).symm

/-- Offset lines of one slope are isotopic in the punctured torus. -/
lemma offsetLine_isIsotopic (h : IsCoprime p q) {c c' : ℝ}
    (hc : c ∈ Ioo (punctureValue p q) (punctureValue p q + 2 * π))
    (hc' : c' ∈ Ioo (punctureValue p q) (punctureValue p q + 2 * π)) :
    (offsetLine h c hc).IsIsotopic (offsetLine h c' hc') := by
  set τ := Real.smoothTransition
  let f : ℝ → ℝ := fun s => (1 - τ s) • c + τ s • c'
  have hf : ∀ s, f s ∈ Ioo (punctureValue p q) (punctureValue p q + 2 * π) := fun s =>
    (convex_Ioo _ _) hc hc' (sub_nonneg.2 (Real.smoothTransition.le_one s))
      (Real.smoothTransition.nonneg s) (sub_add_cancel _ _)
  have hfs : ContDiff ℝ ∞ f :=
    ((contDiff_const.sub Real.smoothTransition.contDiff).smul contDiff_const).add
      (Real.smoothTransition.contDiff.smul contDiff_const)
  refine ⟨fun s => offsetLine h (f s) (hf s),
    (ContMDiff.subtypeVal_comp_iff punctured _).1 ?_, ?_, ?_⟩
  · have hb : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) ∞
        fun x : ℝ × ℝ => slopePoint p q (f x.1) :=
      (contMDiff_slopePoint p q).comp (hfs.contMDiff.comp contMDiff_fst)
    have he : ∀ k : ℤ, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞
        fun x : ℝ × ℝ => Circle.exp (2 * π * k * x.2) := fun k =>
      contMDiff_circleExp.comp ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_snd)
    exact (((contMDiff_fst.comp hb).mul (he p)).prodMk ((contMDiff_snd.comp hb).mul (he q)))
  · show (offsetLine h (f 0) _).toFun = _
    have : f 0 = c := by simp [f, τ]
    simp only [this]
  · show (offsetLine h (f 1) _).range = _
    have : f 1 = c' := by simp [f, τ]
    simp only [this]

/-- The middle offset lies between the two values of the puncture. -/
lemma middle_mem (p q : ℤ) :
    punctureValue p q + π ∈ Ioo (punctureValue p q) (punctureValue p q + 2 * π) :=
  ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

/-- The standard line of a primitive slope in the punctured torus. -/
def puncturedLine (p q : ℤ) (h : IsCoprime p q) :
    SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured :=
  offsetLine h (punctureValue p q + π) (middle_mem p q)

/-- Every straight line of the punctured torus is isotopic to the standard one of its slope. -/
theorem restrictToPunctured_curve_isIsotopic (a : Torus) (h : IsCoprime p q)
    (ha : ∀ t, curve a p q h t ≠ puncture) :
    (restrictToPunctured (curve a p q h) ha).IsIsotopic (puncturedLine p q h) := by
  obtain ⟨d, hd⟩ : ∃ d, Circle.exp d = slopeMap p q a := ⟨_, Circle.exp_arg _⟩
  set c := toIocMod two_pi_pos (punctureValue p q) d with hcdef
  have hexp : Circle.exp c = slopeMap p q a := by
    rw [hcdef, toIocMod, zsmul_eq_mul, ← hd, Circle.exp_eq_exp]
    exact ⟨-toIocDiv two_pi_pos (punctureValue p q) d, by push_cast; ring⟩
  have hmem := toIocMod_mem_Ioc two_pi_pos (punctureValue p q) d
  have hne : c ≠ punctureValue p q + 2 * π := fun e => by
    have : puncture ∈ (curve a p q h).range := by
      rw [range_curve_eq]
      show slopeMap p q puncture = _
      rw [slopeMap_puncture, ← hexp, e, Circle.exp_add, Circle.exp_two_pi, mul_one]
    obtain ⟨t, ht⟩ := this
    exact ha t ht
  have hc : c ∈ Ioo (punctureValue p q) (punctureValue p q + 2 * π) :=
    ⟨hmem.1, hmem.2.lt_of_ne hne⟩
  have hrange : (restrictToPunctured (curve a p q h) ha).range = (offsetLine h c hc).range := by
    refine Subtype.val_injective.image_injective ?_
    rw [range_offsetLine, hexp, ← range_curve_eq a h]
    exact (range_comp _ _).symm
  obtain ⟨Φ, hΦ, h0, h1⟩ := offsetLine_isIsotopic h (middle_mem p q) hc
  exact SimpleClosedCurve.IsIsotopic.symm ⟨Φ, hΦ, h0, h1.trans hrange.symm⟩

/-- The round loop of radius `r` around the puncture, in the angle coordinates. -/
def roundLoop (r : ℝ) (t : ℝ) : Torus :=
  (Circle.exp (π + r * Real.cos (2 * π * t)), Circle.exp (π + r * Real.sin (2 * π * t)))

/-- The coordinates of a round loop of radius at most one are small. -/
lemma abs_mul_le_one {r x : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hx : |x| ≤ 1) : |r * x| ≤ 1 := by
  rw [abs_mul, abs_of_pos hr.1]
  exact mul_le_one₀ hr.2 (abs_nonneg x) hx

/-- Two parameters of a round loop with the same point have the same point of the unit loop. -/
lemma roundLoop_eq_iff {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) {s t : ℝ} :
    roundLoop r s = roundLoop r t ↔ loopAroundPuncture s = loopAroundPuncture t := by
  simp only [roundLoop, loopAroundPuncture, Prod.mk.injEq]
  have key : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → (Circle.exp (π + r * a) = Circle.exp (π + r * b) ↔
      Circle.exp (π + a) = Circle.exp (π + b)) := fun a b ha hb => by
    constructor <;> intro e
    · rw [mul_left_cancel₀ hr.1.ne'
        (eq_of_exp_pi_add_eq (abs_mul_le_one hr ha) (abs_mul_le_one hr hb) e)]
    · rw [eq_of_exp_pi_add_eq ha hb e]
  rw [key _ _ (abs_cos_le_one _) (abs_cos_le_one _),
    key _ _ (abs_sin_le_one _) (abs_sin_le_one _)]

/-- A round loop of radius at most one misses the puncture. -/
lemma roundLoop_ne {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (t : ℝ) :
    roundLoop r t ≠ puncture := fun h => by
  simp only [roundLoop, puncture, Prod.mk.injEq] at h
  have hc := eq_of_exp_pi_add_eq (b := 0) (abs_mul_le_one hr (abs_cos_le_one _)) (by simp)
    (by simpa using h.1)
  have hs := eq_of_exp_pi_add_eq (b := 0) (abs_mul_le_one hr (abs_sin_le_one _)) (by simp)
    (by simpa using h.2)
  have := Real.sin_sq_add_cos_sq (2 * π * t)
  simp only [mul_eq_zero, hr.1.ne', false_or] at hc hs
  simp [hc, hs] at this

/-- A round loop is smooth, jointly in the radius and the parameter. -/
lemma contMDiff_roundLoop {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) ∞
      fun x : ℝ × ℝ => roundLoop (g x.1) x.2 := by
  have h1 : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞
      fun x : ℝ × ℝ => Circle.exp (π + g x.1 * f x.2) := fun f hf =>
    contMDiff_circleExp.comp <| by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (show ContDiff ℝ ∞ fun x : ℝ × ℝ => π + g x.1 * f x.2 by fun_prop).contMDiff
  exact (h1 _ (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).prodMk
    (h1 _ (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

/-- A round loop is smooth in its parameter. -/
lemma contMDiff_roundLoop_radius (r : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (roundLoop r) :=
  (contMDiff_circleExp.comp (ContDiff.contMDiff (contDiff_const.add (contDiff_const.mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))))).prodMk
    (contMDiff_circleExp.comp (ContDiff.contMDiff (contDiff_const.add (contDiff_const.mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))))))

/-- A round loop of positive radius is immersed. -/
lemma mfderiv_roundLoop_ne_zero {r : ℝ} (hr : 0 < r) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (roundLoop r) t (1 : ℝ) ≠ 0 := by
  refine mfderiv_ne_zero_of_deriv (contMDiff_roundLoop_radius r) ?_
  have h₁ := (hasDerivAt_coe_circleExp
    ((((hasDerivAt_id t).const_mul (2 * π)).cos.const_mul r).const_add π)).deriv
  have h₂ := (hasDerivAt_coe_circleExp
    ((((hasDerivAt_id t).const_mul (2 * π)).sin.const_mul r).const_add π)).deriv
  simp only [id] at h₁ h₂
  simp only [roundLoop]
  rw [h₁, h₂]
  by_cases hs : Real.sin (2 * π * t) = 0
  · refine .inr ?_
    have hc : Real.cos (2 * π * t) ≠ 0 := fun hc => by
      simpa [hs, hc] using Real.sin_sq_add_cos_sq (2 * π * t)
    exact mul_ne_zero (Circle.coe_ne_zero _) (mul_ne_zero (Complex.ofReal_ne_zero.2
      (mul_ne_zero hr.ne' (mul_ne_zero hc (by positivity)))) Complex.I_ne_zero)
  · refine .inl ?_
    exact mul_ne_zero (Circle.coe_ne_zero _) (mul_ne_zero (Complex.ofReal_ne_zero.2
      (mul_ne_zero hr.ne' (mul_ne_zero (neg_ne_zero.2 hs) (by positivity)))) Complex.I_ne_zero)

/-- The round loop of radius `r ≤ 1` in the punctured torus. -/
def puncturedLoop (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
    SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured :=
  restrictToPunctured
    { toFun := roundLoop r
      contMDiff_toFun := contMDiff_roundLoop_radius r
      periodic := fun t => by simp [roundLoop, mul_add]
      injective_mod := fun s t e => loopAroundPuncture_injective_mod s t ((roundLoop_eq_iff hr).1 e)
      immersion := mfderiv_roundLoop_ne_zero hr.1 }
    (roundLoop_ne hr)

/-- A round loop is isotopic to the peripheral loop. -/
theorem puncturedLoop_isIsotopic {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    (puncturedLoop r hr).IsIsotopic boundaryLoop := by
  set τ := Real.smoothTransition
  let g : ℝ → ℝ := fun s => (1 - τ s) • r + τ s • 1
  have hg : ∀ s, g s ∈ Ioc (0 : ℝ) 1 := fun s =>
    (convex_Ioc _ _) hr ⟨one_pos, le_rfl⟩ (sub_nonneg.2 (Real.smoothTransition.le_one s))
      (Real.smoothTransition.nonneg s) (sub_add_cancel _ _)
  have hgs : ContDiff ℝ ∞ g :=
    ((contDiff_const.sub Real.smoothTransition.contDiff).smul contDiff_const).add
      (Real.smoothTransition.contDiff.smul contDiff_const)
  refine ⟨fun s => puncturedLoop (g s) (hg s),
    (ContMDiff.subtypeVal_comp_iff punctured _).1 (contMDiff_roundLoop hgs), ?_, ?_⟩
  · show (puncturedLoop (g 0) _).toFun = _
    have : g 0 = r := by simp [g, τ]
    simp only [this]
  · refine congrArg range (funext fun t => Subtype.ext ?_)
    show roundLoop (g 1) t = loopAroundPuncture t
    simp [g, τ, roundLoop, loopAroundPuncture]

variable {R : Type*} [CommRing R]

/-- The threaded element at `(p, q)` of the skein algebra of the punctured torus: the Chebyshev
polynomial of degree `gcd (p, q)` at the standard line of the primitive slope, and `2` at
`(0, 0)`. Capping the puncture sends it to `threaded A p q`. -/
def puncturedThreaded (A : Rˣ) (p q : ℤ) : SkeinAlgebra puncturedOrientation R A :=
  if h : Int.gcd p q = 0 then 2
  else Polynomial.aeval
    (SkeinAlgebra.mk puncturedOrientation R A (puncturedLine (p / Int.gcd p q) (q / Int.gcd p q)
      (Int.isCoprime_iff_gcd_eq_one.2
        (Int.gcd_div_gcd_div_gcd (Nat.pos_of_ne_zero h)))).flatLift)
    (Polynomial.Chebyshev.C R (Int.gcd p q))

end Canon.Skein.Torus
