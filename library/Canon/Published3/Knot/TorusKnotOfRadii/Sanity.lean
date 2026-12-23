/-
Tests for the torus knots of given radii.
-/
import Canon.Published3.Knot.TorusKnotOfRadii
import Canon.Knot.Torus
import Canon.Lemmas.Knot.Isotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tests for the torus knots of given radii

* On the Clifford torus the knot is the official torus knot `Knot.torusKnot`.
* The radii do not matter up to isotopy, so every knot of the family is isotopic to the official
  torus knot of the same type.
* For positive `r` and `s` the knot is the intersection of the plane curve `b^s x^r = a^r y^s` with
  the sphere.
* After a quarter of the period the trefoil of radii `4/5` and `3/5` is at `(-4/5, -3i/5)`.
-/

namespace Published3
namespace TorusKnotOfRadiiSanity

open scoped Manifold ContDiff

theorem apply_eq (r s : ℤ) (h : IsCoprime r s) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a ^ 2 + b ^ 2 = 1) (i : Fin 1) (θ : ℝ) :
    (torusKnotOfRadii r s h a b ha hb hab i θ : EuclideanSpace ℝ (Fin 4)) =
      Knot.torusPoint a b (s * θ) (r * θ) := rfl

/-- The radii of the Clifford torus. -/
theorem clifford_sq : (1 / √2 : ℝ) ^ 2 + (1 / √2) ^ 2 = 1 := by
  rw [div_pow, Real.sq_sqrt zero_le_two]
  norm_num

/-- On the Clifford torus the knot is the official torus knot. -/
theorem eq_torusKnot (r s : ℤ) (h : IsCoprime r s) :
    torusKnotOfRadii r s h (1 / √2) (1 / √2) (by positivity) (by positivity) clifford_sq =
      Knot.torusKnot r s (Int.isCoprime_iff_gcd_eq_one.1 h) := by
  refine Knot.Link.ext fun i θ => Subtype.ext ?_
  show Knot.torusPoint _ _ _ _ = Knot.torusCurve r s 0 θ
  rw [Knot.torusCurve, Int.isCoprime_iff_gcd_eq_one.1 h]
  simp

/-- A positive radius on the way from `a` to `a'`, before normalisation. -/
noncomputable def way (a a' u : ℝ) : ℝ := Real.exp ((1 - u) * Real.log a + u * Real.log a')

/-- The norm of the pair of radii on the way from `(a, b)` to `(a', b')`. -/
noncomputable def wayNorm (a b a' b' u : ℝ) : ℝ := √(way a a' u ^ 2 + way b b' u ^ 2)

theorem wayNorm_pos (a b a' b' u : ℝ) : 0 < wayNorm a b a' b' u :=
  Real.sqrt_pos.2 (add_pos (pow_pos (Real.exp_pos _) 2) (pow_pos (Real.exp_pos _) 2))

theorem way_sq_add (a b a' b' u : ℝ) :
    (way a a' u / wayNorm a b a' b' u) ^ 2 + (way b b' u / wayNorm a b a' b' u) ^ 2 = 1 := by
  have h := (wayNorm_pos a b a' b' u).ne'
  have h2 : wayNorm a b a' b' u ^ 2 = way a a' u ^ 2 + way b b' u ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [div_pow, div_pow, ← add_div, ← h2, div_self (pow_ne_zero 2 h)]

theorem contDiff_way (a a' : ℝ) : ContDiff ℝ ∞ (way a a') := by
  unfold way
  fun_prop

theorem contDiff_wayNorm (a b a' b' : ℝ) : ContDiff ℝ ∞ (wayNorm a b a' b') :=
  (((contDiff_way a a').pow 2).add ((contDiff_way b b').pow 2)).sqrt fun _ =>
    (add_pos (pow_pos (Real.exp_pos _) 2) (pow_pos (Real.exp_pos _) 2)).ne'

/-- Up to isotopy the knot does not depend on the radii. -/
theorem isotopic (r s : ℤ) (h : IsCoprime r s) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ^ 2 + b ^ 2 = 1) {a' b' : ℝ} (ha' : 0 < a') (hb' : 0 < b') (hab' : a' ^ 2 + b' ^ 2 = 1) :
    (torusKnotOfRadii r s h a b ha hb hab).IsotopicB (torusKnotOfRadii r s h a' b' ha' hb' hab') := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨fun u => torusKnotOfRadii r s h (way a a' u / wayNorm a b a' b' u)
    (way b b' u / wayNorm a b a' b' u) (div_pos (Real.exp_pos _) (wayNorm_pos _ _ _ _ _))
    (div_pos (Real.exp_pos _) (wayNorm_pos _ _ _ _ _)) (way_sq_add a b a' b' u), fun i => ?_, ?_, ?_⟩
  · have hn : ∀ u, wayNorm a b a' b' u ≠ 0 := fun u => (wayNorm_pos a b a' b' u).ne'
    refine ContMDiff.codRestrict_sphere (n := 3) (f := fun p : ℝ × ℝ => Knot.torusPoint
      (way a a' p.1 / wayNorm a b a' b' p.1) (way b b' p.1 / wayNorm a b a' b' p.1)
      (s * p.2) (r * p.2)) ?_ _
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    exact Knot.torusPoint.contDiff
      (((contDiff_way a a').comp contDiff_fst).div ((contDiff_wayNorm a b a' b').comp contDiff_fst)
        fun p => hn p.1)
      (((contDiff_way b b').comp contDiff_fst).div ((contDiff_wayNorm a b a' b').comp contDiff_fst)
        fun p => hn p.1)
      (contDiff_const.mul contDiff_snd) (contDiff_const.mul contDiff_snd)
  · have h0 : wayNorm a b a' b' 0 = 1 := by
      simp [wayNorm, way, Real.exp_log ha, Real.exp_log hb, hab]
    refine Knot.Link.ext fun i θ => Subtype.ext ?_
    rw [apply_eq, apply_eq, h0]
    simp [way, Real.exp_log ha, Real.exp_log hb]
  · have h1 : wayNorm a b a' b' 1 = 1 := by
      simp [wayNorm, way, Real.exp_log ha', Real.exp_log hb', hab']
    refine Knot.Link.ext fun i θ => Subtype.ext ?_
    rw [apply_eq, apply_eq, h1]
    simp [way, Real.exp_log ha', Real.exp_log hb']

/-- Every torus knot of given radii is isotopic to the official torus knot of the same type. -/
theorem isotopic_torusKnot (r s : ℤ) (h : IsCoprime r s) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ^ 2 + b ^ 2 = 1) :
    (torusKnotOfRadii r s h a b ha hb hab).IsotopicB
      (Knot.torusKnot r s (Int.isCoprime_iff_gcd_eq_one.1 h)) :=
  eq_torusKnot r s h ▸ isotopic r s h ha hb hab _ _ clifford_sq

/-! ### The equation of the knot -/

/-- The first complex coordinate of a point of `ℝ⁴`. -/
def fstCoord (p : EuclideanSpace ℝ (Fin 4)) : ℂ := ⟨p 0, p 1⟩

/-- The second complex coordinate of a point of `ℝ⁴`. -/
def sndCoord (p : EuclideanSpace ℝ (Fin 4)) : ℂ := ⟨p 2, p 3⟩

theorem fstCoord_torusPoint (a b α β : ℝ) :
    fstCoord (Knot.torusPoint a b α β) = a * Complex.exp (α * Complex.I) := by
  apply Complex.ext <;> simp [fstCoord, Complex.exp_re, Complex.exp_im]

theorem sndCoord_torusPoint (a b α β : ℝ) :
    sndCoord (Knot.torusPoint a b α β) = b * Complex.exp (β * Complex.I) := by
  apply Complex.ext <;> simp [sndCoord, Complex.exp_re, Complex.exp_im]

/-- A point with the moduli `a` and `b` is a point of the torus. -/
theorem eq_torusPoint {p : EuclideanSpace ℝ (Fin 4)} {a b : ℝ} (ha : ‖fstCoord p‖ = a)
    (hb : ‖sndCoord p‖ = b) :
    p = Knot.torusPoint a b (fstCoord p).arg (sndCoord p).arg := by
  have h1 : fstCoord p = _ := (Complex.norm_mul_exp_arg_mul_I (fstCoord p)).symm
  have h2 : sndCoord p = _ := (Complex.norm_mul_exp_arg_mul_I (sndCoord p)).symm
  rw [ha, ← fstCoord_torusPoint a b (fstCoord p).arg (sndCoord p).arg] at h1
  rw [hb, ← sndCoord_torusPoint a b (fstCoord p).arg (sndCoord p).arg] at h2
  rw [Knot.euclidean_four_ext_iff]
  exact ⟨congrArg Complex.re h1, congrArg Complex.im h1, congrArg Complex.re h2,
    congrArg Complex.im h2⟩

/-- The moduli on the sphere are determined by the equation of the curve. -/
theorem moduli_eq {r s : ℕ} (hr : r ≠ 0) (hs : s ≠ 0) {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ^ 2 + b ^ 2 = 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ^ 2 + y ^ 2 = 1)
    (h : b ^ s * x ^ r = a ^ r * y ^ s) : x = a ∧ y = b := by
  rcases lt_trichotomy x a with hlt | rfl | hlt
  · have h1 : b < y := lt_of_pow_lt_pow_left₀ 2 hy (by nlinarith)
    have h2 := pow_lt_pow_left₀ hlt hx hr
    have h3 := pow_lt_pow_left₀ h1 hb.le hs
    nlinarith [pow_pos hb s, pow_pos ha r]
  · exact ⟨rfl, (pow_left_inj₀ hy hb.le two_ne_zero).1 (by linarith)⟩
  · have h1 : y < b := lt_of_pow_lt_pow_left₀ 2 hb.le (by nlinarith)
    have h2 := pow_lt_pow_left₀ hlt ha.le hr
    have h3 := pow_lt_pow_left₀ h1 hy hs
    nlinarith [pow_pos hb s, pow_pos ha r]

/-- For positive `r` and `s` the knot is the intersection of the plane curve `b^s x^r = a^r y^s`
with the sphere. -/
theorem mem_carrier_iff {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (h : IsCoprime (r : ℤ) (s : ℤ)) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ^ 2 + b ^ 2 = 1)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    p ∈ (torusKnotOfRadii r s h a b ha hb hab).carrier ↔
      (b : ℂ) ^ s * fstCoord p.1 ^ r = (a : ℂ) ^ r * sndCoord p.1 ^ s := by
  rw [Knot.Link.mem_carrier]
  constructor
  · rintro ⟨i, θ, rfl⟩
    rw [apply_eq, fstCoord_torusPoint, sndCoord_torusPoint, mul_pow, mul_pow, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  · intro hp
    have hsq : ‖fstCoord p.1‖ ^ 2 + ‖sndCoord p.1‖ ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq p.1
      rw [mem_sphere_zero_iff_norm.1 p.2, Fin.sum_univ_four] at h1
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [fstCoord, sndCoord]
      simp only [Real.norm_eq_abs, sq_abs] at h1
      linarith
    have hnorm : b ^ s * ‖fstCoord p.1‖ ^ r = a ^ r * ‖sndCoord p.1‖ ^ s := by
      simpa [abs_of_pos ha, abs_of_pos hb] using congrArg norm hp
    obtain ⟨hx, hy⟩ := moduli_eq hr.ne' hs.ne' ha hb hab (norm_nonneg _) (norm_nonneg _) hsq hnorm
    have hpt := eq_torusPoint hx hy
    set α := (fstCoord p.1).arg
    set β := (sndCoord p.1).arg
    rw [hpt, fstCoord_torusPoint, sndCoord_torusPoint, mul_pow, mul_pow, mul_left_comm,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul] at hp
    have hp2 := mul_left_cancel₀ (pow_ne_zero s (Complex.ofReal_ne_zero.2 hb.ne'))
      (mul_left_cancel₀ (pow_ne_zero r (Complex.ofReal_ne_zero.2 ha.ne')) hp)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hp2
    have hk' : (r : ℝ) * α - s * β = k * (2 * Real.pi) := by
      have him := congrArg Complex.im hk
      simp at him
      linarith
    obtain ⟨u, v, huv⟩ := id h
    have huv' : (u : ℝ) * r + v * s = 1 := by exact_mod_cast huv
    refine ⟨0, v * α + u * β, Subtype.ext ?_⟩
    rw [apply_eq, hpt, Knot.torusPoint.eq_iff]
    refine ⟨Or.inr ⟨-u * k, ?_⟩, Or.inr ⟨v * k, ?_⟩⟩
    · push_cast
      linear_combination α * huv' - u * hk'
    · push_cast
      linear_combination β * huv' + v * hk'

/-! ### A trefoil -/

/-- The trefoil on the torus with the radii `4/5` and `3/5`. -/
noncomputable def trefoil :
    Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  torusKnotOfRadii 3 2 (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)) (4 / 5) (3 / 5) (by norm_num)
    (by norm_num) (by norm_num)

/-- After a quarter of the period the trefoil is at the point `(-4/5, -3i/5)`. -/
theorem trefoil_pi_div_two :
    (trefoil 0 (Real.pi / 2) : EuclideanSpace ℝ (Fin 4)) = !₂[-(4 / 5), 0, 0, -(3 / 5)] := by
  have h2 : ((2 : ℤ) : ℝ) * (Real.pi / 2) = Real.pi := by push_cast; ring
  have h3 : ((3 : ℤ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi := by push_cast; ring
  rw [trefoil, apply_eq, Knot.euclidean_four_ext_iff, h2, h3]
  simp [Real.cos_add_pi, Real.sin_add_pi]

end TorusKnotOfRadiiSanity
end Published3
