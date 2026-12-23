/-
Tests for regular hyperbolic drums.
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Published2.Hyperbolic.Drum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for regular hyperbolic drums
-/

namespace Published2.Hyperbolic.DrumSanity

open Real Set
open _root_.Hyperbolic
open scoped MatrixGroups OnePoint

theorem sin_pi_div_pos {k : ℕ} (hk : 2 ≤ k) : 0 < sin (π / k) := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self pi_pos (by linarith))

theorem regularDrumHeight_pos {k : ℕ} (hk : 2 ≤ k) : 0 < regularDrumHeight k :=
  mul_pos two_pos (arsinh_pos_iff.2 (sin_pi_div_pos hk))

/-- The height `h` satisfies `(e^h - 1)² = 4 sin² (π / k) e^h`, and is the only positive real number
that does. -/
theorem sq_exp_sub_one_iff {k : ℕ} (hk : 2 ≤ k) {h : ℝ} (hh : 0 < h) :
    (exp h - 1) ^ 2 = 4 * sin (π / k) ^ 2 * exp h ↔ h = regularDrumHeight k := by
  have hs := sin_pi_div_pos hk
  have hx : 1 < exp (h / 2) := one_lt_exp_iff.2 (half_pos hh)
  have hx' : exp h = exp (h / 2) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have h1 : sinh (h / 2) = sin (π / k) ↔ h = regularDrumHeight k := by
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [regularDrumHeight, ← e, arsinh_sinh]
      ring
    · rw [e, regularDrumHeight, mul_div_cancel_left₀ _ two_ne_zero, sinh_arsinh]
  rw [← h1, sinh_eq, exp_neg, hx']
  have h0 : exp (h / 2) ≠ 0 := (exp_pos _).ne'
  constructor
  · intro e
    have e1 : exp (h / 2) ^ 2 - 1 = 2 * sin (π / k) * exp (h / 2) := by
      refine (pow_left_inj₀ (by nlinarith) (by positivity) two_ne_zero).1 ?_
      rw [e]
      ring
    field_simp
    linarith
  · intro e
    field_simp at e
    rw [e]
    ring

/-- The drum with square faces is the regular ideal cube, whose vertices are seen from a vertical
axis at the distances `1` and `2 + √3`. -/
theorem exp_regularDrumHeight_four : exp (regularDrumHeight 4) = 2 + √3 := by
  have h := (sq_exp_sub_one_iff (k := 4) (by norm_num) (regularDrumHeight_pos (by norm_num))).2 rfl
  have h1 := one_lt_exp_iff.2 (regularDrumHeight_pos (k := 4) (by norm_num))
  rw [Nat.cast_ofNat, sin_pi_div_four, div_pow, sq_sqrt zero_le_two] at h
  generalize exp (regularDrumHeight 4) = E at *
  have h2 : (E - 2) ^ 2 = 3 := by linear_combination h
  have h3 : 0 ≤ E - 2 := by nlinarith
  rw [← h2, sqrt_sq h3]
  ring

/-- The height is the distance of the centres of the two faces. -/
theorem dist_centre {k : ℕ} (hk : 2 ≤ k) :
    dist (UpperHalfSpace.mk 0 1 one_pos)
      (.mk 0 (exp (regularDrumHeight k)) (exp_pos _)) = regularDrumHeight k := by
  rw [dist_mk_mk_of_z_eq, div_one, log_exp, abs_of_pos (regularDrumHeight_pos hk)]

theorem moebiusAtInfinity_coe_eq_iff (g : SL(2, ℂ)) (z w : ℂ) :
    moebiusAtInfinity g (z : OnePoint ℂ) = w ↔
      g 0 0 * z + g 0 1 = w * (g 1 0 * z + g 1 1) := by
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  rw [moebiusAtInfinity, OnePoint.smul_some_eq_ite]
  change (if g 1 0 * z + g 1 1 = 0 then ∞ else
    (((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1) : ℂ) : OnePoint ℂ)) = w ↔ _
  split_ifs with h
  · rw [h, mul_zero]
    refine ⟨fun e => (OnePoint.infty_ne_coe _ e).elim, fun e => ?_⟩
    refine (one_ne_zero (α := ℂ) ?_).elim
    rw [← hdet]
    linear_combination g 0 0 * h - g 1 0 * e
  · rw [OnePoint.coe_eq_coe, div_eq_iff h]

theorem sq_add_one (k : ℕ) : Complex.exp (2 * π * Complex.I / k) ^ 2 + 1 =
    2 * (1 - 2 * sin (π / k) ^ 2 : ℝ) * Complex.exp (2 * π * Complex.I / k) := by
  have h : (2 * π * Complex.I / k : ℂ) = (2 * (π / k) : ℝ) * Complex.I := by
    push_cast
    ring
  have h1 : ((cos (2 * (π / k)) : ℝ) : ℂ) ^ 2 + ((sin (2 * (π / k)) : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast cos_sq_add_sin_sq _
  have h2 : 1 - 2 * sin (π / k) ^ 2 = cos (2 * (π / k)) := by
    rw [cos_two_mul, cos_sq']
    ring
  rw [h, h2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  linear_combination ((sin (2 * (π / k)) : ℝ) : ℂ) ^ 2 * Complex.I_sq - h1

/-- The height is the one for which the reflection of a side of the drum in a diagonal preserves the
side: of the four vertices `1`, `ζ`, `e^h ζ` and `e^h` of the side, an isometry fixes the first and
the third, and exchanges the second and the fourth. -/
theorem exists_reflection_iff {k : ℕ} (hk : 2 ≤ k) {h : ℝ} (hh : 0 < h) {ζ : ℂ}
    (hζ : ζ = Complex.exp (2 * π * Complex.I / k)) :
    (∃ g : SL(2, ℂ), moebiusAtInfinity g ((1 : ℂ) : OnePoint ℂ) = (1 : ℂ) ∧
      moebiusAtInfinity g ((exp h * ζ : ℂ) : OnePoint ℂ) = (exp h * ζ : ℂ) ∧
      moebiusAtInfinity g (ζ : OnePoint ℂ) = (exp h : ℂ) ∧
      moebiusAtInfinity g ((exp h : ℂ) : OnePoint ℂ) = ζ) ↔ h = regularDrumHeight k := by
  have hz := sq_add_one k
  rw [← hζ] at hz
  have hζ0 : ζ ≠ 0 := hζ ▸ Complex.exp_ne_zero _
  have hnorm : ‖ζ‖ = 1 := by
    rw [hζ, show (2 * π * Complex.I / k : ℂ) = (2 * (π / k) : ℝ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hE : 1 < exp h := one_lt_exp_iff.2 hh
  have hbd : ζ - exp h ≠ 0 := fun e => by
    rw [sub_eq_zero.1 e, Complex.norm_real, norm_of_nonneg (exp_pos h).le] at hnorm
    exact hE.ne' hnorm
  have hac : 1 - exp h * ζ ≠ 0 := fun e => by
    have := congrArg norm (sub_eq_zero.1 e)
    rw [norm_one, norm_mul, hnorm, mul_one, Complex.norm_real, norm_of_nonneg (exp_pos h).le]
      at this
    exact hE.ne this
  rw [← sq_exp_sub_one_iff hk hh]
  simp only [moebiusAtInfinity_coe_eq_iff]
  generalize exp h = E at *
  generalize sin (π / k) = s at *
  have key : (1 + E * ζ) * (ζ + E) = 2 * (ζ * E + E * ζ) ↔
      (E - 1) ^ 2 = 4 * s ^ 2 * E := by
    have e : (1 + E * ζ) * (ζ + E) - 2 * (ζ * E + E * ζ) =
        ζ * ((E - 1) ^ 2 - 4 * s ^ 2 * E : ℝ) := by
      push_cast at hz ⊢
      linear_combination E * hz
    rw [← sub_eq_zero, e, mul_eq_zero, or_iff_right hζ0, Complex.ofReal_eq_zero, sub_eq_zero]
  rw [← key]
  constructor
  · rintro ⟨g, h1, h2, h3, h4⟩
    have hdet := g.det_coe
    rw [Matrix.det_fin_two] at hdet
    have e1 : g 0 0 = -g 1 1 := mul_right_cancel₀ hbd (by linear_combination h3 - h4)
    have e2 : 2 * g 0 0 = g 1 0 * (1 + E * ζ) :=
      mul_right_cancel₀ hac (by linear_combination h1 - h2 + (1 - E * ζ) * e1)
    have e3 : g 0 1 = -(g 1 0 * (E * ζ)) := by linear_combination h1 + e1 - e2
    have e4 : g 1 0 ≠ 0 := fun h0 => by
      rw [h0, zero_mul, mul_eq_zero, or_iff_right two_ne_zero] at e2
      rw [h0, e2] at hdet
      simp at hdet
    refine mul_left_cancel₀ e4 ?_
    linear_combination 2 * h3 - (ζ + E) * e2 - 2 * e3 + 2 * E * e1
  · intro e
    obtain ⟨u, hu⟩ : ∃ u : ℂ, u ^ 2 * (1 - E * ζ) ^ 2 = -1 :=
      ⟨Complex.I / (1 - E * ζ), by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hac), Complex.I_sq]⟩
    refine ⟨⟨!![u * (1 + E * ζ), -(2 * u * (E * ζ)); 2 * u, -(u * (1 + E * ζ))], ?_⟩, ?_⟩
    · rw [Matrix.det_fin_two_of]
      linear_combination -hu
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      refine ⟨by ring, by ring, ?_, ?_⟩ <;> linear_combination u * e

theorem norm_ofReal_sub_mul_exp_sq (x y φ : ℝ) :
    ‖(x : ℂ) - y * Complex.exp (φ * Complex.I)‖ ^ 2 = x ^ 2 - 2 * x * y * cos φ + y ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, map_mul,
    Complex.normSq_eq_norm_sq (Complex.exp _), Complex.norm_exp_ofReal_mul_I,
    Complex.normSq_ofReal, Complex.normSq_ofReal, map_mul, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.conj_re, Complex.exp_ofReal_mul_I_re]
  ring

/-- The plane of a side is a hemisphere with centre `m` and radius `r`, and it meets the plane of
the lower face at the dihedral angle `arccos (cos (π / k) / √2)`. -/
theorem exists_side_hemisphere {k : ℕ} (hk : 3 ≤ k) {h : ℝ} (hh : h = regularDrumHeight k) {ζ : ℂ}
    (hζ : ζ = Complex.exp (2 * π * Complex.I / k)) :
    ∃ (m : ℂ) (r : ℝ), 0 < r ∧ dist 1 m = r ∧ dist ζ m = r ∧ dist (exp h : ℂ) m = r ∧
      dist (exp h * ζ) m = r ∧ (‖m‖ ^ 2 - 1 - r ^ 2) / (2 * r) = cos (π / k) / √2 := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hs := sin_pi_div_pos (le_trans (by norm_num) hk : 2 ≤ k)
  have hc : 0 < cos (π / k) := cos_pos_of_mem_Ioo
    ⟨by linarith [pi_pos, div_pos pi_pos (by linarith : (0 : ℝ) < k)],
      div_lt_div_of_pos_left pi_pos two_pos (by linarith)⟩
  have hh0 : 0 < h := hh ▸ regularDrumHeight_pos (le_trans (by norm_num) hk)
  have hx : 1 < exp (h / 2) := one_lt_exp_iff.2 (half_pos hh0)
  have hx' : exp h = exp (h / 2) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hE := (sq_exp_sub_one_iff (le_trans (by norm_num) hk) hh0).2 hh
  rw [hx'] at hE ⊢
  have hx2 : exp (h / 2) ^ 2 - 1 = 2 * sin (π / k) * exp (h / 2) := by
    refine (pow_left_inj₀ (by nlinarith) (by positivity) two_ne_zero).1 ?_
    rw [hE]
    ring
  have hw : ζ = Complex.exp ((π / k : ℝ) * Complex.I) ^ 2 := by
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hcs := cos_sq_add_sin_sq (π / k)
  have hn (x y : ℝ) := norm_ofReal_sub_mul_exp_sq x y (π / k)
  have hw1 : ‖Complex.exp ((π / k : ℝ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  generalize exp (h / 2) = x at *
  generalize Complex.exp ((π / k : ℝ) * Complex.I) = w at *
  generalize cos (π / k) = c at *
  generalize sin (π / k) = s at *
  have hr : 0 < √2 * s * x / c := by positivity
  have hr2 : (√2 * s * x / c) ^ 2 = ((x ^ 2 + 1) / (2 * c)) ^ 2 - x ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, sq_sqrt zero_le_two]
    field_simp
    linear_combination 4 * x ^ 2 * hcs - hE
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (x ^ 2 + 1) / (2 * c) := ⟨_, rfl⟩
  have hρ' : 2 * ρ * c = x ^ 2 + 1 := by
    rw [hρ]
    field_simp
  rw [← hρ] at hr2
  have aux {z z' : ℂ} {y y' : ℝ} (h1 : ‖z - z'‖ = ‖(y : ℂ) - y' * w‖)
      (h2 : y ^ 2 - 2 * y * y' * c + y' ^ 2 = ρ ^ 2 - x ^ 2) : dist z z' = √2 * s * x / c := by
    rw [dist_eq_norm, h1]
    exact (pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero).1 (by rw [hn, hr2, h2])
  have hmul (y : ℝ) : ‖y * w ^ 2 - ρ * w‖ = ‖(ρ : ℂ) - y * w‖ := by
    rw [show y * w ^ 2 - ρ * w = -w * (ρ - y * w) by ring, norm_mul, norm_neg, hw1, one_mul]
  refine ⟨ρ * w, √2 * s * x / c, hr, aux (y := 1) (y' := ρ) (by rw [Complex.ofReal_one]) ?_,
    aux (y := ρ) (y' := 1) ?_ ?_, aux (y := x ^ 2) (y' := ρ) rfl ?_,
    aux (y := ρ) (y' := x ^ 2) ?_ ?_, ?_⟩
  · linear_combination -hρ'
  · rw [← hmul, hw, Complex.ofReal_one, one_mul]
  · linear_combination -hρ'
  · linear_combination -x ^ 2 * hρ'
  · rw [← hmul, hw]
  · linear_combination -x ^ 2 * hρ'
  · rw [norm_mul, hw1, mul_one, Complex.norm_real, norm_eq_abs, sq_abs, hr2]
    have h2 : √2 ≠ 0 := by positivity
    field_simp
    linear_combination hx2

theorem norm_eq_of_mem {k : ℕ} (hk : k ≠ 0) {z : ℂ} (hz : z ∈ regularDrumVertices k) :
    ‖z‖ = 1 ∨ ‖z‖ = exp (regularDrumHeight k) := by
  rcases hz with hz | ⟨z, hz, rfl⟩
  · exact .inl (Complex.norm_eq_one_of_pow_eq_one hz hk)
  · refine .inr ?_
    rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one hz hk, mul_one, Complex.norm_real, norm_eq_abs,
      abs_exp]

/-- The vertices over the positive real axis. -/
theorem ofReal_mem_regularDrumVertices_iff {k : ℕ} (hk : k ≠ 0) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ∈ regularDrumVertices k ↔ x = 1 ∨ x = exp (regularDrumHeight k) := by
  constructor
  · intro h
    have := norm_eq_of_mem hk h
    rwa [Complex.norm_real, norm_of_nonneg hx.le] at this
  · rintro (rfl | rfl)
    · exact .inl (by simp)
    · exact .inr ⟨1, one_pow k, mul_one _⟩

/-- The rotation through the angle `2 π / k` permutes the vertices. -/
theorem mul_mem_regularDrumVertices {k : ℕ} (hk : k ≠ 0) {z : ℂ}
    (hz : z ∈ regularDrumVertices k) :
    Complex.exp (2 * π * Complex.I / k) * z ∈ regularDrumVertices k := by
  have h (z : ℂ) (hz : z ^ k = 1) : (Complex.exp (2 * π * Complex.I / k) * z) ^ k = 1 := by
    rw [mul_pow, hz, mul_one, (Complex.isPrimitiveRoot_exp k hk).pow_eq_one]
  rcases hz with hz | ⟨z, hz, rfl⟩
  · exact .inl (h z hz)
  · exact .inr ⟨_, h z hz, mul_left_comm _ _ _⟩

/-- There are `2 k` vertices. -/
theorem ncard_regularDrumVertices {k : ℕ} (hk : 2 ≤ k) :
    (regularDrumVertices k).ncard = 2 * k := by
  have hk0 : k ≠ 0 := by omega
  have h : {z : ℂ | z ^ k = 1} = Polynomial.nthRootsFinset k (1 : ℂ) := by
    ext z
    exact (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hk0) _).symm
  have hfin : {z : ℂ | z ^ k = 1}.Finite := h ▸ Finset.finite_toSet _
  have hcard : {z : ℂ | z ^ k = 1}.ncard = k := by
    rw [h, ncard_coe_finset, (Complex.isPrimitiveRoot_exp k hk0).card_nthRootsFinset]
  have hinj : Function.Injective fun z : ℂ => exp (regularDrumHeight k) * z :=
    mul_right_injective₀ (Complex.ofReal_ne_zero.2 (exp_pos _).ne')
  rw [regularDrumVertices, ncard_union_eq ?_ hfin (hfin.image _), ncard_image_of_injective _ hinj,
    hcard, two_mul]
  rw [disjoint_left]
  rintro _ h1 ⟨z, hz, rfl⟩
  have := Complex.norm_eq_one_of_pow_eq_one h1 hk0
  rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one hz hk0, mul_one, Complex.norm_real, norm_eq_abs,
    abs_exp] at this
  exact (one_lt_exp_iff.2 (regularDrumHeight_pos hk)).ne' this

theorem re_apply_nonneg_of_mem {k : ℕ} (hk : k ≠ 0) {a b : ℝ} (h1 : 0 ≤ a + b)
    (h2 : 0 ≤ a * exp (regularDrumHeight k) ^ 2 + b) {p : UpperHalfSpace} (hp : p ∈ regularDrum k) :
    0 ≤ a * (Complex.normSq p.z + p.t ^ 2) + b := by
  have key : ∀ M ∈ PointedCone.hull ℝ (Sum.elim HermitianModel.toHermitian idealPointMatrix ''
      ((fun z : ℂ => Sum.inr (z : OnePoint ℂ)) '' regularDrumVertices k)),
      0 ≤ a * (M 0 0).re + b * (M 1 1).re := by
    intro M hM
    induction hM using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hM
      show 0 ≤ a * ((Complex.normSq z : ℝ) : ℂ).re + b * (1 : ℂ).re
      rw [Complex.ofReal_re, Complex.one_re, mul_one, Complex.normSq_eq_norm_sq]
      rcases norm_eq_of_mem hk hz with h | h <;> rw [h]
      · rwa [one_pow, mul_one]
      · exact h2
    | zero => simp
    | add M N _ _ hM hN =>
      rw [Matrix.add_apply, Matrix.add_apply, Complex.add_re, Complex.add_re]
      linarith
    | smul c M _ hM =>
      have e (z : ℂ) : (c • z).re = (c : ℝ) * z.re := Complex.smul_re (c : ℝ) z
      rw [Matrix.smul_apply, Matrix.smul_apply, e, e]
      nlinarith [mul_nonneg c.2 hM]
  have h := key _ hp
  have e (x : ℝ) : ((p.t : ℂ)⁻¹ * x).re = x * p.t⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  change 0 ≤ a * ((p.t : ℂ)⁻¹ * ((Complex.normSq p.z + p.t ^ 2 : ℝ) : ℂ)).re +
    b * ((p.t : ℂ)⁻¹ * 1).re at h
  rw [← Complex.ofReal_one, e, e, one_mul, ← mul_assoc, ← add_mul] at h
  exact nonneg_of_mul_nonneg_left h (inv_pos.2 p.t_pos)

/-- The drum lies between the planes of its two faces. -/
theorem mem_Icc_of_mem_regularDrum {k : ℕ} (hk : 2 ≤ k) {p : UpperHalfSpace}
    (hp : p ∈ regularDrum k) :
    Complex.normSq p.z + p.t ^ 2 ∈ Icc 1 (exp (regularDrumHeight k) ^ 2) := by
  have h : 1 ≤ exp (regularDrumHeight k) ^ 2 :=
    one_le_pow₀ (one_le_exp (regularDrumHeight_pos hk).le)
  have h1 := re_apply_nonneg_of_mem (by omega) (a := 1) (b := -1) (by norm_num) (by linarith) hp
  have h2 := re_apply_nonneg_of_mem (by omega) (a := -1) (b := exp (regularDrumHeight k) ^ 2)
    (by linarith) (by linarith) hp
  exact ⟨by linarith, by linarith⟩

theorem sum_idealPointMatrix {k : ℕ} (hk : 2 ≤ k) (r : ℝ) :
    ∑ j ∈ Finset.range k, idealPointMatrix
      ((r * Complex.exp (2 * π * Complex.I / k) ^ j : ℂ) : OnePoint ℂ) =
      !![((k * r ^ 2 : ℝ) : ℂ), 0; 0, k] := by
  have hζ := Complex.isPrimitiveRoot_exp k (by omega)
  have h0 : ∑ j ∈ Finset.range k, (r * Complex.exp (2 * π * Complex.I / k) ^ j : ℂ) = 0 := by
    rw [← Finset.mul_sum, hζ.geom_sum_eq_zero (by omega), mul_zero]
  have hn (j : ℕ) : Complex.normSq (r * Complex.exp (2 * π * Complex.I / k) ^ j) = r ^ 2 := by
    rw [map_mul, map_pow, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
      Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by omega), one_pow, one_pow, mul_one, sq]
  ext i j
  rw [Matrix.sum_apply]
  fin_cases i <;> fin_cases j
  · show ∑ j ∈ Finset.range k, ((Complex.normSq _ : ℝ) : ℂ) = _
    simp [hn]
  · exact h0
  · show ∑ j ∈ Finset.range k, starRingEnd ℂ _ = _
    rw [← map_sum, h0, map_zero]
    rfl
  · show ∑ j ∈ Finset.range k, (1 : ℂ) = k
    simp

/-- The drum meets the line through the centres of its faces in the segment between them. -/
theorem mk_zero_mem_regularDrum_iff {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : 0 < t) :
    .mk 0 t ht ∈ regularDrum k ↔ t ∈ Icc 1 (exp (regularDrumHeight k)) := by
  constructor
  · intro h
    have h1 := mem_Icc_of_mem_regularDrum hk h
    change Complex.normSq 0 + t ^ 2 ∈ _ at h1
    rw [map_zero, zero_add] at h1
    exact ⟨(one_le_sq_iff₀ ht.le).1 h1.1,
      (pow_le_pow_iff_left₀ ht.le (exp_pos _).le two_ne_zero).1 h1.2⟩
  · rintro ⟨h1, h2⟩
    have hζ := (Complex.isPrimitiveRoot_exp k (by omega)).pow_eq_one
    have hE := one_lt_exp_iff.2 (regularDrumHeight_pos hk)
    have hV {r : ℝ} (hr : r = 1 ∨ r = exp (regularDrumHeight k)) :
        !![((k * r ^ 2 : ℝ) : ℂ), 0; 0, k] ∈
          PointedCone.hull ℝ (Sum.elim HermitianModel.toHermitian idealPointMatrix ''
            ((fun z : ℂ => Sum.inr (z : OnePoint ℂ)) '' regularDrumVertices k)) := by
      rw [← sum_idealPointMatrix hk]
      refine sum_mem fun j _ => Submodule.subset_span ⟨_, ⟨_, ?_, rfl⟩, rfl⟩
      have hj : (Complex.exp (2 * π * Complex.I / k) ^ j) ^ k = 1 := by
        rw [pow_right_comm, hζ, one_pow]
      rcases hr with rfl | rfl
      · exact .inl (by rwa [Complex.ofReal_one, one_mul])
      · exact .inr ⟨_, hj, rfl⟩
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    generalize exp (regularDrumHeight k) = E at *
    have hE2 : 0 < E ^ 2 - 1 := by nlinarith
    have ha : 0 ≤ (E ^ 2 - t ^ 2) / (t * k * (E ^ 2 - 1)) :=
      div_nonneg (by nlinarith) (by positivity)
    have hb : 0 ≤ (t ^ 2 - 1) / (t * k * (E ^ 2 - 1)) := div_nonneg (by nlinarith) (by positivity)
    have h := add_mem (Submodule.smul_mem _ (⟨_, ha⟩ : NNReal) (hV (.inl rfl)))
      (Submodule.smul_mem _ (⟨_, hb⟩ : NNReal) (hV (.inr rfl)))
    refine (congrArg (· ∈ PointedCone.hull ℝ _) ?_).mpr h
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    have hk1 : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
    have hE3 : (E : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast hE2.ne'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [HermitianModel.toHermitian] <;> field_simp <;> ring

end Published2.Hyperbolic.DrumSanity
