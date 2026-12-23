import Canon.RingTheory.EuclideanDomain.Gcd
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Complex Matrix

/-- `-3` is a common divisor of `6` and `15` in `ℤ`: non-normalised divisors count.
Catalogue: nt-def-common-divisor-2. -/
theorem isCommonDivisor_neg_three_six_fifteen : IsCommonDivisor (-3 : ℤ) 6 15 :=
  ⟨⟨-2, by norm_num⟩, ⟨-5, by norm_num⟩⟩

/-- `4` divides `8` but not `6`, so it is not a common divisor of `8` and `6`.
Catalogue: nt-def-common-divisor-2. -/
theorem not_isCommonDivisor_four_eight_six : ¬IsCommonDivisor (4 : ℤ) 8 6 := by
  rintro ⟨-, h⟩
  exact absurd h (by decide)

/-- Every element is a common divisor of `0` and `0`.
Catalogue: nt-def-common-divisor-2. -/
theorem isCommonDivisor_zero_zero {α : Type*} [CommMonoidWithZero α] (d : α) :
    IsCommonDivisor d 0 0 :=
  ⟨dvd_zero d, dvd_zero d⟩

/-- In `ℤ[√-3]` the elements `4` and `2(1 + √-3)` have no greatest common divisor.
(`2` and `1 + √-3` are common divisors; a gcd `2e` would have `e ∣ 2`, `e ∣ 1 + √-3` and
`1 + √-3 ∣ 2e`, and the norm `N(e) ∣ 4` leaves no candidate.)
Catalogue: nt-def-greatest-common-divisor-2. -/
theorem not_exists_isGreatestCommonDivisor_zsqrtd_neg_three :
    ¬∃ g : ℤ√(-3), IsGreatestCommonDivisor g 4 (2 * (1 + Zsqrtd.sqrtd)) := by
  rintro ⟨g, ⟨⟨f, hf⟩, ⟨f', hf'⟩⟩, hmax⟩
  have h2 : (2 : ℤ√(-3)) ∣ g := hmax 2 ⟨⟨2, by norm_num⟩, ⟨1 + Zsqrtd.sqrtd, rfl⟩⟩
  have hα : (1 + Zsqrtd.sqrtd : ℤ√(-3)) ∣ g :=
    hmax _ ⟨⟨1 - Zsqrtd.sqrtd, by ext <;> norm_num⟩, ⟨2, by ring⟩⟩
  obtain ⟨e, rfl⟩ := h2
  obtain ⟨h, hh⟩ := hα
  obtain ⟨x, y⟩ := e
  obtain ⟨u, v⟩ := f
  obtain ⟨p, p'⟩ := f'
  obtain ⟨w, w'⟩ := h
  have E1 := congrArg Zsqrtd.re hf
  have E2 := congrArg Zsqrtd.im hf
  have E3 := congrArg Zsqrtd.re hf'
  have E4 := congrArg Zsqrtd.im hf'
  have E5 := congrArg Zsqrtd.re hh
  have E6 := congrArg Zsqrtd.im hh
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_ofNat,
    Zsqrtd.im_ofNat, Zsqrtd.re_one, Zsqrtd.im_one, Zsqrtd.re_sqrtd, Zsqrtd.im_sqrtd,
    Nat.cast_ofNat] at E1 E2 E3 E4 E5 E6
  have A1 : x * u - 3 * y * v = 2 := by linarith
  have A2 : x * v + y * u = 0 := by linarith
  have B1 : x * p - 3 * y * p' = 1 := by linarith
  have B2 : x * p' + y * p = 1 := by linarith
  have C1 : 2 * x = w - 3 * w' := by linarith
  have C2 : 2 * y = w + w' := by linarith
  have N : (x ^ 2 + 3 * y ^ 2) * (u ^ 2 + 3 * v ^ 2) = 4 := by
    have : (x ^ 2 + 3 * y ^ 2) * (u ^ 2 + 3 * v ^ 2)
        = (x * u - 3 * y * v) ^ 2 + 3 * (x * v + y * u) ^ 2 := by ring
    rw [this, A1, A2]; norm_num
  have hpos : 0 < u ^ 2 + 3 * v ^ 2 := by
    rcases (show 0 ≤ u ^ 2 + 3 * v ^ 2 by positivity).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at N; norm_num at N
  have h0 : 0 ≤ x ^ 2 + 3 * y ^ 2 := by positivity
  have hle : x ^ 2 + 3 * y ^ 2 ≤ 4 := by nlinarith
  have hx1 : x ≤ 2 := by nlinarith [sq_nonneg y]
  have hx2 : -2 ≤ x := by nlinarith [sq_nonneg y]
  have hy1 : y ≤ 1 := by nlinarith [sq_nonneg x]
  have hy2 : -1 ≤ y := by nlinarith [sq_nonneg x]
  clear E1 E2 E3 E4 E5 E6 hf hf' hh hmax N hpos h0 hle
  interval_cases x <;> interval_cases y <;> omega

/-- Both `2` and `-2` are greatest common divisors of `6` and `4` in `ℤ`: a gcd is determined only
up to units and is not normalised.
Catalogue: nt-def-greatest-common-divisor-2. -/
theorem isGreatestCommonDivisor_two_and_neg_two_six_four :
    IsGreatestCommonDivisor (2 : ℤ) 6 4 ∧ IsGreatestCommonDivisor (-2 : ℤ) 6 4 := by
  have key : ∀ e : ℤ, IsCommonDivisor e 6 4 → e ∣ 2 := by
    rintro e ⟨h6, h4⟩
    have := dvd_sub h6 h4
    norm_num at this
    exact this
  exact ⟨⟨⟨⟨3, by norm_num⟩, ⟨2, by norm_num⟩⟩, key⟩,
    ⟨⟨⟨-3, by norm_num⟩, ⟨-2, by norm_num⟩⟩, fun e he => dvd_neg.mpr (key e he)⟩⟩

/-- Agreement with Mathlib: in a `GCDMonoid` (`ℤ`, `F[X]`, any UFD), `gcd a b` is a greatest
common divisor of `a` and `b`.
Catalogue: nt-def-greatest-common-divisor-2. -/
theorem isGreatestCommonDivisor_gcd {α : Type*} [CommMonoidWithZero α] [GCDMonoid α]
    (a b : α) : IsGreatestCommonDivisor (gcd a b) a b := by
  refine ⟨⟨gcd_dvd_left a b, gcd_dvd_right a b⟩, ?_⟩
  rintro e ⟨h1, h2⟩
  exact dvd_gcd h1 h2

/-- A Mathlib `EuclideanDomain` whose relation is bounded by an `ℕ`-valued size is a
Euclidean domain in Shoup's sense. -/
theorem isEuclideanDomain_of_euclideanDomain {R : Type*} [EuclideanDomain R] (S : R → ℕ)
    (hS : ∀ a b : R, a ≠ 0 → EuclideanDomain.r a b → S a < S b) : IsEuclideanDomain R := by
  refine ⟨inferInstance, S, fun a b hb => ⟨a / b, a % b, (EuclideanDomain.div_add_mod a b).symm, ?_⟩⟩
  by_cases h : a % b = 0
  · exact Or.inl h
  · exact Or.inr (hS _ _ h (EuclideanDomain.mod_lt a hb))

/-- Examples 16.23, 16.24: `ℤ` (size `|a|`), `F[X]` for a field `F` (size the
degree) and `ℤ[i]` (size the norm) are Euclidean domains.
Catalogue: nt-def-euclidean-domain. -/
theorem isEuclideanDomain_int_gaussianInt_polynomial (F : Type*) [Field F] :
    IsEuclideanDomain ℤ ∧ IsEuclideanDomain GaussianInt ∧ IsEuclideanDomain (Polynomial F) :=
  ⟨isEuclideanDomain_of_euclideanDomain Int.natAbs (fun _ _ _ h => h),
    isEuclideanDomain_of_euclideanDomain (fun z : GaussianInt => z.norm.natAbs)
      (fun _ _ _ h => h),
    isEuclideanDomain_of_euclideanDomain Polynomial.natDegree
      (fun _ _ ha h => Polynomial.natDegree_lt_natDegree ha h)⟩

/-- `ℤ/4` is not a Euclidean domain: it has a size function (units `1`, `2` size `2`), but `2 · 2 = 0`,
so it is not an integral domain.
Catalogue: nt-def-euclidean-domain. -/
theorem not_isEuclideanDomain_zmod_four : ¬IsEuclideanDomain (ZMod 4) := by
  rintro ⟨h, -⟩
  have h2 : (2 : ZMod 4) * 2 = 0 := by decide
  exact absurd (mul_self_eq_zero.mp h2) (by decide)

/-- `ℤ[√-3]` is not a Euclidean domain: in a Euclidean domain a non-zero element of least size in
`{4u + 2(1 + √-3)v}` is a gcd of `4` and `2(1 + √-3)`, which does not exist.
Catalogue: nt-def-euclidean-domain. -/
theorem not_isEuclideanDomain_zsqrtd_neg_three : ¬IsEuclideanDomain (ℤ√(-3)) := by
  classical
  rintro ⟨-, S, hS⟩
  apply not_exists_isGreatestCommonDivisor_zsqrtd_neg_three
  have key : ∀ a b : ℤ√(-3), a ≠ 0 → ∃ g, IsGreatestCommonDivisor g a b := by
    intro a b ha
    have hex : ∃ n, ∃ u v : ℤ√(-3), a * u + b * v ≠ 0 ∧ S (a * u + b * v) = n :=
      ⟨_, 1, 0, by simpa using ha, rfl⟩
    obtain ⟨u, v, hne, hn⟩ := Nat.find_spec hex
    have hdvd : ∀ x y : ℤ√(-3), a * u + b * v ∣ a * x + b * y := by
      intro x y
      obtain ⟨q, r, hqr, hr⟩ := hS (a * x + b * y) (a * u + b * v) hne
      by_cases h0 : r = 0
      · exact ⟨q, by rw [hqr, h0, add_zero]⟩
      · have hr' : r = a * (x - u * q) + b * (y - v * q) := by linear_combination -hqr
        have hlt : S r < Nat.find hex := by
          rcases hr with hr | hr
          · exact absurd hr h0
          · rwa [hn] at hr
        exact absurd ⟨x - u * q, y - v * q, by rw [← hr']; exact h0, by rw [← hr']⟩
          (Nat.find_min hex hlt)
    refine ⟨a * u + b * v, ⟨by simpa using hdvd 1 0, by simpa using hdvd 0 1⟩, ?_⟩
    rintro e ⟨hea, heb⟩
    exact dvd_add (dvd_mul_of_dvd_left hea u) (dvd_mul_of_dvd_left heb v)
  refine key 4 _ fun h4 => ?_
  have := congrArg Zsqrtd.re h4
  norm_num at this

/-- `ω = (-1 + √-3)/2` is a primitive cube root of unity: `ω² + ω + 1 = 0`, `ω³ = 1`, `ω ≠ 1`.
Catalogue: nt-def-eisenstein-integers. -/
theorem eisensteinOmega_primitive :
    eisensteinOmega ^ 2 + eisensteinOmega + 1 = 0 ∧ eisensteinOmega ^ 3 = 1 ∧
      eisensteinOmega ≠ 1 := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hq : eisensteinOmega ^ 2 + eisensteinOmega + 1 = 0 := by
    unfold eisensteinOmega
    linear_combination (I ^ 2 / 4) * h3 + (3 / 4 : ℂ) * Complex.I_sq
  refine ⟨hq, by linear_combination (eisensteinOmega - 1) * hq, fun h => ?_⟩
  have := congrArg Complex.re h
  norm_num [eisensteinOmega] at this

/-- The set `{a + bω : a, b ∈ ℤ}`, a subring of `ℂ` since `ω² = -1 - ω`. -/
noncomputable def eisensteinLattice : Subring ℂ where
  carrier := {z | ∃ a b : ℤ, z = a + b * eisensteinOmega}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a * c - b * d, a * d + b * c - b * d, ?_⟩
    push_cast
    linear_combination ((b : ℂ) * d) * eisensteinOmega_primitive.1
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩

/-- Every `a + bω` with `a, b ∈ ℤ` is an Eisenstein integer (in particular `√-3 = 1 + 2ω`).
Catalogue: nt-def-eisenstein-integers. -/
theorem intCast_add_mul_eisensteinOmega_mem (a b : ℤ) :
    (a + b * eisensteinOmega : ℂ) ∈ eisensteinIntegers :=
  Subring.add_mem _ (intCast_mem _ a)
    (Subring.mul_mem _ (intCast_mem _ b) (Subring.subset_closure (Set.mem_singleton _)))

/-- `1/2` is not an Eisenstein integer: `ℤ[ω]` is a ring of integers, not the field `ℚ(ω)`.
Catalogue: nt-def-eisenstein-integers. -/
theorem half_not_mem_eisensteinIntegers : (1 / 2 : ℂ) ∉ eisensteinIntegers := by
  intro h
  have hle : eisensteinIntegers ≤ eisensteinLattice :=
    Subring.closure_le.mpr (Set.singleton_subset_iff.mpr
      (show ∃ a b : ℤ, eisensteinOmega = a + b * eisensteinOmega from ⟨0, 1, by simp⟩))
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, (1 / 2 : ℂ) = a + b * eisensteinOmega := hle h
  have hre_ω : eisensteinOmega.re = -1 / 2 := by simp [eisensteinOmega]
  have him_ω : eisensteinOmega.im = Real.sqrt 3 / 2 := by simp [eisensteinOmega]
  have hre := congrArg Complex.re hab
  have him := congrArg Complex.im hab
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re,
    Complex.one_im, hre_ω, him_ω] at hre him
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hb0 : (b : ℝ) * Real.sqrt 3 = 0 := by linarith
  rcases mul_eq_zero.mp hb0 with hb | hb
  · rw [hb] at hre
    have h2 : ((2 * a : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have : 2 * a = 1 := by exact_mod_cast h2
    omega
  · exact absurd hb hs.ne'

/-- `det Mᵢ = (-1)ⁱ` for every quotient sequence, the matrix form of
`sᵢ tᵢ₊₁ - tᵢ sᵢ₊₁ = (-1)ⁱ` (Theorem 4.3 (ii)).
Catalogue: nt-con-continuant-recurrence-matrix-for-the-euclidean-algorithm. -/
theorem det_euclidContinuant {R : Type*} [CommRing R] (q : ℕ → R) (i : ℕ) :
    (euclidContinuant q i).det = (-1) ^ i := by
  induction i with
  | zero => simp [euclidContinuant]
  | succ i ih =>
    rw [euclidContinuant, det_mul, ih, euclidStep, det_fin_two_of]
    ring

/-- The quotients `2, 1, 6` of the Euclidean algorithm on `(100, 35)`
(`100 = 35·2 + 30`, `35 = 30·1 + 5`, `30 = 5·6 + 0`). -/
def quotientsHundredThirtyFive (i : ℕ) : ℤ :=
  if i = 1 then 2 else if i = 2 then 1 else if i = 3 then 6 else 0

/-- The Euclidean algorithm on `(100, 35)`: `M₃ = [[s₃, t₃], [s₄, t₄]] = [[-1, 3], [7, -20]]` and
`M₃ (100, 35)ᵀ = (r₃, r₄)ᵀ = (5, 0)ᵀ`, so `gcd(100, 35) = 5 = -1·100 + 3·35`.
Catalogue: nt-con-continuant-recurrence-matrix-for-the-euclidean-algorithm. -/
theorem euclidContinuant_hundred_thirtyFive :
    euclidContinuant quotientsHundredThirtyFive 3 = !![-1, 3; 7, -20] ∧
      euclidContinuant quotientsHundredThirtyFive 3 *ᵥ ![100, 35] = ![5, 0] := by
  have hM : euclidContinuant quotientsHundredThirtyFive 3 = !![-1, 3; 7, -20] := by
    simp only [euclidContinuant, euclidStep, quotientsHundredThirtyFive, mul_one]
    rw [mul_fin_two, mul_fin_two]
    norm_num
  refine ⟨hM, ?_⟩
  rw [hM]
  ext k
  fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- Row recursion: row `0` of `Mᵢ₊₁` is row `1` of `Mᵢ`, and row `1` of `Mᵢ₊₁` is
row `0` of `Mᵢ` minus `qᵢ₊₁` times row `1` (`sᵢ₊₁ = sᵢ₋₁ - sᵢ qᵢ`, likewise `t`).
Catalogue: nt-con-continuant-recurrence-matrix-for-the-euclidean-algorithm. -/
theorem euclidContinuant_succ_rows {R : Type*} [CommRing R] (q : ℕ → R) (i : ℕ) :
    euclidContinuant q (i + 1) 0 = euclidContinuant q i 1 ∧
      euclidContinuant q (i + 1) 1 = euclidContinuant q i 0 - q (i + 1) • euclidContinuant q i 1 := by
  constructor
  · ext j; simp [euclidContinuant, euclidStep, mul_apply, Fin.sum_univ_two]
  · ext j; simp [euclidContinuant, euclidStep, mul_apply, Fin.sum_univ_two]; ring

/-- The characterisation: if `d ∣ a`, `d ∣ b`, `d ≠ 0`, `as + bt = d`, `r ≠ i`, `C r j = [a]` and
`C i j = [b]`, then after the rotation `C r j = [d]` and `C i j = [0]`.
Catalogue: nt-con-rotation-bezout-two-row-elimination-step-mod-an-integer. -/
theorem bezoutRotation_apply_pivot {m n : Type*} [DecidableEq m] {ℓ : ℕ} (a b d s t : ℤ)
    (hda : d ∣ a) (hdb : d ∣ b) (hd : d ≠ 0) (hst : a * s + b * t = d) {r i : m} (hri : r ≠ i)
    (C : Matrix m n (ZMod ℓ)) (j : n) (hCr : C r j = a) (hCi : C i j = b) :
    bezoutRotation a b d s t r i C r j = d ∧ bezoutRotation a b d s t r i C i j = 0 := by
  obtain ⟨a', rfl⟩ := hda
  obtain ⟨b', rfl⟩ := hdb
  unfold bezoutRotation
  constructor
  · rw [updateRow_ne hri, updateRow_self]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hCr, hCi]
    have := congrArg (Int.cast : ℤ → ZMod ℓ) hst
    push_cast at this ⊢
    linear_combination this
  · rw [updateRow_self]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hCr, hCi, Int.mul_ediv_cancel_left _ hd]
    push_cast
    ring

/-- A concrete rotation over `ℤ/7` with `a = 4`, `b = 6`, `d = 2`, `s = -1`, `t = 1`:
`[[4, 1], [6, 1]] ↦ [[2, 0], [0, 6]]` (the second row is `-3·(4, 1) + 2·(6, 1) = (0, -1)`).
Catalogue: nt-con-rotation-bezout-two-row-elimination-step-mod-an-integer. -/
theorem bezoutRotation_four_six_mod_seven :
    bezoutRotation 4 6 2 (-1) 1 0 1 (!![4, 1; 6, 1] : Matrix (Fin 2) (Fin 2) (ZMod 7)) =
      !![2, 0; 0, 6] := by
  decide
