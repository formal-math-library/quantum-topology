/-
Tests for the Chebyshev–Frobenius homomorphism of a surface.
-/
import Canon.Skein.ChebyshevFrobeniusHom
import Canon.Skein.ChebyshevFrobeniusB.Sanity
import Canon.Lemmas.Skein.AlgebraAugmentation
import Canon.Lemmas.Skein.AlgebraCharacters
import Canon.Lemmas.Skein.Chebyshev
import Canon.Lemmas.Skein.CurveClassProduct
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.MulticurveBasis
import Canon.Lemmas.Skein.PuncturedPlaneScalar
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for `Skein.IsChebyshevFrobeniusHom`

* The numbers: `m = n / gcd n 4` for `ζ` of order `n`; `m = 1`, `ε = ζ` and `T_1 = X` when
  `ζ ^ 4 = 1`; `ε = -1` when `n ≡ 2 (mod 4)`; the values at primitive third, sixth and eighth
  roots of unity; `ε ^ 4 = 1`; `T_m (x + x⁻¹) = x ^ m + x⁻¹ ^ m`; the value of a trivial loop,
  `T_m (-(ζ² + ζ⁻²)) = -(ε² + ε⁻²)`; the values `m = 0`, `ε = 1` away from the roots of unity.
* Agreement with `Skein.IsChebyshevFrobenius`: a homomorphism of algebras which threads `T_m`
  along every framed link is a Chebyshev–Frobenius homomorphism.
* The example `ζ ^ 4 = 1`: the identity.
* On a Hausdorff surface the simple loops are the smooth simple closed curves of
  `Surface.IsSmoothSimpleClosedCurve`, and there is at most one Chebyshev–Frobenius
  homomorphism.
* At a primitive sixth root of unity: the augmentation takes the value `T_3 (1) = -2` on the
  image of every simple loop; on the punctured plane the homomorphism of algebras
  `L ↦ (-2) ^ (number of components of L)` is not a Chebyshev–Frobenius homomorphism.
-/

namespace Skein.ChebyshevFrobeniusHomSanity

open Polynomial Set
open scoped Manifold ContDiff

/-! ### The order `m`, the parameter `ε` and the polynomial `T_m` -/

/-- The number `m` is `n / gcd n 4`, where `n` is the order of `ζ`. -/
theorem chebyshevFrobeniusOrder_eq_div_gcd (ζ : ℂˣ) :
    IsChebyshevFrobeniusHom.order ζ = orderOf ζ / Nat.gcd (orderOf ζ) 4 :=
  orderOf_pow' ζ (by norm_num)

/-- For a primitive `n`-th root of unity `ζ` the number `m` is `n / gcd n 4`. -/
theorem chebyshevFrobeniusOrder_of_isPrimitiveRoot {ζ : ℂˣ} {n : ℕ} (h : IsPrimitiveRoot ζ n) :
    IsChebyshevFrobeniusHom.order ζ = n / Nat.gcd n 4 := by
  rw [chebyshevFrobeniusOrder_eq_div_gcd, ← h.eq_orderOf]

/-- If `ζ ^ 4 = 1`, that is for `ζ` one of `1`, `-1`, `i`, `-i`, then `m = 1`. -/
theorem chebyshevFrobeniusOrder_of_pow_four {ζ : ℂˣ} (h : ζ ^ 4 = 1) :
    IsChebyshevFrobeniusHom.order ζ = 1 := by
  rw [IsChebyshevFrobeniusHom.order, h, orderOf_one]

/-- If `ζ ^ 4 = 1` then `ε = ζ`. -/
theorem chebyshevFrobeniusParameter_of_pow_four {ζ : ℂˣ} (h : ζ ^ 4 = 1) :
    IsChebyshevFrobeniusHom.parameter ζ = ζ := by
  rw [IsChebyshevFrobeniusHom.parameter, chebyshevFrobeniusOrder_of_pow_four h, one_pow, pow_one]

/-- If `ζ ^ 4 = 1` then the polynomial is `T_1 = X`. -/
theorem chebyshevFrobeniusPolynomial_of_pow_four {ζ : ℂˣ} (h : ζ ^ 4 = 1) :
    IsChebyshevFrobeniusHom.polynomial ζ = X := by
  rw [IsChebyshevFrobeniusHom.polynomial, chebyshevFrobeniusOrder_of_pow_four h, Nat.cast_one,
    Chebyshev.C_one]

/-- For a primitive sixth root of unity `m = 3`. -/
theorem chebyshevFrobeniusOrder_of_isPrimitiveRoot_six {ζ : ℂˣ} (h : IsPrimitiveRoot ζ 6) :
    IsChebyshevFrobeniusHom.order ζ = 3 := by
  rw [chebyshevFrobeniusOrder_of_isPrimitiveRoot h]
  rfl

/-- For a primitive sixth root of unity `ε = ζ ^ 9 = -1`. -/
theorem chebyshevFrobeniusParameter_of_isPrimitiveRoot_six {ζ : ℂˣ} (h : IsPrimitiveRoot ζ 6) :
    IsChebyshevFrobeniusHom.parameter ζ = -1 := by
  rw [IsChebyshevFrobeniusHom.parameter, chebyshevFrobeniusOrder_of_isPrimitiveRoot_six h]
  have h6 : ζ ^ 6 = 1 := h.pow_eq_one
  have h3 : ζ ^ 3 ≠ 1 := fun h3 => by
    have := (h.pow_eq_one_iff_dvd 3).1 h3
    omega
  have hsq : (ζ ^ 3) * (ζ ^ 3) = 1 := by rw [← pow_add]; exact h6
  have h9 : ζ ^ 3 ^ 2 = ζ ^ 3 := by
    rw [show (3 : ℕ) ^ 2 = 6 + 3 by norm_num, pow_add, h6, one_mul]
  rw [h9]
  apply Units.ext
  have hsq' : ((ζ ^ 3 : ℂˣ) : ℂ) * ((ζ ^ 3 : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul, hsq, Units.val_one]
  rcases mul_self_eq_one_iff.1 hsq' with h1 | h1
  · exact absurd (Units.ext (by rw [h1, Units.val_one])) h3
  · rw [h1, Units.val_neg, Units.val_one]

/-- For a primitive sixth root of unity the polynomial is `T_3 = X ^ 3 - 3 X`. -/
theorem chebyshevFrobeniusPolynomial_of_isPrimitiveRoot_six {ζ : ℂˣ} (h : IsPrimitiveRoot ζ 6) :
    IsChebyshevFrobeniusHom.polynomial ζ = X ^ 3 - 3 * X := by
  rw [IsChebyshevFrobeniusHom.polynomial, chebyshevFrobeniusOrder_of_isPrimitiveRoot_six h]
  have h3 := Chebyshev.C_add_two ℂ 1
  rw [show (1 : ℤ) + 2 = ((3 : ℕ) : ℤ) by norm_num, show (1 : ℤ) + 1 = 2 by norm_num,
    Chebyshev.C_two, Chebyshev.C_one] at h3
  rw [h3]
  ring

/-- For a primitive eighth root of unity `m = 2`. -/
theorem chebyshevFrobeniusOrder_of_isPrimitiveRoot_eight {ζ : ℂˣ} (h : IsPrimitiveRoot ζ 8) :
    IsChebyshevFrobeniusHom.order ζ = 2 := by
  rw [chebyshevFrobeniusOrder_of_isPrimitiveRoot h]
  rfl

/-- For a primitive eighth root of unity `ε = ζ ^ 4 = -1`. -/
theorem chebyshevFrobeniusParameter_of_isPrimitiveRoot_eight {ζ : ℂˣ} (h : IsPrimitiveRoot ζ 8) :
    IsChebyshevFrobeniusHom.parameter ζ = -1 := by
  rw [IsChebyshevFrobeniusHom.parameter, chebyshevFrobeniusOrder_of_isPrimitiveRoot_eight h]
  have h8 : ζ ^ 8 = 1 := h.pow_eq_one
  have h4 : ζ ^ 4 ≠ 1 := fun h4 => by
    have := (h.pow_eq_one_iff_dvd 4).1 h4
    omega
  have hsq : (ζ ^ 4) * (ζ ^ 4) = 1 := by rw [← pow_add]; exact h8
  rw [show (2 : ℕ) ^ 2 = 4 by norm_num]
  apply Units.ext
  have hsq' : ((ζ ^ 4 : ℂˣ) : ℂ) * ((ζ ^ 4 : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul, hsq, Units.val_one]
  rcases mul_self_eq_one_iff.1 hsq' with h1 | h1
  · exact absurd (Units.ext (by rw [h1, Units.val_one])) h4
  · rw [h1, Units.val_neg, Units.val_one]

/-- For a primitive eighth root of unity the polynomial is `T_2 = X ^ 2 - 2`. -/
theorem chebyshevFrobeniusPolynomial_of_isPrimitiveRoot_eight {ζ : ℂˣ} (h : IsPrimitiveRoot ζ 8) :
    IsChebyshevFrobeniusHom.polynomial ζ = X ^ 2 - 2 := by
  rw [IsChebyshevFrobeniusHom.polynomial, chebyshevFrobeniusOrder_of_isPrimitiveRoot_eight h,
    Nat.cast_ofNat, Chebyshev.C_two]

/-- For a primitive cube root of unity `m = 3` and `ε = ζ ^ 9 = 1`. -/
theorem chebyshevFrobeniusParameter_of_isPrimitiveRoot_three {ζ : ℂˣ} (h : IsPrimitiveRoot ζ 3) :
    IsChebyshevFrobeniusHom.order ζ = 3 ∧ IsChebyshevFrobeniusHom.parameter ζ = 1 := by
  have hm : IsChebyshevFrobeniusHom.order ζ = 3 := by
    rw [chebyshevFrobeniusOrder_of_isPrimitiveRoot h]
    rfl
  refine ⟨hm, ?_⟩
  rw [IsChebyshevFrobeniusHom.parameter, hm, show (3 : ℕ) ^ 2 = 3 * 3 by norm_num, pow_mul,
    h.pow_eq_one, one_pow]

/-- **The example `n ≡ 2 (mod 4)`.**  For a root of unity `ζ` whose order `n` is twice an odd
number, `m = n / 2` is odd and `ε = -1`: the Chebyshev–Frobenius homomorphism starts from the
skein algebra at `-1`. -/
theorem chebyshevFrobeniusParameter_of_orderOf_mod_four {ζ : ℂˣ} (h : orderOf ζ % 4 = 2) :
    IsChebyshevFrobeniusHom.order ζ = orderOf ζ / 2 ∧ IsChebyshevFrobeniusHom.parameter ζ = -1 := by
  have hgcd : Nat.gcd (orderOf ζ) 4 = 2 := by
    rw [Nat.gcd_comm, Nat.gcd_rec, h]
    rfl
  have hm : IsChebyshevFrobeniusHom.order ζ = orderOf ζ / 2 := by
    rw [chebyshevFrobeniusOrder_eq_div_gcd, hgcd]
  refine ⟨hm, ?_⟩
  have hodd : Odd (orderOf ζ / 2) := by
    rw [Nat.odd_iff]
    omega
  have hpow : ζ ^ (orderOf ζ / 2) * ζ ^ (orderOf ζ / 2) = 1 := by
    rw [← pow_add, show orderOf ζ / 2 + orderOf ζ / 2 = orderOf ζ by omega]
    exact pow_orderOf_eq_one ζ
  have hne : ζ ^ (orderOf ζ / 2) ≠ 1 := fun h1 => by
    have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h1)
    omega
  have hneg : ζ ^ (orderOf ζ / 2) = -1 := by
    apply Units.ext
    have hsq : ((ζ ^ (orderOf ζ / 2) : ℂˣ) : ℂ) * ((ζ ^ (orderOf ζ / 2) : ℂˣ) : ℂ) = 1 := by
      rw [← Units.val_mul, hpow, Units.val_one]
    rcases mul_self_eq_one_iff.1 hsq with h1 | h1
    · exact absurd (Units.ext (by rw [h1, Units.val_one])) hne
    · rw [h1, Units.val_neg, Units.val_one]
  rw [IsChebyshevFrobeniusHom.parameter, hm, sq, pow_mul, hneg, hodd.neg_one_pow]

/-- The complex numbers have a primitive sixth root of unity. -/
theorem exists_isPrimitiveRoot_six : ∃ ζ : ℂˣ, IsPrimitiveRoot ζ 6 := by
  have h := Complex.isPrimitiveRoot_exp 6 (by norm_num)
  exact ⟨(h.isUnit (by norm_num)).unit, IsPrimitiveRoot.coe_units_iff.1 (by simpa using h)⟩

/-- A primitive sixth root of unity `ζ` satisfies `ζ + ζ⁻¹ = 1`. -/
theorem add_inv_of_isPrimitiveRoot_six {ζ : ℂˣ} (h : IsPrimitiveRoot ζ 6) :
    (ζ : ℂ) + ((ζ⁻¹ : ℂˣ) : ℂ) = 1 := by
  have h6 : (ζ : ℂ) ^ 6 = 1 := by
    rw [← Units.val_pow_eq_pow_val, h.pow_eq_one, Units.val_one]
  have h2 : (ζ : ℂ) ^ 2 ≠ 1 := fun h2 => by
    have := (h.pow_eq_one_iff_dvd 2).1
      (Units.ext (by rw [Units.val_pow_eq_pow_val, h2, Units.val_one]))
    omega
  have h3 : (ζ : ℂ) ^ 3 ≠ 1 := fun h3 => by
    have := (h.pow_eq_one_iff_dvd 3).1
      (Units.ext (by rw [Units.val_pow_eq_pow_val, h3, Units.val_one]))
    omega
  have hz : (ζ : ℂ) * ((ζ⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv ζ
  have hfac : ((ζ : ℂ) ^ 3 - 1) * (((ζ : ℂ) + 1) * ((ζ : ℂ) ^ 2 - ζ + 1)) = 0 := by
    linear_combination h6
  have hq : (ζ : ℂ) ^ 2 - ζ + 1 = 0 := by
    rcases mul_eq_zero.1 hfac with h | h
    · exact absurd (sub_eq_zero.1 h) h3
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd (by linear_combination ((ζ : ℂ) - 1) * h) h2
      · exact h
  linear_combination ((ζ⁻¹ : ℂˣ) : ℂ) * hq - ((ζ : ℂ) - 1) * hz

/-- The parameter `ε` is always a fourth root of unity. -/
theorem chebyshevFrobeniusParameter_pow_four (ζ : ℂˣ) :
    IsChebyshevFrobeniusHom.parameter ζ ^ 4 = 1 := by
  rw [IsChebyshevFrobeniusHom.parameter, IsChebyshevFrobeniusHom.order, ← pow_mul, sq,
    show orderOf (ζ ^ 4) * orderOf (ζ ^ 4) * 4 = 4 * orderOf (ζ ^ 4) * orderOf (ζ ^ 4) by ring,
    pow_mul, pow_mul, pow_orderOf_eq_one, one_pow]

/-- For a unit `ζ` that is not a root of unity, `m = 0` and `ε = 1`: the values of Mathlib's
order for elements of infinite order. -/
theorem chebyshevFrobeniusOrder_of_not_isOfFinOrder {ζ : ℂˣ} (h : ¬ IsOfFinOrder ζ) :
    IsChebyshevFrobeniusHom.order ζ = 0 ∧ IsChebyshevFrobeniusHom.parameter ζ = 1 := by
  have hm : IsChebyshevFrobeniusHom.order ζ = 0 :=
    orderOf_eq_zero fun h4 => h (h4.of_pow (by norm_num))
  exact ⟨hm, by rw [IsChebyshevFrobeniusHom.parameter, hm, zero_pow (by norm_num), pow_zero]⟩

/-- The polynomial is characterised by `T_m (x + x⁻¹) = x ^ m + x⁻¹ ^ m`. -/
theorem eval_chebyshevFrobeniusPolynomial_add_inv (ζ : ℂˣ) {x : ℂ} (hx : x ≠ 0) :
    (IsChebyshevFrobeniusHom.polynomial ζ).eval (x + x⁻¹) =
      x ^ IsChebyshevFrobeniusHom.order ζ + x⁻¹ ^ IsChebyshevFrobeniusHom.order ζ :=
  Chebyshev.eval_C_add_of_mul_eq_one (mul_inv_cancel₀ hx) _

/-- **The value of a trivial loop.**  In the skein algebra at a parameter `A` a loop bounding a
disc has the class `-(A² + A⁻²)`.  For a root of unity `ζ` the polynomial `T_m` sends this
number for `A = ζ` to this number for `A = ε`: `T_m (-(ζ² + ζ⁻²)) = -(ε² + ε⁻²)`, as it must if
a homomorphism of algebras is to send the class of every simple loop `α` to `T_m (α)`. -/
theorem eval_chebyshevFrobeniusPolynomial_trivialLoop {ζ : ℂˣ} (hζ : IsOfFinOrder ζ) :
    (IsChebyshevFrobeniusHom.polynomial ζ).eval (-((ζ : ℂ) ^ 2 + ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2)) =
      -(((IsChebyshevFrobeniusHom.parameter ζ : ℂˣ) : ℂ) ^ 2 +
        (((IsChebyshevFrobeniusHom.parameter ζ)⁻¹ : ℂˣ) : ℂ) ^ 2) := by
  have hmpos : 0 < IsChebyshevFrobeniusHom.order ζ := orderOf_pos_iff.2 hζ.pow
  have hpow : (ζ ^ 4) ^ IsChebyshevFrobeniusHom.order ζ = 1 := pow_orderOf_eq_one _
  generalize hm : IsChebyshevFrobeniusHom.order ζ = m at hmpos hpow
  have hodd : ζ ^ (2 * m) = 1 → Odd m := by
    intro h1
    by_contra hne
    rw [Nat.not_odd_iff_even] at hne
    obtain ⟨k, hk⟩ := hne
    have h4 : (ζ ^ 4) ^ k = 1 := by
      rw [← pow_mul, show 4 * k = 2 * m by omega]
      exact h1
    have hdvd : m ∣ k := by
      rw [← hm]
      exact orderOf_dvd_of_pow_eq_one h4
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hzz : (ζ : ℂ) * ((ζ⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv ζ
  have hS : (ζ : ℂ) ^ (2 * m) * (ζ : ℂ) ^ (2 * m) = 1 := by
    rw [← pow_add, show 2 * m + 2 * m = 4 * m by ring, pow_mul, ← Units.val_pow_eq_pow_val,
      ← Units.val_pow_eq_pow_val, hpow, Units.val_one]
  have hSi : (ζ : ℂ) ^ (2 * m) * ((ζ⁻¹ : ℂˣ) : ℂ) ^ (2 * m) = 1 := by
    rw [← mul_pow, hzz, one_pow]
  have hab : -(ζ : ℂ) ^ 2 * -((ζ⁻¹ : ℂˣ) : ℂ) ^ 2 = 1 := by
    rw [neg_mul_neg, ← mul_pow, hzz, one_pow]
  have hE : ((IsChebyshevFrobeniusHom.parameter ζ : ℂˣ) : ℂ) ^ 2 = ((ζ : ℂ) ^ (2 * m)) ^ m := by
    rw [IsChebyshevFrobeniusHom.parameter, hm, Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul]
    congr 1
    ring
  have hEi : (((IsChebyshevFrobeniusHom.parameter ζ)⁻¹ : ℂˣ) : ℂ) ^ 2 =
      (((ζ⁻¹ : ℂˣ) : ℂ) ^ (2 * m)) ^ m := by
    rw [IsChebyshevFrobeniusHom.parameter, hm, ← inv_pow, Units.val_pow_eq_pow_val, ← pow_mul,
      ← pow_mul]
    congr 1
    ring
  rw [IsChebyshevFrobeniusHom.polynomial, hm, neg_add,
    Chebyshev.eval_C_add_of_mul_eq_one hab, hE, hEi, neg_pow, neg_pow (((ζ⁻¹ : ℂˣ) : ℂ) ^ 2),
    ← pow_mul, ← pow_mul]
  rcases mul_self_eq_one_iff.1 hS with h1 | h1
  · have hi : ((ζ⁻¹ : ℂˣ) : ℂ) ^ (2 * m) = 1 := by rw [h1, one_mul] at hSi; exact hSi
    have ho : Odd m := hodd (Units.ext (by rw [Units.val_pow_eq_pow_val, h1, Units.val_one]))
    rw [h1, hi, ho.neg_one_pow]
    norm_num
  · have hi : ((ζ⁻¹ : ℂˣ) : ℂ) ^ (2 * m) = -1 := by
      rw [h1] at hSi
      linear_combination -hSi
    rw [h1, hi]
    ring

/-! ### The homomorphism -/

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : Manifold.Orientation I F} {ζ : ℂˣ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The image of a link with one component is the image of its component run through with
period `1`. -/
theorem carrier_eq_range_unitCurve (K : Knot.Link I F 1) :
    K.carrier = range (unitCurve K 0) := by
  rw [← iUnion_range_unitCurve]
  exact iSup_unique _

/-- **Agreement with `Skein.IsChebyshevFrobenius`.**  An algebra homomorphism from the skein
algebra at `ε` to the skein algebra at `ζ` which threads the polynomial `T_m` along every framed
link of the thickened surface is a Chebyshev–Frobenius homomorphism: threading `T_m` along the
vertical band over a simple loop `α` gives `T_m (α)`. -/
theorem isChebyshevFrobeniusHom_of_isChebyshevFrobenius [T2Space F] (hζ : IsOfFinOrder ζ)
    {Ch : SkeinAlgebra o ℂ (IsChebyshevFrobeniusHom.parameter ζ) →ₐ[ℂ] SkeinAlgebra o ℂ ζ}
    (h : IsChebyshevFrobenius (IsChebyshevFrobeniusHom.order ζ) Ch.toLinearMap) :
    IsChebyshevFrobeniusHom o ζ Ch := by
  refine ⟨hζ, fun K hK => ?_⟩
  rw [carrier_eq_range_unitCurve]
  exact ChebyshevFrobeniusSanity.map_curveClass h (contMDiff_unitCurve K 0)
    (periodic_unitCurve K 0) (mfderiv_unitCurve_ne_zero K 0)
    (fun t t' e => (unitCurve_eq_imp K e).2) (fun t => hK _)

/-- A linear map from the skein algebra at `ε` to the skein algebra at `ζ` which threads the
polynomial `T_m` along every framed link is the underlying map of a Chebyshev–Frobenius
homomorphism. -/
theorem exists_isChebyshevFrobeniusHom_of_isChebyshevFrobenius [T2Space F] (hζ : IsOfFinOrder ζ)
    {f : SkeinAlgebra o ℂ (IsChebyshevFrobeniusHom.parameter ζ) →ₗ[ℂ] SkeinAlgebra o ℂ ζ}
    (h : IsChebyshevFrobenius (IsChebyshevFrobeniusHom.order ζ) f) :
    ∃ Ch : SkeinAlgebra o ℂ (IsChebyshevFrobeniusHom.parameter ζ) →ₐ[ℂ] SkeinAlgebra o ℂ ζ,
      IsChebyshevFrobeniusHom o ζ Ch ∧ ∀ x, Ch x = f x := by
  obtain ⟨Ch, hCh⟩ := ChebyshevFrobeniusSanity.exists_algHom_of_isChebyshevFrobenius h
  have hlin : Ch.toLinearMap = f := LinearMap.ext hCh
  exact ⟨Ch, isChebyshevFrobeniusHom_of_isChebyshevFrobenius hζ (hlin ▸ h), hCh⟩

/-- For equal parameters the identity is a homomorphism of skein algebras which sends the class
of every framed link to its class. -/
theorem exists_algHom_forall_mk [T2Space F] (o : Manifold.Orientation I F) {ε ζ : ℂˣ} (h : ε = ζ) :
    ∃ Ch : SkeinAlgebra o ℂ ε →ₐ[ℂ] SkeinAlgebra o ℂ ζ,
      ∀ L, Ch (SkeinModule.mk (thickenedOrientation o) ℂ ε L) =
        SkeinModule.mk (thickenedOrientation o) ℂ ζ L := by
  subst h
  exact ⟨AlgHom.id ℂ _, fun _ => rfl⟩

/-- **The example `ζ ^ 4 = 1`.**  For `ζ` one of `1`, `-1`, `i`, `-i` one has `m = 1` and
`ε = ζ`, and the identity, which sends the class of every framed link to its class, is a
Chebyshev–Frobenius homomorphism. -/
theorem exists_isChebyshevFrobeniusHom_of_pow_four [T2Space F] (o : Manifold.Orientation I F)
    {ζ : ℂˣ}
    (h : ζ ^ 4 = 1) :
    ∃ Ch : SkeinAlgebra o ℂ (IsChebyshevFrobeniusHom.parameter ζ) →ₐ[ℂ] SkeinAlgebra o ℂ ζ,
      IsChebyshevFrobeniusHom o ζ Ch ∧
        ∀ L, Ch (SkeinModule.mk (thickenedOrientation o) ℂ
            (IsChebyshevFrobeniusHom.parameter ζ) L) =
          SkeinModule.mk (thickenedOrientation o) ℂ ζ L := by
  obtain ⟨Ch, hCh⟩ := exists_algHom_forall_mk o (chebyshevFrobeniusParameter_of_pow_four h)
  refine ⟨Ch, ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, h⟩, fun K _ => ?_⟩, hCh⟩
  rw [chebyshevFrobeniusPolynomial_of_pow_four h, aeval_X]
  exact hCh _

/-- For a unit `ζ` that is not a root of unity no homomorphism is a Chebyshev–Frobenius
homomorphism. -/
theorem not_isChebyshevFrobeniusHom_of_not_isOfFinOrder [T2Space F] (hζ : ¬ IsOfFinOrder ζ)
    (Ch : SkeinAlgebra o ℂ (IsChebyshevFrobeniusHom.parameter ζ) →ₐ[ℂ] SkeinAlgebra o ℂ ζ) :
    ¬ IsChebyshevFrobeniusHom o ζ Ch :=
  fun h => hζ h.1

end Surface

/-! ### Simple loops as links with one component -/

section Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The link with one component traced by a simple closed curve parametrised by the circle:
the curve is injective, and smooth with nowhere vanishing velocity as a function of the
angle. -/
noncomputable def linkOfCircle [IsManifold I ∞ F] [T2Space F]
    (γ : C(Circle, F)) (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) :
    Knot.Link I F 1 where
  toFun _ t := γ (Circle.exp t)
  contMDiff' _ := hsm
  periodic' _ t := by
    show γ (Circle.exp (t + 2 * Real.pi)) = γ (Circle.exp t)
    rw [Circle.exp_add_two_pi]
  mfderiv_ne_zero' _ := hreg
  injective' i j s t h := by
    refine ⟨Subsingleton.elim i j, ?_⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hinj h)
    exact ⟨m, by linarith⟩

/-- The image of the link of a simple closed curve is the image of the curve. -/
theorem carrier_linkOfCircle [IsManifold I ∞ F] [T2Space F]
    (γ : C(Circle, F)) (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) :
    (linkOfCircle γ hinj hsm hreg).carrier = range γ := by
  refine (iSup_unique _).trans (Subset.antisymm ?_ ?_)
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨Complex.arg z, congrArg γ (Circle.exp_arg z)⟩

/-- The link with one component traced by a smooth closed curve of period `1` with nowhere
vanishing velocity which is injective up to its period. -/
noncomputable def linkOfUnitCurve [IsManifold I ∞ F] [T2Space F]
    (γ : ℝ → F) (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hper : ∀ t, γ (t + 1) = γ t) (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) : Knot.Link I F 1 where
  toFun _ s := γ (s / (2 * Real.pi))
  contMDiff' _ := hsm.comp (contDiff_id.div_const _).contMDiff
  periodic' _ s := by
    show γ ((s + 2 * Real.pi) / (2 * Real.pi)) = γ (s / (2 * Real.pi))
    rw [add_div, div_self Real.two_pi_pos.ne', hper]
  mfderiv_ne_zero' _ s := by
    refine Knot.Link.mfderiv_comp_reparam_ne_zero hsm (contDiff_id.div_const (2 * Real.pi)) ?_
      (himm _)
    have hd : HasDerivAt (fun s : ℝ => id s / (2 * Real.pi)) (1 / (2 * Real.pi)) s :=
      (hasDerivAt_id s).div_const _
    rw [hd.deriv]
    exact one_div_ne_zero Real.two_pi_pos.ne'
  injective' i j s t h := by
    refine ⟨Subsingleton.elim i j, ?_⟩
    obtain ⟨k, hk⟩ := hinj _ _ h
    refine ⟨-k, ?_⟩
    have hpi := Real.two_pi_pos.ne'
    field_simp at hk
    push_cast
    linarith

/-- The image of the link of a closed curve of period `1` is the image of the curve. -/
theorem carrier_linkOfUnitCurve [IsManifold I ∞ F] [T2Space F]
    (γ : ℝ → F) (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hper : ∀ t, γ (t + 1) = γ t) (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) :
    (linkOfUnitCurve γ hsm hper himm hinj).carrier = range γ := by
  refine (iSup_unique _).trans (Subset.antisymm ?_ ?_)
  · rintro _ ⟨s, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨t, rfl⟩
    refine ⟨2 * Real.pi * t, ?_⟩
    show γ (2 * Real.pi * t / (2 * Real.pi)) = γ t
    rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

end Links

/-! ### Surfaces: simple loops are the smooth simple closed curves -/

section HalfPlaneSurface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {ζ : ℂˣ}

/-- A continuous linear map from the real line is injective exactly when it is not zero. -/
theorem injective_iff_ne_zero_of_real {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (f : ℝ →L[ℝ] V) : Function.Injective f ↔ f ≠ 0 := by
  constructor
  · rintro h rfl
    exact one_ne_zero (h (show (0 : ℝ →L[ℝ] V) 1 = (0 : ℝ →L[ℝ] V) 0 from rfl))
  · intro h x y hxy
    have h1 : f 1 ≠ 0 := fun h1 => h (ContinuousLinearMap.ext_ring (by rw [h1]; rfl))
    have hx : ∀ r : ℝ, f r = r • f 1 := fun r => by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [hx x, hx y] at hxy
    have h2 : (x - y) • f 1 = 0 := by rw [sub_smul, hxy, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right h1)

/-- **On a surface the simple loops are the smooth simple closed curves.**  For a Hausdorff
surface `F`, a homomorphism is a Chebyshev–Frobenius homomorphism exactly when `ζ` is a root of
unity and the class of every smooth simple closed curve `C` of `F` goes to `T_m (C)`: the
images of the links with one component lying in the interior are the smooth simple closed
curves of `Surface.IsSmoothSimpleClosedCurve`. -/
theorem isChebyshevFrobeniusHom_iff_forall_isSmoothSimpleClosedCurve
    {Ch : SkeinAlgebra o ℂ (IsChebyshevFrobeniusHom.parameter ζ) →ₐ[ℂ] SkeinAlgebra o ℂ ζ} :
    IsChebyshevFrobeniusHom o ζ Ch ↔ IsOfFinOrder ζ ∧
      ∀ C : Set F, Surface.IsSmoothSimpleClosedCurve C →
        Ch (curveClass o ℂ (IsChebyshevFrobeniusHom.parameter ζ) C) =
          aeval (curveClass o ℂ ζ C) (IsChebyshevFrobeniusHom.polynomial ζ) := by
  constructor
  · rintro ⟨hζ, h⟩
    refine ⟨hζ, ?_⟩
    rintro _ ⟨γ, hsm, hper, himm, hinj, hint, rfl⟩
    have himm' : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t ≠ 0 := fun t =>
      (injective_iff_ne_zero_of_real (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t)).1 (himm t)
    have hK := h (linkOfUnitCurve γ hsm hper himm' hinj) (fun t => hint _)
    rwa [carrier_linkOfUnitCurve] at hK
  · rintro ⟨hζ, h⟩
    refine ⟨hζ, fun K hK => ?_⟩
    rw [carrier_eq_range_unitCurve]
    exact h _ ⟨unitCurve K 0, contMDiff_unitCurve K 0, periodic_unitCurve K 0,
      fun t => (injective_iff_ne_zero_of_real
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (unitCurve K 0) t)).2 (mfderiv_unitCurve_ne_zero K 0 t),
      fun t t' e => (unitCurve_eq_imp K e).2, fun t => hK _, rfl⟩

/-- **Uniqueness.**  A surface has at most one Chebyshev–Frobenius homomorphism at a given root
of unity: the classes of the multicurves span the skein algebra at `ε`, the class of a
multicurve is the product of the classes of its curves, and a Chebyshev–Frobenius homomorphism
is prescribed on each of these. -/
theorem isChebyshevFrobeniusHom_unique
    {Ch Ch' : SkeinAlgebra o ℂ (IsChebyshevFrobeniusHom.parameter ζ) →ₐ[ℂ] SkeinAlgebra o ℂ ζ}
    (h : IsChebyshevFrobeniusHom o ζ Ch) (h' : IsChebyshevFrobeniusHom o ζ Ch') : Ch = Ch' := by
  obtain ⟨b, hb⟩ :=
    exists_basis_curveClass_smoothMulticurveClass o ℂ (IsChebyshevFrobeniusHom.parameter ζ)
  refine AlgHom.toLinearMap_injective (b.ext fun c => ?_)
  obtain ⟨C, hC⟩ := c.exists_mem
  obtain ⟨n, k, hk, hd, rfl⟩ := Surface.SmoothMulticurveClass.isSmoothMulticurve_of_mem hC
  rw [hb c _ hC]
  have hcurve := fun i => (hk i).1
  choose γ hsm hper himm hinj hint hrange using hcurve
  have himm' : ∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ i) t ≠ 0 := fun i t =>
    (injective_iff_ne_zero_of_real (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ i) t)).1 (himm i t)
  have hinj' : ∀ i j t t', γ i t = γ j t' → i = j ∧ ∃ l : ℤ, t' = t + l := by
    intro i j t t' e
    have hij : i = j := by
      by_contra hne
      have h1 : γ i t ∈ k i := hrange i ▸ mem_range_self t
      have h2 : γ i t ∈ k j := by
        rw [e]
        exact hrange j ▸ mem_range_self t'
      exact Set.disjoint_left.1 (hd hne) h1 h2
    subst hij
    exact ⟨rfl, hinj i t t' e⟩
  have hU : (⋃ i, k i) = ⋃ i, range (γ i) := iUnion_congr fun i => (hrange i).symm
  rw [hU, curveClass_iUnion_range o ℂ _ hsm hper himm' hinj' hint]
  simp only [AlgHom.toLinearMap_apply, map_list_prod, List.map_ofFn]
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun i => ?_)
  have hi : Surface.IsSmoothSimpleClosedCurve (range (γ i)) := hrange i ▸ (hk i).1
  exact ((isChebyshevFrobeniusHom_iff_forall_isSmoothSimpleClosedCurve.1 h).2 _ hi).trans
    ((isChebyshevFrobeniusHom_iff_forall_isSmoothSimpleClosedCurve.1 h').2 _ hi).symm

end HalfPlaneSurface

/-! ### A value, and a homomorphism which is not the Chebyshev–Frobenius homomorphism -/

section Value

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : Manifold.Orientation I F} {ζ : ℂˣ}

/-- **A value at a primitive sixth root of unity.**  There `ζ + ζ⁻¹ = 1`, `m = 3`, `ε = -1` and
`T_3 = X ^ 3 - 3 X`.  The augmentation of the skein algebra at `ζ`, which is `1` on the class of
every framed link, takes the value `T_3 (1) = -2` on the image of the class of every simple loop
under a Chebyshev–Frobenius homomorphism. -/
theorem augmentation_apply_curveClass_of_isPrimitiveRoot_six [T2Space F] (h6 : IsPrimitiveRoot ζ 6)
    (hA : (ζ : ℂ) + ((ζ⁻¹ : ℂˣ) : ℂ) = 1)
    {Ch : SkeinAlgebra o ℂ (IsChebyshevFrobeniusHom.parameter ζ) →ₐ[ℂ] SkeinAlgebra o ℂ ζ}
    (h : IsChebyshevFrobeniusHom o ζ Ch) (K : Knot.Link I F 1)
    (hK : ∀ t, I.IsInteriorPoint (K 0 t)) :
    SkeinAlgebra.augmentation o ℂ ζ hA
      (Ch (curveClass o ℂ (IsChebyshevFrobeniusHom.parameter ζ) K.carrier)) = -2 := by
  have h1 : SkeinAlgebra.augmentation o ℂ ζ hA (curveClass o ℂ ζ K.carrier) = 1 :=
    SkeinAlgebra.augmentation_mk o ℂ ζ hA _
  rw [h.2 K hK, chebyshevFrobeniusPolynomial_of_isPrimitiveRoot_six h6, ← aeval_algHom_apply,
    h1]
  simp only [map_sub, map_mul, map_pow, aeval_X, one_pow, map_ofNat]
  norm_num

/-- No power of `-2` is `2`. -/
theorem neg_two_pow_ne_two (k : ℕ) : (-2 : ℂ) ^ k ≠ 2 := by
  intro h
  have hz : (-2 : ℤ) ^ k = 2 := by exact_mod_cast h
  match k, hz with
  | 0, hz => norm_num at hz
  | 1, hz => norm_num at hz
  | k + 2, hz =>
    have h4 : (4 : ℤ) ∣ (-2) ^ (k + 2) := ⟨(-2) ^ k, by ring⟩
    rw [hz] at h4
    omega

open Surface.PuncturedPlane in
/-- **A homomorphism which is not the Chebyshev–Frobenius homomorphism.**  Let `ζ` be a
primitive sixth root of unity, so that `ε = -1`.  On the punctured plane, the homomorphism from
the skein algebra at `ε` to the skein algebra at `ζ` which sends the class of a framed link
with `k` components to the scalar `(ε + ε⁻¹) ^ k = (-2) ^ k` is a homomorphism of algebras, but
not a Chebyshev–Frobenius homomorphism: the class `α` of the unit circle at `ζ` goes to `-1`
under the sign character of the coordinate `z`, so that `T_3 (α)` goes to `T_3 (-1) = 2`, which
is no power of `-2`. -/
theorem not_isChebyshevFrobeniusHom_componentAugmentation
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) opens) {ζ : ℂˣ} (h6 : IsPrimitiveRoot ζ 6)
    (h3 : ((IsChebyshevFrobeniusHom.parameter ζ : ℂˣ) : ℂ) ^ 3 = -1) :
    ¬ IsChebyshevFrobeniusHom o ζ ((Algebra.ofId ℂ (SkeinAlgebra o ℂ ζ)).comp
      (SkeinAlgebra.componentAugmentation o ℂ (IsChebyshevFrobeniusHom.parameter ζ) h3)) := by
  intro h
  have hA := add_inv_of_isPrimitiveRoot_six h6
  have hK := h.2 (linkOfCircle unitCircle unitCircle_injective contMDiff_unitCircle
    mfderiv_unitCircle_ne_zero) (fun t => isInteriorPoint _)
  rw [carrier_linkOfCircle] at hK
  have hχ := congrArg (SkeinAlgebra.sqrtSignChar o ℂ ζ (fun z : opens => (z : ℂ))
    continuous_subtype_val coe_ne_zero hA) hK
  have hε := chebyshevFrobeniusParameter_of_isPrimitiveRoot_six h6
  rw [← aeval_algHom_apply, SkeinAlgebra.sqrtSignChar_curveClass_range o ℂ ζ _ _ _ hA
    unitCircle unitCircle_injective contMDiff_unitCircle mfderiv_unitCircle_ne_zero
    (fun _ => isInteriorPoint _), pieceSign_of_not_hasSqrtOn not_hasSqrtOn_range_unitCircle,
    AlgHom.comp_apply, Algebra.ofId_apply, AlgHom.commutes, curveClass,
    SkeinAlgebra.componentAugmentation_mk, hε, IsChebyshevFrobeniusHom.polynomial,
    chebyshevFrobeniusOrder_of_isPrimitiveRoot_six h6] at hχ
  have h2 : aeval (((-1 : ℤ) : ℂ)) (Chebyshev.C ℂ ((3 : ℕ) : ℤ)) = 2 := by
    rw [Polynomial.coe_aeval_eq_eval]
    exact_mod_cast SixthRoot.eval_C_three_neg_one
  rw [h2, inv_neg, inv_one, Units.val_neg, Units.val_one] at hχ
  have h5 : ∀ k : ℕ, algebraMap ℂ ℂ ((-1 + -1 : ℂ) ^ k) ≠ 2 := fun k hk =>
    neg_two_pow_ne_two k <|
      calc (-2 : ℂ) ^ k = algebraMap ℂ ℂ ((-1 + -1 : ℂ) ^ k) := by norm_num
        _ = 2 := hk
  exact h5 _ hχ

open Surface.PuncturedPlane in
/-- **Not every homomorphism of algebras is a Chebyshev–Frobenius homomorphism.**  For a
primitive sixth root of unity `ζ`, the punctured plane has a homomorphism of algebras from the
skein algebra at `ε` to the skein algebra at `ζ`, sending the class of a framed link with `k`
components to the scalar `(-2) ^ k`, which is not a Chebyshev–Frobenius homomorphism. -/
theorem exists_algHom_not_isChebyshevFrobeniusHom (o : Manifold.Orientation 𝓘(ℝ, ℂ) opens)
    {ζ : ℂˣ} (h6 : IsPrimitiveRoot ζ 6) :
    ∃ Ch : SkeinAlgebra o ℂ (IsChebyshevFrobeniusHom.parameter ζ) →ₐ[ℂ] SkeinAlgebra o ℂ ζ,
      (∀ L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (opens × ℝ),
        Ch (SkeinModule.mk (thickenedOrientation o) ℂ (IsChebyshevFrobeniusHom.parameter ζ) L) =
          ((-2 : ℂ) ^ L.numComponentsB) • (1 : SkeinAlgebra o ℂ ζ)) ∧
      ¬ IsChebyshevFrobeniusHom o ζ Ch := by
  have hε := chebyshevFrobeniusParameter_of_isPrimitiveRoot_six h6
  have h3 : ((IsChebyshevFrobeniusHom.parameter ζ : ℂˣ) : ℂ) ^ 3 = -1 := by
    rw [hε, Units.val_neg, Units.val_one]
    norm_num
  refine ⟨_, fun L => ?_, not_isChebyshevFrobeniusHom_componentAugmentation o h6 h3⟩
  rw [AlgHom.comp_apply, SkeinAlgebra.componentAugmentation_mk, hε, Algebra.ofId_apply,
    Algebra.algebraMap_eq_smul_one, inv_neg, inv_one, Units.val_neg, Units.val_one]
  norm_num

end Value

end Skein.ChebyshevFrobeniusHomSanity
