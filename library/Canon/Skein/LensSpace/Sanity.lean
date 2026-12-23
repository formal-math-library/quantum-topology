import Canon.Skein.LensSpace
import Canon.Lemmas.Skein.LensSpace
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for the skein module of a lens space

The module `Skein.LensSkein R A a b p q` is tested against what Frohman and Gelca say of the
skein module of the lens space `L(p, q)` glued by the matrix `(a p; b q)`: the rule
`x_{m,n} ⊗ 1 = 1 ⊗ x_{am+pn, bm+qn}` that defines the tensor product, its two consequences
`1 ⊗ x_{p,q} = -(A² + A⁻²) (1 ⊗ 1)` and `1 ⊗ x_{p+a,q+b} = -A⁻³ (1 ⊗ x_{a,b})`, their Lemmas 4
and 5 and the values of `1 ⊗ x_{kp,kq}`, the universal property of a tensor product over the skein
algebra of the torus, the fact that the classes `1 ⊗ αᵏ` span, their Theorem 5 over any ground
ring, and the expansion of `1 ⊗ x_{n,s}` in the classes `1 ⊗ αʲ` used in its proof.

For `p = 1` the lens space is the three-sphere, whose skein module is known: it has dimension
one, and the Kauffman bracket gives the values of the unknot and of the Hopf link formed by the
cores of the two solid tori.  For `p = 2` it is the projective space, whose skein module is also
known: it has dimension two, the two spanning classes `1 ⊗ 1` and `1 ⊗ α` being independent, and
`1 ⊗ α²` is `A³ (A + A⁻¹) (A² + A⁻²)` times the empty link.  For every `p` and a generic
parameter the module has the dimension `p / 2 + 1` found by Hoste and Przytycki: the spanning
classes form a basis.
-/

namespace Skein

namespace LensSkein

open QuantumTorus TensorProduct

variable (R : Type*) [CommRing R] (A : Rˣ) (a b p q : ℤ)

/-- The tensor product is balanced over the whole skein algebra of the torus.  For a matrix of
determinant `-1` there is a linear map `g` of the skein algebra of the torus that sends `(m, n)_T`
to `(a m + p n, b m + q n)_T`, fixes the empty link and reverses products, as the map induced by
an orientation-reversing homeomorphism of the torus must, such that a link `k` on the boundary
torus may be pushed into either solid torus: `(k • x) ⊗ y = x ⊗ (g k • y)`. -/
theorem exists_gluing (hdet : a * q - b * p = -1) :
    ∃ g : symmetricSubalgebra A detForm →ₗ[R] symmetricSubalgebra A detForm,
      (∀ m n : ℤ, g (threaded A detForm (m, n))
        = threaded A detForm (a * m + p * n, b * m + q * n)) ∧
      g 1 = 1 ∧ (∀ k k', g (k * k') = g k' * g k) ∧
      ∀ (k : symmetricSubalgebra A detForm) (x y : SolidTorusSkein R A),
        mk R A a b p q ((k • x) ⊗ₜ[R] y) = mk R A a b p q (x ⊗ₜ[R] (g k • y)) :=
  ⟨torusGluing R A a b p q, torusGluing_threaded R A a b p q, torusGluing_one R A a b p q,
    torusGluing_mul R A a b p q hdet, lens_balanced R A a b p q⟩

/-- The rule defining the tensor product: `x_{m,n} ⊗ 1 = 1 ⊗ x_{am+pn, bm+qn}`. -/
theorem mk_threaded_tmul_one (m n : ℤ) :
    mk R A a b p q (SolidTorusSkein.mk R A (threaded A detForm (m, n)) ⊗ₜ[R]
        SolidTorusSkein.mk R A 1)
      = mk R A a b p q (SolidTorusSkein.mk R A 1 ⊗ₜ[R]
        SolidTorusSkein.mk R A (threaded A detForm (a * m + p * n, b * m + q * n))) := by
  have h := mk_tmul_eq_lensClass R A a b p q (threaded A detForm (m, n)) 1
  rw [mul_one, torusGluing_threaded] at h
  exact h

/-- The curve `(p, q)_T` of the second solid torus is a meridian of the first one:
`1 ⊗ x_{p,q} = -(A² + A⁻²) (1 ⊗ 1)`. -/
theorem mk_one_tmul_meridian :
    mk R A a b p q (SolidTorusSkein.mk R A 1 ⊗ₜ[R]
        SolidTorusSkein.mk R A (threaded A detForm (p, q)))
      = (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) •
        mk R A a b p q (SolidTorusSkein.mk R A 1 ⊗ₜ[R] SolidTorusSkein.mk R A 1) := by
  have h := lensClass_meridian_mul R A a b p q 1
  rwa [mul_one] at h

/-- The curve `(p + a, q + b)_T` of the second solid torus is the `(1, 1)` curve of the first
one: `1 ⊗ x_{p+a,q+b} = -A⁻³ (1 ⊗ x_{a,b})`. -/
theorem mk_one_tmul_twist :
    mk R A a b p q (SolidTorusSkein.mk R A 1 ⊗ₜ[R]
        SolidTorusSkein.mk R A (threaded A detForm (a + p, b + q)))
      = (-(((A⁻¹ : Rˣ) : R) ^ 3)) •
        mk R A a b p q (SolidTorusSkein.mk R A 1 ⊗ₜ[R]
          SolidTorusSkein.mk R A (threaded A detForm (a, b))) := by
  have h := lensClass_twist_mul R A a b p q 1
  rwa [mul_one, mul_one] at h

/-- Lemma 4 of the source, with its constant `c_k = (-A⁻³) ^ k`: for a matrix of determinant
`-1`, every integer `k` and every `u` in the skein module of the second solid torus,
`1 ⊗ ((a + k p, b + k q)_T · u) = (-A⁻³) ^ k (1 ⊗ ((a, b)_T · u))`. -/
theorem mk_one_tmul_shift_smul (hdet : a * q - b * p = -1) (k : ℤ) (u : SolidTorusSkein R A) :
    mk R A a b p q (SolidTorusSkein.mk R A 1 ⊗ₜ[R]
        (threaded A detForm (a + k * p, b + k * q) • u))
      = (((-A⁻¹ ^ 3) ^ k : Rˣ) : R) •
        mk R A a b p q (SolidTorusSkein.mk R A 1 ⊗ₜ[R] (threaded A detForm (a, b) • u)) := by
  obtain ⟨x, rfl⟩ := solidTorusClass_surjective R A u
  have hr := lensClass_shift R A a b p q hdet x
  have key : ∀ j : ℤ, lensClass R A a b p q (threaded A detForm (a + j * p, b + j * q) * x)
      = (((-A⁻¹ ^ 3) ^ j : Rˣ) : R) •
        lensClass R A a b p q (threaded A detForm (a + (0 : ℤ) * p, b + (0 : ℤ) * q) * x) := by
    intro j
    induction j using Int.induction_on with
    | zero => rw [zpow_zero, Units.val_one, one_smul]
    | succ i ih => rw [hr, ih, smul_smul, ← Units.val_mul, ← zpow_one_add, add_comm]
    | pred i ih =>
      have h := hr (-(i : ℤ) - 1)
      rw [sub_add_cancel, ih] at h
      have h2 := congrArg (fun y => (((-A⁻¹ ^ 3)⁻¹ : Rˣ) : R) • y) h
      simp only [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h2
      rw [← h2]
      congr 2
      rw [← zpow_neg_one, ← zpow_add]
      congr 1
      ring
  have h := key k
  simp only [zero_mul, add_zero] at h
  rw [← solidTorusClass_mul, ← solidTorusClass_mul]
  exact h

/-- The curve `(k p, k q)_T` of the second solid torus is the curve `(0, k)_T` of the first one,
the Chebyshev polynomial `T_k` of its meridian: `1 ⊗ x_{kp,kq} = ((-A²) ^ k + (-A⁻²) ^ k) (1 ⊗ 1)`,
a multiple of the empty link. -/
theorem mk_one_tmul_meridian_zsmul (k : ℤ) :
    mk R A a b p q (SolidTorusSkein.mk R A 1 ⊗ₜ[R]
        SolidTorusSkein.mk R A (threaded A detForm (k * p, k * q)))
      = ((((-A ^ 2) ^ k : Rˣ) : R) + (((-A⁻¹ ^ 2) ^ k : Rˣ) : R)) •
        mk R A a b p q (SolidTorusSkein.mk R A 1 ⊗ₜ[R] SolidTorusSkein.mk R A 1) := by
  have h := mk_threaded_tmul_one R A a b p q 0 k
  have e : threaded A detForm (a * 0 + p * k, b * 0 + q * k)
      = threaded A detForm (k * p, k * q) := by
    congr 2 <;> ring
  rw [e] at h
  rw [← h, ← solidTorusClass_apply, solidTorusClass_threaded_zero, ← TensorProduct.smul_tmul',
    map_smul]
  rfl

/-- The curve `(p, q)_T` of the second solid torus is a meridian of the first one: `k` parallel
copies of it are `(-A² - A⁻²) ^ k` times the empty link, `1 ⊗ (p, q)_T ^ k = (-A² - A⁻²) ^ k
(1 ⊗ 1)`. -/
theorem mk_one_tmul_meridian_pow (k : ℕ) :
    mk R A a b p q (SolidTorusSkein.mk R A 1 ⊗ₜ[R]
        SolidTorusSkein.mk R A (threaded A detForm (p, q) ^ k))
      = (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) ^ k •
        mk R A a b p q (SolidTorusSkein.mk R A 1 ⊗ₜ[R] SolidTorusSkein.mk R A 1) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, one_smul]
  | succ k ih =>
    have h := lensClass_meridian_mul R A a b p q (threaded A detForm (p, q) ^ k)
    rw [← pow_succ', lensClass_apply, lensClass_apply] at h
    rw [← solidTorusClass_apply, ← solidTorusClass_apply, h, solidTorusClass_apply,
      solidTorusClass_apply, ih, smul_smul, ← pow_succ']

/-- The universal property of the tensor product over the skein algebra of the torus: a bilinear
map on the two solid torus modules that is balanced on the curves `(m, n)_T` factors through
exactly one linear map. -/
theorem existsUnique_lift {N : Type*} [AddCommGroup N] [Module R N]
    (β : SolidTorusSkein R A →ₗ[R] SolidTorusSkein R A →ₗ[R] N)
    (hβ : ∀ (m n : ℤ) (x y : SolidTorusSkein R A),
      β (threaded A detForm (m, n) • x) y
        = β x (threaded A detForm (a * m + p * n, b * m + q * n) • y)) :
    ∃! f : LensSkein R A a b p q →ₗ[R] N, ∀ x y, f (mk R A a b p q (x ⊗ₜ[R] y)) = β x y :=
  existsUnique_lens_lift R A a b p q β hβ

/-- Every element of the skein module of the lens space is the class of a tensor. -/
theorem mk_surjective : Function.Surjective (mk R A a b p q) :=
  lensMk_surjective R A a b p q

/-- `corePow 0` is the class `1 ⊗ 1` of the empty link. -/
theorem corePow_zero :
    corePow R A a b p q 0
      = mk R A a b p q (SolidTorusSkein.mk R A 1 ⊗ₜ[R] SolidTorusSkein.mk R A 1) := by
  rw [corePow, pow_zero]

/-- `corePow 1` is the class `1 ⊗ α` of the core of the second solid torus. -/
theorem corePow_one :
    corePow R A a b p q 1
      = mk R A a b p q (SolidTorusSkein.mk R A 1 ⊗ₜ[R]
        SolidTorusSkein.mk R A (threaded A detForm (1, 0))) := by
  rw [corePow, pow_one]

/-- The classes `1 ⊗ αᵏ`, over all `k`, span the skein module of the lens space, whatever the
matrix. -/
theorem span_range_corePow_eq_top :
    Submodule.span R (Set.range (corePow R A a b p q)) = ⊤ :=
  span_range_corePow R A a b p q

/-- Theorem 5 of the source over any commutative ring and for any unit `A`: for a matrix
`(a p; b q)` of determinant `-1` with `p > 0`, the classes `1 ⊗ αᵏ` with `k ≤ p / 2` span the
skein module of the lens space. -/
theorem span_corePow_of_det (n : ℕ) (hn : 0 < n) (hdet : a * q - b * n = -1) :
    Submodule.span R (Set.range fun k : Fin (n / 2 + 1) => corePow R A a b n q k) = ⊤ :=
  lens_span_corePow R A a b q n hn hdet

/-- Lemma 5 of the source: the classes `1 ⊗ x_{ma+kp, mb+kq}` lie in the span `V` of the classes
`1 ⊗ αⁱ` with `i ≤ p / 2`. -/
theorem mk_one_tmul_lattice_mem_span (n : ℕ) (hn : 0 < n) (hdet : a * q - b * n = -1) (m k : ℤ) :
    mk R A a b n q (SolidTorusSkein.mk R A 1 ⊗ₜ[R]
        SolidTorusSkein.mk R A (threaded A detForm (m * a + k * n, m * b + k * q)))
      ∈ Submodule.span R (Set.range fun i : Fin (n / 2 + 1) => corePow R A a b n q i) := by
  rw [span_corePow_of_det R A a b q n hn hdet]
  exact Submodule.mem_top

/-- The expansion of the source's proof of Theorem 5: for `n ≥ 1` the class `1 ⊗ x_{n,s}` is a
unit multiple `(-A⁻³) ^ s A ^ (-(n - 1) s)` of `1 ⊗ αⁿ` plus a combination of the classes `1 ⊗ αʲ`
with `j < n`. -/
theorem mk_one_tmul_threaded_sub_mem_span (n : ℕ) (s : ℤ) :
    mk R A a b p q (SolidTorusSkein.mk R A 1 ⊗ₜ[R]
          SolidTorusSkein.mk R A (threaded A detForm (((n + 1 : ℕ) : ℤ), s)))
        - (((-A⁻¹ ^ 3) ^ s * A ^ (-((n : ℤ) * s)) : Rˣ) : R) • corePow R A a b p q (n + 1)
      ∈ Submodule.span R (corePow R A a b p q '' Set.Iic n) := by
  have h := Submodule.mem_map_of_mem (f := (mk R A a b p q).comp
      (TensorProduct.mk R (SolidTorusSkein R A) (SolidTorusSkein R A) (SolidTorusSkein.mk R A 1)))
    (solidTorusClass_sub_mem_coreSpan R A n s)
  rw [coreSpan, Submodule.map_span, Set.image_image, map_sub, map_smul] at h
  exact h

/-- In the three-sphere, glued from two solid tori by exchanging meridian and longitude, the core
of a solid torus is an unknot: `1 ⊗ α = -(A² + A⁻²) (1 ⊗ 1)`. -/
theorem corePow_one_sphere :
    corePow R A 0 1 1 0 1 = (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) • corePow R A 0 1 1 0 0 := by
  rw [corePow_one, corePow_zero]
  exact mk_one_tmul_meridian R A 0 1 1 0

/-- The three-sphere glued from two solid tori by the matrix `(0 1; 1 1)` has a Kauffman bracket,
a linear functional on its skein module with value `1` on the empty link.  At `A = 2` its value
on the core `1 ⊗ α` of the second solid torus, an unknot of framing `1`, is
`(-A³) (-A² - A⁻²) = 34`, and its value on `α ⊗ α`, a Hopf link one of whose components has
framing `1`, is `(-A³) (A² + A⁻²) (A⁴ + A⁻⁴) = -4369 / 8`. -/
theorem exists_sphere_bracket :
    ∃ f : LensSkein ℚ (Units.mk0 2 two_ne_zero) 0 1 1 1 →ₗ[ℚ] ℚ,
      f (corePow ℚ (Units.mk0 2 two_ne_zero) 0 1 1 1 0) = 1 ∧
      f (corePow ℚ (Units.mk0 2 two_ne_zero) 0 1 1 1 1) = 34 ∧
      f (mk ℚ (Units.mk0 2 two_ne_zero) 0 1 1 1
        (SolidTorusSkein.mk ℚ (Units.mk0 2 two_ne_zero)
            (threaded (Units.mk0 (2 : ℚ) two_ne_zero) detForm (1, 0)) ⊗ₜ[ℚ]
          SolidTorusSkein.mk ℚ (Units.mk0 2 two_ne_zero)
            (threaded (Units.mk0 (2 : ℚ) two_ne_zero) detForm (1, 0)))) = -4369 / 8 := by
  have key : ∀ j k : ℤ, LaurentModel.pairing (Units.mk0 (2 : ℚ) two_ne_zero) 0 1
      (LaurentModel.anti j) (LaurentModel.anti k)
      = 2 * ((-1) ^ (j + k + k) * 2 ^ (k ^ 2 - 2 * j * k)) * (1 - 2 ^ (4 * j * k)) := by
    intro j k
    rw [LaurentModel.pairing_anti_eq]
    simp [LaurentModel.pairWeight]
  obtain ⟨f, hf⟩ : ∃ f : LensSkein ℚ (Units.mk0 2 two_ne_zero) 0 1 1 1 →ₗ[ℚ] ℚ,
      ∀ k k' : symmetricSubalgebra (Units.mk0 (2 : ℚ) two_ne_zero) detForm,
        f (mk ℚ (Units.mk0 2 two_ne_zero) 0 1 1 1
          (SolidTorusSkein.mk ℚ (Units.mk0 2 two_ne_zero) k ⊗ₜ[ℚ]
            SolidTorusSkein.mk ℚ (Units.mk0 2 two_ne_zero) k'))
        = LaurentModel.pairing (Units.mk0 (2 : ℚ) two_ne_zero) 0 1
            (LaurentModel.toLaurent (Units.mk0 (2 : ℚ) two_ne_zero) k)
            (LaurentModel.toLaurent (Units.mk0 (2 : ℚ) two_ne_zero) k') :=
    ⟨sphereBracket ℚ (Units.mk0 2 two_ne_zero) 0 1,
      sphereBracket_mk_tmul ℚ (Units.mk0 2 two_ne_zero) 0 1⟩
  refine ⟨(15 : ℚ)⁻¹ • f, ?_, ?_, ?_⟩
  · rw [corePow, pow_zero, LinearMap.smul_apply, hf, LaurentModel.toLaurent_one, key]
    norm_num
  · rw [corePow, pow_one, LinearMap.smul_apply, hf, LaurentModel.toLaurent_one,
      LaurentModel.toLaurent_longitude, key]
    norm_num
  · rw [LinearMap.smul_apply, hf, LaurentModel.toLaurent_longitude, key]
    norm_num

/-- The skein module of the three-sphere glued by the matrix `(0 1; 1 1)` has dimension one over
the rationals at `A = 2`. -/
theorem finrank_sphere :
    Module.finrank ℚ (LensSkein ℚ (Units.mk0 2 two_ne_zero) 0 1 1 1) = 1 :=
  finrank_lensSkein_sphere (Units.mk0 (2 : ℚ) two_ne_zero) two_ne_zero (by norm_num) 0 1

/-- Every gluing matrix `(a 1; b q)` of determinant `-1` gives the three-sphere, whose skein
module has dimension one over a field in which `2 ≠ 0` and `A⁴ ≠ 1`. -/
theorem finrank_of_one {F : Type*} [Field F] (A : Fˣ) (h2 : (2 : F) ≠ 0) (hA : (A : F) ^ 4 ≠ 1)
    (a q : ℤ) : Module.finrank F (LensSkein F A a (a * q + 1) 1 q) = 1 := by
  have h := finrank_lensSkein_sphere A h2 hA (-a) q
  have e : 1 - -a * q = a * q + 1 := by ring
  rw [neg_neg, e] at h
  exact h

/-- In the projective space `L(2, 1)`, glued from two solid tori by the matrix `(1 2; 1 1)`, two
parallel copies of the core of the second solid torus are a multiple of the empty link:
`1 ⊗ α² = A³ (A + A⁻¹) (A² + A⁻²) (1 ⊗ 1)`, over any ring.  This is the relation
`α² = A³ (A⁴ - A⁻⁴) / (A - A⁻¹)` in Przytycki's description of the skein module of `L(2, 1)`. -/
theorem corePow_two_projective :
    corePow R A 1 1 2 1 2
      = ((A : R) ^ 3 * ((A : R) + ((A⁻¹ : Rˣ) : R)) * ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) •
        corePow R A 1 1 2 1 0 :=
  projective_corePow_two R A

/-- In the projective space the two classes `1 ⊗ 1` and `1 ⊗ α`, which span by the theorem of
Hoste and Przytycki for `p = 2`, are linearly independent over a field in which `2 ≠ 0` and
`A⁴ ≠ 1`: the relations of the tensor product do not collapse the module further. -/
theorem linearIndependent_corePow_projective {F : Type*} [Field F] (A : Fˣ) (h2 : (2 : F) ≠ 0)
    (hA : (A : F) ^ 4 ≠ 1) :
    LinearIndependent F ![corePow F A 1 1 2 1 0, corePow F A 1 1 2 1 1] :=
  projective_linearIndependent_corePow A h2 hA

/-- The skein module of the projective space `L(2, 1)` has dimension two over a field in which
`2 ≠ 0` and `A⁴ ≠ 1`. -/
theorem finrank_projective {F : Type*} [Field F] (A : Fˣ) (h2 : (2 : F) ≠ 0)
    (hA : (A : F) ^ 4 ≠ 1) : Module.finrank F (LensSkein F A 1 1 2 1) = 2 :=
  finrank_lensSkein_projective A h2 hA

/-- The theorem of Hoste and Przytycki for a generic parameter: over a field in which `2 ≠ 0` and
`A ^ (4 m) ≠ 1` for `1 ≤ m ≤ p`, the `p / 2 + 1` classes `1 ⊗ αᵏ` that span the skein module of
the lens space glued by a matrix `(a p; b q)` of determinant `-1` are linearly independent: they
form a basis. -/
theorem linearIndependent_corePow {F : Type*} [Field F] (A : Fˣ) (a b q : ℤ) (n : ℕ) (hn : 0 < n)
    (hdet : a * q - b * n = -1) (h2 : (2 : F) ≠ 0)
    (hA : ∀ m : ℕ, 0 < m → m ≤ n → (A : F) ^ (4 * m) ≠ 1) :
    LinearIndependent F fun k : Fin (n / 2 + 1) => corePow F A a b n q k :=
  linearIndependent_lens_corePow A a b q n hn hdet h2 hA

/-- Over the complex numbers, for a parameter `ζ` that is not a root of unity, the skein module
of the lens space `L(p, q)` has dimension `p / 2 + 1`, whatever the gluing matrix `(a p; b q)` of
determinant `-1`. -/
theorem finrank_complex (ζ : ℂˣ) (hζ : ∀ m : ℕ, 0 < m → (ζ : ℂ) ^ m ≠ 1) (a b q : ℤ) (p : ℕ)
    (hp : 0 < p) (hdet : a * q - b * p = -1) :
    Module.finrank ℂ (LensSkein ℂ ζ a b p q) = p / 2 + 1 :=
  finrank_lensSkein ζ a b q p hp hdet two_ne_zero fun m hm _ => hζ (4 * m) (by omega)

/-- The lens space `L(5, 2)`, glued by the matrix `(2 5; 1 2)`: over the rationals at `A = 2` its
skein module has dimension three. -/
theorem finrank_five_two :
    Module.finrank ℚ (LensSkein ℚ (Units.mk0 2 two_ne_zero) 2 1 5 2) = 3 :=
  finrank_lensSkein (Units.mk0 (2 : ℚ) two_ne_zero) 2 1 2 5 (by norm_num) (by norm_num)
    two_ne_zero fun m hm _ => (one_lt_pow₀ (by norm_num) (by omega)).ne'

end LensSkein

end Skein
