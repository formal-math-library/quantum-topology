import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Int.Cast.Lemmas

/-!
# The localised quantum torus

Inverting the nonzero polynomials in `M` in the quantum torus `R⟨M^±1, L^±1⟩/(LM = t²ML)` over a
domain `R` gives the ring of Laurent polynomials in `L` over the field `R(M)` of rational
functions, with the twisted product `a L^k * b L^l = a σ^k(b) L^(k+l)`, where `σ` is the
automorphism of `R(M)` with `σ(M) = t² M`.

## Main definitions

* `QHolonomic.scaleAut t`: the automorphism `σ` of `R(M)`.
* `QHolonomic.ScaledField R t`: the field `R(M)`, on which the integer `n` acts by `σ ^ n`.
* `QHolonomic.LocalizedTorus R t`: the ring `R(M)[L^±1]` with the twisted product.
* `QHolonomic.LocalizedTorus.ofTorus t`: the algebra map from the quantum torus.
-/

open Polynomial

namespace QHolonomic

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The automorphism of the polynomial ring `R[M]` that substitutes `t² M` for `M`. -/
noncomputable def scalePoly (t : Rˣ) : R[X] ≃ₐ[R] R[X] :=
  algEquivOfCompEqX (C ((t ^ 2 : Rˣ) : R) * X) (C ((t⁻¹ ^ 2 : Rˣ) : R) * X)
    (by
      rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, ← Units.val_mul, ← mul_pow,
        mul_inv_cancel, one_pow, Units.val_one, C_1, one_mul])
    (by
      rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, ← Units.val_mul, ← mul_pow,
        inv_mul_cancel, one_pow, Units.val_one, C_1, one_mul])

omit [IsDomain R] in
/-- `scalePoly t` sends the variable `M` to `t² M`. -/
theorem scalePoly_X (t : Rˣ) : scalePoly t X = C ((t ^ 2 : Rˣ) : R) * X := by
  simp [scalePoly, algEquivOfCompEqX]

/-- The automorphism `σ` of the field `R(M)` of rational functions induced by `M ↦ t² M`, so
that `σ(a)(M) = a(t² M)`; it fixes `R`. -/
noncomputable def scaleAut (t : Rˣ) : RatFunc R ≃ₐ[R] RatFunc R :=
  AlgEquiv.ofRingEquiv (f := IsFractionRing.ringEquivOfRingEquiv (scalePoly t).toRingEquiv)
    (fun r => by
      rw [IsScalarTower.algebraMap_apply R R[X] (RatFunc R),
        IsFractionRing.ringEquivOfRingEquiv_algebraMap]
      exact congrArg _ ((scalePoly t).commutes r))

/-- On polynomials, `scaleAut t` is the substitution `scalePoly t`. -/
theorem scaleAut_algebraMap (t : Rˣ) (p : R[X]) :
    scaleAut t (algebraMap R[X] (RatFunc R) p) = algebraMap R[X] (RatFunc R) (scalePoly t p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (scalePoly t).toRingEquiv p

/-- The `n`-th power of `scaleAut t` sends the variable `M` to `t ^ (2 * n) M`, for every
integer `n`. -/
theorem scaleAut_zpow_X (t : Rˣ) (n : ℤ) :
    (scaleAut t ^ n) (algebraMap R[X] (RatFunc R) X) =
      ((t ^ (2 * n) : Rˣ) : R) • algebraMap R[X] (RatFunc R) X := by
  have h1 : scaleAut t (algebraMap R[X] (RatFunc R) X) =
      ((t ^ 2 : Rˣ) : R) • algebraMap R[X] (RatFunc R) X := by
    rw [scaleAut_algebraMap, scalePoly_X, map_mul, Algebra.smul_def,
      IsScalarTower.algebraMap_apply R R[X] (RatFunc R), Polynomial.algebraMap_eq]
  have h2 : (scaleAut t)⁻¹ (algebraMap R[X] (RatFunc R) X) =
      ((t⁻¹ ^ 2 : Rˣ) : R) • algebraMap R[X] (RatFunc R) X := by
    have h3 : (scaleAut t)⁻¹ (scaleAut t (((t⁻¹ ^ 2 : Rˣ) : R) • algebraMap R[X] (RatFunc R) X)) =
        ((t⁻¹ ^ 2 : Rˣ) : R) • algebraMap R[X] (RatFunc R) X := (scaleAut t).symm_apply_apply _
    rw [map_smul, h1, smul_smul, ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow,
      Units.val_one, one_smul] at h3
    exact h3
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, AlgEquiv.mul_apply, h1, map_smul, ih, smul_smul, ← Units.val_mul,
      ← zpow_natCast t 2, ← zpow_add]
    congr 3
    push_cast
    ring
  | pred n ih =>
    rw [zpow_sub_one, AlgEquiv.mul_apply, h2, map_smul, ih, smul_smul, ← Units.val_mul,
      inv_pow, ← zpow_natCast t 2, ← zpow_neg, ← zpow_add]
    congr 3
    push_cast
    ring

/-- The field `R(M)` of rational functions in one variable over the domain `R`, as the
coefficient field of the localised quantum torus: a copy of `RatFunc R` on which the integer `n`
(written multiplicatively) acts through the `n`-th power of `scaleAut t`, that is by
`a(M) ↦ a(t ^ (2 * n) M)`. -/
def ScaledField (R : Type*) [CommRing R] [IsDomain R] (_t : Rˣ) : Type _ :=
  RatFunc R

noncomputable instance (t : Rˣ) : Field (ScaledField R t) :=
  inferInstanceAs (Field (RatFunc R))

noncomputable instance (t : Rˣ) : Algebra R (ScaledField R t) :=
  inferInstanceAs (Algebra R (RatFunc R))

noncomputable instance (t : Rˣ) : Algebra R[X] (ScaledField R t) :=
  inferInstanceAs (Algebra R[X] (RatFunc R))

instance (t : Rˣ) : IsScalarTower R R[X] (ScaledField R t) :=
  inferInstanceAs (IsScalarTower R R[X] (RatFunc R))

instance (t : Rˣ) : IsFractionRing R[X] (ScaledField R t) :=
  inferInstanceAs (IsFractionRing R[X] (RatFunc R))

noncomputable instance (t : Rˣ) : MulSemiringAction (Multiplicative ℤ) (ScaledField R t) :=
  MulSemiringAction.compHom (RatFunc R) (zpowersHom (RatFunc R ≃ₐ[R] RatFunc R) (scaleAut t))

/-- The integer `n` acts on `R(M)` by the `n`-th power of `scaleAut t`. -/
theorem ofAdd_smul (t : Rˣ) (n : ℤ) (a : ScaledField R t) :
    Multiplicative.ofAdd n • a = (scaleAut t ^ n) a :=
  rfl

instance (t : Rˣ) : SMulCommClass (Multiplicative ℤ) R (ScaledField R t) where
  smul_comm n r a := by
    obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective n
    rw [ofAdd_smul, ofAdd_smul]
    exact map_smul _ r a

/-- The variable `M` of the coefficient field `R(M)`. -/
noncomputable def varM (t : Rˣ) : ScaledField R t :=
  algebraMap R[X] (ScaledField R t) X

/-- The integer `n` sends the variable `M` to `t ^ (2 * n) M`. -/
theorem ofAdd_smul_varM (t : Rˣ) (n : ℤ) :
    Multiplicative.ofAdd n • varM t = ((t ^ (2 * n) : Rˣ) : R) • varM t :=
  scaleAut_zpow_X t n

/-- The variable `M` is not zero in `R(M)`. -/
theorem varM_ne_zero (t : Rˣ) : varM t ≠ 0 := by
  intro h
  have := (IsFractionRing.injective R[X] (ScaledField R t)) (h.trans (map_zero _).symm)
  exact X_ne_zero this

/-- Integer powers of a multiple of `x` by a unit `u` of `R`: `(u x) ^ k = u ^ k x ^ k`. -/
theorem unit_smul_zpow (t : Rˣ) (u : Rˣ) (x : ScaledField R t) (k : ℤ) :
    ((u : R) • x) ^ k = ((u ^ k : Rˣ) : R) • x ^ k := by
  have h : ∀ (v : Rˣ) (y : ScaledField R t), (v : R) • y =
      (Units.map (algebraMap R (ScaledField R t)).toMonoidHom v : (ScaledField R t)ˣ) * y := by
    intro v y
    rw [Algebra.smul_def]
    rfl
  rw [h, h, mul_zpow, map_zpow, Units.val_zpow_eq_zpow_val]

/-- The integer `n` sends the monomial `r M ^ k` to `r t ^ (2 * n * k) M ^ k`. -/
theorem ofAdd_smul_monomial (t : Rˣ) (n : ℤ) (r : R) (k : ℤ) :
    Multiplicative.ofAdd n • (r • varM t ^ k) =
      (r * ((t ^ (2 * n * k) : Rˣ) : R)) • varM t ^ k := by
  rw [smul_comm, smul_zpow₀', ofAdd_smul_varM, unit_smul_zpow, smul_smul, ← zpow_mul]

/-- The ring `R(M)[L^±1]` over a domain `R` with a unit `t`: the Laurent polynomials `∑ a_k L^k`
in `L` with coefficients `a_k` in the field `R(M)` of rational functions, with the product
determined by `a L^k * b L^l = a σ^k(b) L^(k+l)`, where `σ(b)(M) = b(t² M)`. The element `a L^k`
is `SkewMonoidAlgebra.single (Multiplicative.ofAdd k) a`. -/
abbrev LocalizedTorus (R : Type*) [CommRing R] [IsDomain R] (t : Rˣ) : Type _ :=
  SkewMonoidAlgebra (ScaledField R t) (Multiplicative ℤ)

/-- The localised quantum torus, as the target of the canonical map from the quantum torus
`R⟨M^±1, L^±1⟩/(LM = t²ML)` over a domain `R`. The target `LocalizedTorus R t` is the ring
`R(M)[L^±1]` of Laurent polynomials `∑ a_k L^k` in `L` with coefficients in the field `R(M)` of
rational functions, with the product `a L^k * b L^l = a σ^k(b) L^(k+l)`, where
`σ^k(b)(M) = b(t ^ (2 * k) M)`; in it every nonzero polynomial in `M` is invertible. The map is
the algebra map sending `L = e (1, 0)` to `L` and `M = e (0, 1)` to `M`, hence
`e (a, b) = t ^ (-(a * b)) • L ^ a * M ^ b` to `t ^ (a * b) M ^ b L ^ a`.

See more: le-colored-jones-a-polynomial p.3; garoufalidis-characteristic-deformation p.6; le-tran-aj-conjecture p.1
Convention: the coefficients in `R(M)` stand on the left of the powers of `L`, and the element `a L ^ k` is `SkewMonoidAlgebra.single (Multiplicative.ofAdd k) a`. -/
noncomputable def LocalizedTorus.ofTorus (t : Rˣ) :
    Skein.QuantumTorus R t Skein.detForm →ₐ[R] LocalizedTorus R t :=
  Skein.QuantumTorus.lift
    (fun p => SkewMonoidAlgebra.single (Multiplicative.ofAdd p.1)
      (((t ^ (p.1 * p.2) : Rˣ) : R) • varM t ^ p.2))
    (fun a b => by
      have h : a.1 * a.2 + (b.1 * b.2 + 2 * a.1 * b.2) =
          Skein.detForm a b + (a + b).1 * (a + b).2 := by
        simp only [Skein.detForm, AddMonoidHom.mk'_apply, Prod.fst_add, Prod.snd_add]
        ring
      rw [SkewMonoidAlgebra.single_mul_single, SkewMonoidAlgebra.smul_single,
        ofAdd_smul_monomial, smul_mul_smul_comm, ← zpow_add₀ (varM_ne_zero t), smul_smul,
        ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, ← zpow_add, h]
      rfl)
    (by
      simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zpow_zero, Units.val_one, one_smul,
        ofAdd_zero]
      rfl)

end QHolonomic
