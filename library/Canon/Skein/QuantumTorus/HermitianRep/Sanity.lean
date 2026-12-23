/-
Tests of `Skein.QuantumTorus.hermitianRep`: for its first component, the action of the
generators and of the variable on the basis, the orders of the generators, the relation,
uniqueness, the cases `p = 1` and `p = 2`; for its second component, the Hermitian form and its
invariance under the generators.
-/
import Canon.Skein.QuantumTorus.HermitianRep
import Canon.Lemmas.Skein.QuantumTorusRankTwo
import Canon.Lemmas.Skein.CyclotomicSqrtTwo
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Tests of the Hermitian representation `E_p` of the quantum torus

All names are in the namespace `Skein.QuantumTorus`.  Below `K = Skein.cyclotomicSqrtTwoField p`,
`A = Skein.cyclotomicSqrtTwoRoot p`, `θ_l = Pi.single l 1`, and the generators of the quantum
torus are `M = e (1, 0)` and `L = e (0, 1)`.  The action of the quantum torus is the first
component `(hermitianRep p).1` and the Hermitian form is the second component
`(hermitianRep p).2`.

* `hermitianRep_m_single`, `hermitianRep_l_single`: `M θ_l = A ^ (2 * l) • θ_l` and
  `L θ_l = θ_(l + 1)`.
* `hermitianRep_T_smul`: the variable `T` acts as the scalar `A`.
* `hermitianRep_m_mul_l`: the operators satisfy `M * L = A² • (L * M)`.
* `eq_hermitianRep_of_m_of_l`: the representation is determined by the operators of `M`, `L`.
* `orderOf_hermitianRep_m`, `orderOf_hermitianRep_l`: the operators of `M` and of `L` have
  order exactly `p`.
* `hermitianRep_m_mul_l_ne`: for `p ≥ 2` the two operators do not commute.
* `not_exists_algHom_shift_two`: for `p ≥ 2` there is no representation with the same `M` in
  which `L θ_l = θ_(l + 2)`.
* `hermitianRep_one_T`, `hermitianRep_two_m_single_one`: for `p = 1` the variable acts as
  `-1`; for `p = 2`, `M θ_1 = -θ_1`.
* `hermitianRep_form_single_single`, `form_symm`, `form_self_eq_zero_iff`, `form_smul_left`,
  `form_smul_right`, `form_root_smul_single`, `form_sqrt_two_smul_single`: the basis is
  orthonormal, and the form is conjugate symmetric, definite and sesquilinear, with
  `⟨A • θ_l, A • θ_l⟩ = 1` and `⟨√2 • θ_l, √2 • θ_l⟩ = 2`.
* `form_hermitianRep_m`, `form_hermitianRep_l`: the operators of `M` and `L` preserve the form.
-/

namespace Skein

namespace QuantumTorus

open LaurentPolynomial

noncomputable section

variable {p : ℕ} [NeZero p]

/-- The character `l ↦ A ^ (2 * l)` at `1` is `A ^ 2`. -/
theorem character_one :
    hermitianRep.character p 1 =
      ((cyclotomicSqrtTwoRoot p : (cyclotomicSqrtTwoField p)ˣ) : cyclotomicSqrtTwoField p) ^ 2 := by
  have h := AddChar.zmodChar_apply' (n := p)
    (ζ := ((cyclotomicSqrtTwoRoot p : (cyclotomicSqrtTwoField p)ˣ) :
      cyclotomicSqrtTwoField p) ^ 2)
    (by rw [← pow_mul]; exact (isPrimitiveRoot_cyclotomicSqrtTwoRoot p).pow_eq_one) 1
  rw [Nat.cast_one, pow_one] at h
  exact h

/-- The operator of `M` multiplies the value at `k` by `A ^ (2 * k)`. -/
theorem hermitianRep_m_apply (v : ZMod p → cyclotomicSqrtTwoField p) (k : ZMod p) :
    (hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (1, 0)) v k =
      ((cyclotomicSqrtTwoRoot p : (cyclotomicSqrtTwoField p)ˣ) : cyclotomicSqrtTwoField p) ^
        (2 * k.val) * v k := by
  rw [hermitianRep, liftLM_l]
  change hermitianRep.character p k * v k = _
  rw [hermitianRep.character, AddChar.zmodChar_apply, pow_mul]

/-- The operator of `L` moves the value at `k - 1` to `k`. -/
theorem hermitianRep_l_apply (v : ZMod p → cyclotomicSqrtTwoField p) (k : ZMod p) :
    (hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (0, 1)) v k = v (k - 1) := by
  rw [hermitianRep, liftLM_m]
  rfl

/-- `M θ_l = A ^ (2 * l) • θ_l`. -/
theorem hermitianRep_m_single (l : ZMod p) :
    (hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (1, 0)) (Pi.single l 1) =
      ((cyclotomicSqrtTwoRoot p : (cyclotomicSqrtTwoField p)ˣ) : cyclotomicSqrtTwoField p) ^
        (2 * l.val) • (Pi.single l 1 : ZMod p → cyclotomicSqrtTwoField p) := by
  funext k
  rw [hermitianRep_m_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : k = l
  · rw [h]
  · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]

/-- `L θ_l = θ_(l + 1)`. -/
theorem hermitianRep_l_single (l : ZMod p) :
    (hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (0, 1)) (Pi.single l 1) =
      (Pi.single (l + 1) 1 : ZMod p → cyclotomicSqrtTwoField p) := by
  funext k
  rw [hermitianRep_l_apply]
  by_cases h : k = l + 1
  · rw [h, add_sub_cancel_right, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' => h (sub_eq_iff_eq_add.mp h')]

/-- A Laurent polynomial acts on the endomorphisms of `E_p` through its value at `A`. -/
theorem laurent_smul_eq (c : LaurentPolynomial ℤ)
    (f : Module.End (cyclotomicSqrtTwoField p) (ZMod p → cyclotomicSqrtTwoField p)) :
    c • f = LaurentPolynomial.eval₂ (Int.castRingHom (cyclotomicSqrtTwoField p))
      (cyclotomicSqrtTwoRoot p) c • f :=
  rfl

/-- The variable `T` of the ground ring acts as the scalar `A`. -/
theorem hermitianRep_T_smul
    (x : QuantumTorus (LaurentPolynomial ℤ) (isUnit_T (R := ℤ) 1).unit detForm) :
    (hermitianRep p).1 ((T 1 : LaurentPolynomial ℤ) • x) =
      ((cyclotomicSqrtTwoRoot p : (cyclotomicSqrtTwoField p)ˣ) : cyclotomicSqrtTwoField p) •
        (hermitianRep p).1 x := by
  rw [map_smul, laurent_smul_eq, LaurentPolynomial.eval₂_T, zpow_one]

/-- The operators of the generators satisfy `M * L = A² • (L * M)`. -/
theorem hermitianRep_m_mul_l :
    (hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (1, 0)) *
        (hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (0, 1)) =
      ((cyclotomicSqrtTwoRoot p : (cyclotomicSqrtTwoField p)ˣ) : cyclotomicSqrtTwoField p) ^ 2 •
        ((hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (0, 1)) *
          (hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (1, 0))) := by
  rw [← map_mul, l_mul_m, map_smul, map_mul, laurent_smul_eq, zpow_ofNat,
    Units.val_pow_eq_pow_val, IsUnit.unit_spec, map_pow, LaurentPolynomial.eval₂_T, zpow_one]

/-- The representation is the only algebra map with its values at `M` and `L`. -/
theorem eq_hermitianRep_of_m_of_l
    (ρ : QuantumTorus (LaurentPolynomial ℤ) (isUnit_T (R := ℤ) 1).unit detForm
      →ₐ[LaurentPolynomial ℤ]
      Module.End (cyclotomicSqrtTwoField p) (ZMod p → cyclotomicSqrtTwoField p))
    (hM : ρ (e (isUnit_T (R := ℤ) 1).unit detForm (1, 0)) =
      (hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (1, 0)))
    (hL : ρ (e (isUnit_T (R := ℤ) 1).unit detForm (0, 1)) =
      (hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (0, 1))) :
    ρ = (hermitianRep p).1 :=
  algHom_ext_lm hM hL

/-- The powers of the operator of `M`. -/
theorem hermitianRep_m_pow_apply (n : ℕ) (v : ZMod p → cyclotomicSqrtTwoField p) (k : ZMod p) :
    ((hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (1, 0)) ^ n) v k =
      hermitianRep.character p k ^ n * v k := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih, hermitianRep_m_apply, ← mul_assoc, pow_succ,
      hermitianRep.character, AddChar.zmodChar_apply, pow_mul]

/-- The powers of the operator of `L`. -/
theorem hermitianRep_l_pow_apply (n : ℕ) (v : ZMod p → cyclotomicSqrtTwoField p) (k : ZMod p) :
    ((hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (0, 1)) ^ n) v k = v (k - n) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih, hermitianRep_l_apply, Nat.cast_succ, sub_sub]

/-- The operator of `M` has order exactly `p`. -/
theorem orderOf_hermitianRep_m :
    orderOf ((hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (1, 0))) = p := by
  rw [orderOf_eq_iff (NeZero.pos p)]
  refine ⟨LinearMap.ext fun v => funext fun k => ?_, fun m hm hm0 h => ?_⟩
  · rw [hermitianRep_m_pow_apply, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one, one_mul]
    rfl
  · have h1 := congrArg (fun f : Module.End (cyclotomicSqrtTwoField p)
        (ZMod p → cyclotomicSqrtTwoField p) => f (Pi.single 1 1) 1) h
    simp only [hermitianRep_m_pow_apply, Pi.single_eq_same, mul_one, Module.End.one_apply] at h1
    rw [character_one, ← pow_mul] at h1
    exact (isPrimitiveRoot_cyclotomicSqrtTwoRoot p).pow_ne_one_of_pos_of_lt
      (Nat.mul_ne_zero two_ne_zero hm0.ne') (Nat.mul_lt_mul_of_pos_left hm two_pos) h1

/-- The operator of `L` has order exactly `p`. -/
theorem orderOf_hermitianRep_l :
    orderOf ((hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (0, 1))) = p := by
  rw [orderOf_eq_iff (NeZero.pos p)]
  refine ⟨LinearMap.ext fun v => funext fun k => ?_, fun m hm hm0 h => ?_⟩
  · rw [hermitianRep_l_pow_apply, ZMod.natCast_self, sub_zero]
    rfl
  · have h1 := congrArg (fun f : Module.End (cyclotomicSqrtTwoField p)
        (ZMod p → cyclotomicSqrtTwoField p) => f (Pi.single 0 1) (m : ZMod p)) h
    simp only [hermitianRep_l_pow_apply, sub_self, Pi.single_eq_same,
      Module.End.one_apply] at h1
    have hne : (m : ZMod p) ≠ 0 := fun h0 =>
      (Nat.not_dvd_of_pos_of_lt hm0 hm) ((ZMod.natCast_eq_zero_iff m p).mp h0)
    rw [Pi.single_eq_of_ne hne] at h1
    exact one_ne_zero h1

/-- For `p ≥ 2` the square of `A` is not `1`. -/
theorem root_sq_ne_one (hp : 2 ≤ p) :
    ((cyclotomicSqrtTwoRoot p : (cyclotomicSqrtTwoField p)ˣ) : cyclotomicSqrtTwoField p) ^ 2 ≠ 1 :=
  (isPrimitiveRoot_cyclotomicSqrtTwoRoot p).pow_ne_one_of_pos_of_lt two_ne_zero (by omega)

/-- For `p ≥ 2` the operators of `M` and `L` do not commute. -/
theorem hermitianRep_m_mul_l_ne (hp : 2 ≤ p) :
    (hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (1, 0)) *
        (hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (0, 1)) ≠
      (hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (0, 1)) *
        (hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (1, 0)) := by
  intro h
  have h1 := congrArg (fun f : Module.End (cyclotomicSqrtTwoField p)
      (ZMod p → cyclotomicSqrtTwoField p) => f (Pi.single 0 1) 1) h
  simp only [Module.End.mul_apply, hermitianRep_m_single, hermitianRep_l_single, zero_add,
    ZMod.val_zero, mul_zero, pow_zero, one_smul, Pi.smul_apply, Pi.single_eq_same,
    smul_eq_mul, mul_one] at h1
  have h2 : hermitianRep.character p 1 = 1 := by
    rw [hermitianRep.character, AddChar.zmodChar_apply, ← pow_mul]
    exact h1
  rw [character_one] at h2
  exact root_sq_ne_one hp h2

/-- For `p ≥ 2` no representation of the quantum torus on `E_p` has the same operator of `M`
and the operator `θ_l ↦ θ_(l + 2)` of `L`. -/
theorem not_exists_algHom_shift_two (hp : 2 ≤ p) :
    ¬ ∃ ρ : QuantumTorus (LaurentPolynomial ℤ) (isUnit_T (R := ℤ) 1).unit detForm
        →ₐ[LaurentPolynomial ℤ]
        Module.End (cyclotomicSqrtTwoField p) (ZMod p → cyclotomicSqrtTwoField p),
      ρ (e (isUnit_T (R := ℤ) 1).unit detForm (1, 0)) =
        (hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (1, 0)) ∧
      ∀ l : ZMod p, ρ (e (isUnit_T (R := ℤ) 1).unit detForm (0, 1)) (Pi.single l 1) =
        (Pi.single (l + 2) 1 : ZMod p → cyclotomicSqrtTwoField p) := by
  rintro ⟨ρ, hM, hL⟩
  have h := congrArg ρ (l_mul_m (A := (isUnit_T (R := ℤ) 1).unit))
  rw [map_mul, map_smul, map_mul, laurent_smul_eq, zpow_ofNat, Units.val_pow_eq_pow_val,
    IsUnit.unit_spec, map_pow, LaurentPolynomial.eval₂_T, zpow_one, hM] at h
  have hM0 : (hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (1, 0)) (Pi.single 0 1) =
      (Pi.single 0 1 : ZMod p → cyclotomicSqrtTwoField p) := by
    rw [hermitianRep_m_single, ZMod.val_zero, mul_zero, pow_zero, one_smul]
  have h1 := congrArg (fun f : Module.End (cyclotomicSqrtTwoField p)
      (ZMod p → cyclotomicSqrtTwoField p) => f (Pi.single 0 1) 2) h
  simp only [Module.End.mul_apply, LinearMap.smul_apply, hM0, hL, hermitianRep_m_apply, zero_add,
    Pi.smul_apply, Pi.single_eq_same, mul_one, smul_eq_mul] at h1
  have h2 : hermitianRep.character p 2 =
      ((cyclotomicSqrtTwoRoot p : (cyclotomicSqrtTwoField p)ˣ) : cyclotomicSqrtTwoField p) ^ 2 := by
    rw [hermitianRep.character, AddChar.zmodChar_apply, ← pow_mul]
    exact h1
  have h3 : hermitianRep.character p 2 = hermitianRep.character p 1 * hermitianRep.character p 1 := by
    rw [← AddChar.map_add_eq_mul, one_add_one_eq_two]
  rw [h3, character_one] at h2
  have h4 : ((cyclotomicSqrtTwoRoot p : (cyclotomicSqrtTwoField p)ˣ) :
      cyclotomicSqrtTwoField p) ^ 2 = 1 :=
    mul_left_cancel₀ (pow_ne_zero 2 (Units.ne_zero _)) (h2.trans (mul_one _).symm)
  exact root_sq_ne_one hp h4

/-- For `p = 1` the variable `T` acts on `E_1` as `-1`. -/
theorem hermitianRep_one_T
    (x : QuantumTorus (LaurentPolynomial ℤ) (isUnit_T (R := ℤ) 1).unit detForm) :
    (hermitianRep 1).1 ((T 1 : LaurentPolynomial ℤ) • x) = -(hermitianRep 1).1 x := by
  rw [hermitianRep_T_smul, (isPrimitiveRoot_cyclotomicSqrtTwoRoot 1).eq_neg_one_of_two_right]
  exact neg_one_smul (cyclotomicSqrtTwoField 1) ((hermitianRep 1).1 x)

/-- For `p = 2`, `M θ_1 = -θ_1`. -/
theorem hermitianRep_two_m_single_one :
    (hermitianRep 2).1 (e (isUnit_T (R := ℤ) 1).unit detForm (1, 0)) (Pi.single 1 1) =
      -(Pi.single 1 1 : ZMod 2 → cyclotomicSqrtTwoField 2) := by
  have h1 : (((cyclotomicSqrtTwoRoot 2 : (cyclotomicSqrtTwoField 2)ˣ) :
      cyclotomicSqrtTwoField 2) ^ 2) ^ 2 = 1 := by
    rw [← pow_mul]
    exact (isPrimitiveRoot_cyclotomicSqrtTwoRoot 2).pow_eq_one
  have h2 : ((cyclotomicSqrtTwoRoot 2 : (cyclotomicSqrtTwoField 2)ˣ) :
      cyclotomicSqrtTwoField 2) ^ 2 = -1 :=
    (sq_eq_one_iff.mp h1).resolve_left (root_sq_ne_one le_rfl)
  have h3 : (1 : ZMod 2).val = 1 := rfl
  rw [hermitianRep_m_single, h3, mul_one, h2]
  exact neg_one_smul (cyclotomicSqrtTwoField 2) _

/-- The basis `θ_l` is orthonormal for the Hermitian form. -/
theorem hermitianRep_form_single_single (l m : ZMod p) :
    (hermitianRep p).2 (Pi.single l 1) (Pi.single m 1) = if l = m then 1 else 0 := by
  change ∑ k, (Pi.single l 1 : ZMod p → cyclotomicSqrtTwoField p) k *
    star ((Pi.single m 1 : ZMod p → cyclotomicSqrtTwoField p) k) = _
  rw [Finset.sum_eq_single l]
  · by_cases h : l = m
    · rw [h, Pi.single_eq_same, if_pos rfl, star_one, mul_one]
    · rw [Pi.single_eq_of_ne h, star_zero, mul_zero, if_neg h]
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ l) h

/-- The form is conjugate symmetric. -/
theorem form_symm (v w : ZMod p → cyclotomicSqrtTwoField p) :
    (hermitianRep p).2 v w = star ((hermitianRep p).2 w v) := by
  change ∑ k, v k * star (w k) = star (∑ k, w k * star (v k))
  rw [star_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [star_mul', star_star, mul_comm]

/-- The form is definite: `⟨v, v⟩ = 0` only for `v = 0`. -/
theorem form_self_eq_zero_iff (v : ZMod p → cyclotomicSqrtTwoField p) :
    (hermitianRep p).2 v v = 0 ↔ v = 0 :=
  sum_mul_star_eq_zero_iff v

/-- The form is linear in the first variable. -/
theorem form_smul_left (c : cyclotomicSqrtTwoField p) (v w : ZMod p → cyclotomicSqrtTwoField p) :
    (hermitianRep p).2 (c • v) w = c * (hermitianRep p).2 v w := by
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- The form is conjugate-linear in the second variable. -/
theorem form_smul_right (c : cyclotomicSqrtTwoField p) (v w : ZMod p → cyclotomicSqrtTwoField p) :
    (hermitianRep p).2 v (c • w) = star c * (hermitianRep p).2 v w := by
  rw [LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul]

/-- The vector `A • θ_l` has norm one: the form is Hermitian, not bilinear. -/
theorem form_root_smul_single (l : ZMod p) :
    (hermitianRep p).2
        (((cyclotomicSqrtTwoRoot p : (cyclotomicSqrtTwoField p)ˣ) : cyclotomicSqrtTwoField p) •
          Pi.single l 1)
        (((cyclotomicSqrtTwoRoot p : (cyclotomicSqrtTwoField p)ˣ) : cyclotomicSqrtTwoField p) •
          Pi.single l 1) = 1 := by
  rw [form_smul_left, form_smul_right, hermitianRep_form_single_single, if_pos rfl, mul_one,
    star_cyclotomicSqrtTwoRoot, Units.mul_inv]

/-- The vector `√2 • θ_l` has square norm `2`: the field contains a square root of `2`, fixed
by the involution. -/
theorem form_sqrt_two_smul_single (l : ZMod p) :
    (hermitianRep p).2 (cyclotomicSqrtTwoSqrt p • Pi.single l 1)
      (cyclotomicSqrtTwoSqrt p • Pi.single l 1) = 2 := by
  rw [form_smul_left, form_smul_right, hermitianRep_form_single_single, if_pos rfl, mul_one,
    star_cyclotomicSqrtTwoSqrt, cyclotomicSqrtTwoSqrt_mul_self]

/-- The values of the character `l ↦ A ^ (2 * l)` have norm one. -/
theorem character_mul_star (k : ZMod p) :
    hermitianRep.character p k * star (hermitianRep.character p k) = 1 := by
  rw [hermitianRep.character, AddChar.zmodChar_apply, star_pow, star_pow,
    star_cyclotomicSqrtTwoRoot, ← mul_pow, ← mul_pow, Units.mul_inv, one_pow, one_pow]

/-- The operator of `M` preserves the Hermitian form. -/
theorem form_hermitianRep_m (v w : ZMod p → cyclotomicSqrtTwoField p) :
    (hermitianRep p).2 ((hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (1, 0)) v)
        ((hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (1, 0)) w) =
      (hermitianRep p).2 v w := by
  change ∑ k, (hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (1, 0)) v k *
    star ((hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (1, 0)) w k) =
    ∑ k, v k * star (w k)
  refine Finset.sum_congr rfl fun k _ => ?_
  have hv : (hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (1, 0)) v k =
      hermitianRep.character p k * v k := by
    rw [hermitianRep_m_apply, hermitianRep.character, AddChar.zmodChar_apply, pow_mul]
  have hw : (hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (1, 0)) w k =
      hermitianRep.character p k * w k := by
    rw [hermitianRep_m_apply, hermitianRep.character, AddChar.zmodChar_apply, pow_mul]
  rw [hv, hw, star_mul', mul_mul_mul_comm, character_mul_star, one_mul]

/-- The operator of `L` preserves the Hermitian form. -/
theorem form_hermitianRep_l (v w : ZMod p → cyclotomicSqrtTwoField p) :
    (hermitianRep p).2 ((hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (0, 1)) v)
        ((hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (0, 1)) w) =
      (hermitianRep p).2 v w := by
  change ∑ k, (hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (0, 1)) v k *
    star ((hermitianRep p).1 (e (isUnit_T (R := ℤ) 1).unit detForm (0, 1)) w k) =
    ∑ k, v k * star (w k)
  simp only [hermitianRep_l_apply]
  exact Fintype.sum_equiv (Equiv.subRight 1) _ _ fun k => rfl

end

end QuantumTorus

end Skein
