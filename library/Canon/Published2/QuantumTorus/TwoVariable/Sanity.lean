import Canon.Published2.QuantumTorus.TwoVariable
import Canon.Lemmas.Links2.QuantumTorus.TwoVariable
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Tactic.NormNum

/-!
# Tests of the quantum torus in two variables

* The relation `L M = q M L`, and the universal property, which says that there is no other one.
* The example of the sources: the action on functions of an integer, in which `L` is the shift and
  `M` the multiplication by `q ^ n`.
* The quantum torus with the relation `l m = t ^ 2 m l` is the case `q = t ^ 2`.
* For `q = 2` the generators do not commute; for `q = 1` they do.
* The elements `a(M) L ^ k`: values, products, and the expansions `∑ a_k(M) L ^ k`.
-/

namespace Published2.QuantumTorus.TwoVariableSanity

open scoped LaurentPolynomial
open LaurentPolynomial TwoVariable

variable {R : Type*} [CommRing R] (q : Rˣ)

/-! ### The presentation -/

/-- The relation of the quantum torus: `L M = q M L`. -/
theorem L_mul_M : (L q * M q : TwoVariable R q) = (q : R) • (M q * L q : TwoVariable R q) :=
  TwoVariable.L_mul_M

/-- The universal property: for units `u`, `v` of an `R`-algebra with `u v = q v u` there is exactly
one algebra map that sends `L` to `u` and `M` to `v`. -/
theorem existsUnique_algHom {B : Type*} [Ring B] [Algebra R B] (u v : Bˣ)
    (h : (u * v : B) = (q : R) • (v * u : B)) :
    ∃! f : TwoVariable R q →ₐ[R] B,
      f (L q : TwoVariable R q) = u ∧ f (M q : TwoVariable R q) = v :=
  ⟨lift u v h, ⟨lift_L u v h, lift_M u v h⟩, fun _ hf =>
    TwoVariable.algHom_ext (hf.1.trans (lift_L u v h).symm) (hf.2.trans (lift_M u v h).symm)⟩

/-- The monomials `M ^ b L ^ a` are linearly independent and span the quantum torus. -/
theorem monomials_basis :
    (LinearIndependent R fun p : ℤ × ℤ =>
      ((M q ^ p.2 * L q ^ p.1 : (TwoVariable R q)ˣ) : TwoVariable R q)) ∧
    Submodule.span R (Set.range fun p : ℤ × ℤ =>
      ((M q ^ p.2 * L q ^ p.1 : (TwoVariable R q)ˣ) : TwoVariable R q)) = ⊤ := by
  have h : (fun p : ℤ × ℤ => ((M q ^ p.2 * L q ^ p.1 : (TwoVariable R q)ˣ) : TwoVariable R q)) =
      Skein.QuantumTorus.e q _ := funext fun p => M_zpow_mul_L_zpow p.1 p.2
  rw [h]
  exact ⟨Skein.QuantumTorus.linearIndependent_e, Skein.QuantumTorus.span_e⟩

/-! ### The action on functions of an integer -/

/-- The shift `(L f)(n) = f (n + 1)` of functions of an integer, as a unit. -/
def shift (R : Type*) [CommRing R] : (Module.End R (ℤ → R))ˣ where
  val := LinearMap.funLeft R R fun n => n + 1
  inv := LinearMap.funLeft R R fun n => n - 1
  val_inv := by
    ext f n
    simp [LinearMap.funLeft]
  inv_val := by
    ext f n
    simp [LinearMap.funLeft]

/-- The multiplication `(M f)(n) = q ^ n f n` of functions of an integer, as a unit. -/
def multiplication : (Module.End R (ℤ → R))ˣ where
  val := LinearMap.pi fun n => ((q ^ n : Rˣ) : R) • LinearMap.proj n
  inv := LinearMap.pi fun n => ((q ^ (-n) : Rˣ) : R) • LinearMap.proj n
  val_inv := by
    refine LinearMap.ext fun f => funext fun n => ?_
    simp [← mul_assoc, ← Units.val_mul]
  inv_val := by
    refine LinearMap.ext fun f => funext fun n => ?_
    simp [← mul_assoc, ← Units.val_mul]

/-- The quantum torus acts on the functions of an integer: `L` by the shift, `M` by the
multiplication by `q ^ n`. -/
theorem exists_action : ∃ ρ : TwoVariable R q →ₐ[R] Module.End R (ℤ → R),
    (∀ f n, ρ (L q : TwoVariable R q) f n = f (n + 1)) ∧
      ∀ f n, ρ (M q : TwoVariable R q) f n = ((q ^ n : Rˣ) : R) * f n := by
  have h : (shift R * multiplication q : Module.End R (ℤ → R)) =
      (q : R) • (multiplication q * shift R : Module.End R (ℤ → R)) := by
    refine LinearMap.ext fun f => funext fun n => ?_
    simp [shift, multiplication, LinearMap.funLeft, zpow_add, mul_assoc, mul_left_comm]
  refine ⟨lift (shift R) (multiplication q) h, fun f n => ?_, fun f n => ?_⟩
  · rw [lift_L]
    rfl
  · rw [lift_M]
    rfl

/-! ### The torus with the relation `l m = t ^ 2 m l` -/

/-- The quantum torus with generators `l`, `m` and the relation `l m = t ^ 2 m l` is the case
`q = t ^ 2`. -/
theorem exists_algEquiv_detForm (t : Rˣ) :
    ∃ f : TwoVariable R (t ^ 2) ≃ₐ[R] Skein.QuantumTorus R t Skein.detForm,
      f (L (t ^ 2) : TwoVariable R (t ^ 2)) = Skein.QuantumTorus.e t Skein.detForm (1, 0) ∧
      f (M (t ^ 2) : TwoVariable R (t ^ 2)) = Skein.QuantumTorus.e t Skein.detForm (0, 1) := by
  have h : (Skein.QuantumTorus.eUnit t Skein.detForm (1, 0) *
      Skein.QuantumTorus.eUnit t Skein.detForm (0, 1) : Skein.QuantumTorus R t Skein.detForm) =
      ((t ^ 2 : Rˣ) : R) • (Skein.QuantumTorus.eUnit t Skein.detForm (0, 1) *
        Skein.QuantumTorus.eUnit t Skein.detForm (1, 0)) := by
    rw [Skein.QuantumTorus.coe_eUnit, Skein.QuantumTorus.coe_eUnit,
      Skein.QuantumTorus.e_mul_e_comm,
      show Skein.detForm (1, 0) (0, 1) - Skein.detForm (0, 1) (1, 0) = (2 : ℕ) from rfl,
      zpow_natCast]
  set f := lift _ _ h with hf
  have hfe : ∀ a : ℤ × ℤ, f (Skein.QuantumTorus.e (t ^ 2) _ a) =
      ((t ^ (-(a.1 * a.2)) : Rˣ) : R) • Skein.QuantumTorus.e t Skein.detForm a := by
    intro a
    rw [hf, lift_e, Skein.QuantumTorus.eUnit_zpow _ rfl, Skein.QuantumTorus.eUnit_zpow _ rfl,
      Units.val_mul, Skein.QuantumTorus.coe_eUnit, Skein.QuantumTorus.coe_eUnit,
      Skein.QuantumTorus.e_mul_e]
    congr 3
    · simp [Skein.detForm, mul_comm]
    · simp
  have hbij : Function.Bijective f := by
    set b := Skein.QuantumTorus.basis (R := R) t Skein.detForm with hb
    set u : ℤ × ℤ → Rˣ := fun a => t ^ (-(a.1 * a.2)) with hu
    have h1 : f.toLinearMap = ((Skein.QuantumTorus.basis (t ^ 2) _).equiv (b.unitsSMul u)
        (Equiv.refl _)).toLinearMap := by
      refine (Skein.QuantumTorus.basis (t ^ 2) _).ext fun a => ?_
      rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply,
        Module.Basis.unitsSMul_apply, hb, Skein.QuantumTorus.basis_apply,
        Skein.QuantumTorus.basis_apply]
      exact hfe a
    have h2 : (f : TwoVariable R (t ^ 2) → Skein.QuantumTorus R t Skein.detForm) =
        (Skein.QuantumTorus.basis (t ^ 2) _).equiv (b.unitsSMul u) (Equiv.refl _) :=
      funext fun x => congrArg (fun g => g x) h1
    rw [h2]
    exact LinearEquiv.bijective _
  exact ⟨AlgEquiv.ofBijective f hbij, lift_L _ _ h, lift_M _ _ h⟩

/-! ### Commutation -/

/-- Over the rational numbers, at `q = 2`, the generators do not commute. -/
theorem L_mul_M_ne (q : ℚˣ) (hq : (q : ℚ) = 2) :
    (L q * M q : TwoVariable ℚ q) ≠ M q * L q := by
  intro h
  rw [L_mul_M, hq, two_smul] at h
  have h1 : ((M q * L q : (TwoVariable ℚ q)ˣ) : TwoVariable ℚ q) = 0 := by
    rw [Units.val_mul]
    exact add_eq_left.mp h
  have h2 := M_zpow_mul_L_zpow (q := q) 1 1
  rw [zpow_one, zpow_one, h1] at h2
  exact Skein.QuantumTorus.e_ne_zero _ h2.symm

/-- At `q = 1` the generators commute. -/
theorem L_mul_M_one : (L (1 : Rˣ) * M (1 : Rˣ) : TwoVariable R 1) = M (1 : Rˣ) * L (1 : Rˣ) := by
  rw [L_mul_M, Units.val_one, one_smul]

/-! ### The elements `a(M) L ^ k` -/

/-- The element with the coefficient `1` and the exponent `0` is `1`. -/
theorem term_one_zero : term q 1 0 = 1 := by
  rw [term, smeval_one, zpow_zero, Units.val_one, one_mul]

/-- The element with the coefficient `1` and the exponent `1` is `L`. -/
theorem term_one_one : term q 1 1 = L q := by
  rw [term, smeval_one, zpow_one, one_mul]

/-- The element with the coefficient `T` and the exponent `0` is `M`. -/
theorem term_T_zero : term q (T 1) 0 = M q := by
  rw [term, smeval_T_pow, zpow_zero, Units.val_one, mul_one, zpow_one]

/-- The element with the coefficient `3 - T⁻¹` and the exponent `2` is `3 L ^ 2 - M⁻¹ L ^ 2`. -/
theorem term_example : term q (C 3 - T (-1)) 2 =
    (3 : R) • (L q ^ 2 : TwoVariable R q) -
      (((M q)⁻¹ : (TwoVariable R q)ˣ) : TwoVariable R q) * (L q ^ 2 : TwoVariable R q) := by
  have h : (C 3 - T (-1) : R[T;T⁻¹]) = C 3 * T 0 + C (-1) * T (-1) := by
    rw [T_zero, mul_one, map_neg, map_one, neg_one_mul, sub_eq_add_neg]
  have h2 : ((L q ^ (2 : ℤ) : (TwoVariable R q)ˣ) : TwoVariable R q) = L q ^ 2 := by
    rw [← Units.val_pow_eq_pow_val]
    rfl
  rw [h, term, smeval_add, smeval_C_mul_T_n, smeval_C_mul_T_n, add_mul, zpow_zero, Units.val_one,
    smul_mul_assoc, one_mul, neg_smul, one_smul, zpow_neg_one, neg_mul, h2, ← sub_eq_add_neg]

/-- The product of `a(M) L ^ k` and `b(M) L ^ l` is `a(M) b(q ^ k M) L ^ (k + l)`. -/
theorem term_mul_term (a b : R[T;T⁻¹]) (k l : ℤ) :
    term q a k * term q b l = term q (a * b.smeval (scaledVariable (q ^ k))) (k + l) :=
  TwoVariable.term_mul_term a b k l

/-- Every element of the quantum torus is in exactly one way a finite sum `∑ a_k(M) L ^ k`. -/
theorem existsUnique_expansion (x : TwoVariable R q) :
    ∃! c : ℤ →₀ R[T;T⁻¹], x = c.sum fun k a => term q a k := by
  refine ⟨(expansion q).symm x, ?_, fun c hc => ?_⟩
  · exact ((expansion q).apply_symm_apply x).symm.trans (expansion_apply _)
  · rw [LinearEquiv.eq_symm_apply, expansion_apply, ← hc]

end Published2.QuantumTorus.TwoVariableSanity
