import Canon.RingTheory.NoncommutativeTorus.Laurent
import Canon.Lemmas.NoncommutativeTorus.Laurent
import Canon.Lemmas.NoncommutativeTorus.LaurentFreeGroup
import Canon.Lemmas.NoncommutativeTorus.LaurentRegular
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the Laurent polynomial model of the noncommutative torus

Values of the parameter `t = exp (π i θ)`, the relations and the universal property of
`NoncommutativeTorus.LaurentAlgebra θ`, Rieffel's multiplication rule and the basis `e p q`,
examples at `θ = 0`, `θ = 1 / 2` and for every `θ`, the comparison with the other models of the
quantum torus in the library, the Laurent algebra at a real `θ` inside the rotation algebra, and
the `Θ`-invariant subalgebra with the noncommutative cosines.
-/

namespace NoncommutativeTorus

namespace LaurentAlgebraTest

open LaurentAlgebra

/-! ### The parameter -/

/-- At `θ = 0` the parameter is `1`. -/
theorem parameter_zero_eq : parameter 0 = 1 :=
  parameter_zero

/-- At `θ = 1` the parameter is `exp (π i) = -1`. -/
theorem parameter_one_eq : parameter 1 = -1 :=
  parameter_one

/-- At `θ = 1 / 2` the parameter is `exp (π i / 2) = i`. -/
theorem parameter_half_eq : parameter (1 / 2) = Complex.I :=
  parameter_half

/-- At `θ = 2` the parameter is `exp (2 π i) = 1`. -/
theorem parameter_two_eq : parameter 2 = 1 := by
  rw [show (2 : ℂ) = 1 + 1 by norm_num, parameter_add, parameter_one]
  norm_num

/-- The parameter turns sums into products. -/
theorem parameter_add_eq (θ θ' : ℂ) : parameter (θ + θ') = parameter θ * parameter θ' :=
  parameter_add θ θ'

/-- Every nonzero complex number is the parameter of some `θ`. -/
theorem exists_parameter_eq (z : ℂ) (hz : z ≠ 0) : ∃ θ : ℂ, parameter θ = z :=
  parameter_surjective hz

/-- The parameter is never zero. -/
theorem parameter_ne_zero' (θ : ℂ) : parameter θ ≠ 0 :=
  parameter_ne_zero θ

/-- For real `θ` the parameter lies on the unit circle. -/
theorem norm_parameter_real (x : ℝ) : ‖parameter x‖ = 1 :=
  norm_parameter_ofReal x

/-- For `θ = i`, which is not real, the parameter is `exp (-π)`, off the unit circle. -/
theorem parameter_I_eq : parameter Complex.I = Real.exp (-Real.pi) := by
  rw [parameter, mul_assoc, Complex.I_mul_I, mul_neg_one, Complex.ofReal_exp]
  push_cast
  rfl

/-- Integer powers of the parameter: `t ^ n = exp (π i θ n)`. -/
theorem parameter_zpow_eq (θ : ℂ) (n : ℤ) :
    parameter θ ^ n = Complex.exp (Real.pi * Complex.I * θ * n) := by
  rw [parameter, ← Complex.exp_int_mul, mul_comm]

/-- The commutation factor is `t ^ 2 = exp (2 π i θ)`. -/
theorem commFactor_eq_exp_two_pi (θ : ℂ) :
    commFactor θ = Complex.exp (2 * Real.pi * Complex.I * θ) :=
  commFactor_eq_exp θ

/-- At `θ = 1 / 2` the commutation factor is `-1`. -/
theorem commFactor_half_eq : commFactor (1 / 2) = -1 := by
  rw [commFactor_eq_sq, parameter_half, Complex.I_sq]

/-- At `θ = 1` the commutation factor is `1`. -/
theorem commFactor_one_eq : commFactor 1 = 1 := by
  rw [commFactor_eq_sq, parameter_one]
  norm_num

/-! ### The generators and their relations -/

/-- The generators `l`, `m` are the classes of the two letters of the free group, and `lInv`,
`mInv` are the classes of the inverses of the letters. -/
theorem generators_eq_mk (θ : ℂ) :
    l θ = RingQuot.mkAlgHom ℂ (Rel θ) (MonoidAlgebra.single (FreeGroup.of 0) 1) ∧
      lInv θ = RingQuot.mkAlgHom ℂ (Rel θ) (MonoidAlgebra.single (FreeGroup.of 0)⁻¹ 1) ∧
      m θ = RingQuot.mkAlgHom ℂ (Rel θ) (MonoidAlgebra.single (FreeGroup.of 1) 1) ∧
      mInv θ = RingQuot.mkAlgHom ℂ (Rel θ) (MonoidAlgebra.single (FreeGroup.of 1)⁻¹ 1) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `l⁻¹` is a right inverse of `l`. -/
theorem l_mul_lInv_eq_one (θ : ℂ) : l θ * lInv θ = 1 :=
  l_mul_lInv θ

/-- `l⁻¹` is a left inverse of `l`. -/
theorem lInv_mul_l_eq_one (θ : ℂ) : lInv θ * l θ = 1 :=
  lInv_mul_l θ

/-- `m⁻¹` is a right inverse of `m`. -/
theorem m_mul_mInv_eq_one (θ : ℂ) : m θ * mInv θ = 1 :=
  m_mul_mInv θ

/-- `m⁻¹` is a left inverse of `m`. -/
theorem mInv_mul_m_eq_one (θ : ℂ) : mInv θ * m θ = 1 :=
  mInv_mul_m θ

/-- The units `lUnit`, `mUnit` are the generators `l`, `m`, with inverses `lInv`, `mInv`. -/
theorem coe_units (θ : ℂ) :
    (lUnit θ : LaurentAlgebra θ) = l θ ∧ (mUnit θ : LaurentAlgebra θ) = m θ ∧
      (((lUnit θ)⁻¹ : (LaurentAlgebra θ)ˣ) : LaurentAlgebra θ) = lInv θ ∧
      (((mUnit θ)⁻¹ : (LaurentAlgebra θ)ˣ) : LaurentAlgebra θ) = mInv θ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The relation `l * m = t ^ 2 • (m * l)` with `t = exp (π i θ)`. -/
theorem l_mul_m_eq_parameter_sq_smul (θ : ℂ) : l θ * m θ = parameter θ ^ 2 • (m θ * l θ) :=
  l_mul_m_eq_sq_smul θ

/-- The relation in exponential form: `l * m = exp (2 π i θ) • (m * l)`. -/
theorem l_mul_m_eq_exp_smul (θ : ℂ) :
    l θ * m θ = Complex.exp (2 * Real.pi * Complex.I * θ) • (m θ * l θ) := by
  rw [← commFactor_eq_exp]
  exact l_mul_m θ

/-- At `θ = 1 / 2` the generators anticommute. -/
theorem l_mul_m_half : l (1 / 2) * m (1 / 2) = -(m (1 / 2) * l (1 / 2)) := by
  rw [l_mul_m, commFactor_half_eq, neg_one_smul]

/-- At `θ = 1 / 2` the generators do not commute. -/
theorem l_mul_m_ne_m_mul_l_half : l (1 / 2) * m (1 / 2) ≠ m (1 / 2) * l (1 / 2) :=
  l_mul_m_ne (by
    rw [← commFactor_eq_sq, commFactor_half_eq]
    norm_num)

/-- The generators do not commute unless `t ^ 2 = 1`. -/
theorem l_mul_m_ne_m_mul_l (θ : ℂ) (h : parameter θ ^ 2 ≠ 1) : l θ * m θ ≠ m θ * l θ :=
  l_mul_m_ne h

/-- The Laurent algebra is commutative exactly when `t ^ 2 = 1`. -/
theorem mul_comm_iff (θ : ℂ) :
    (∀ x y : LaurentAlgebra θ, x * y = y * x) ↔ parameter θ ^ 2 = 1 :=
  ⟨fun h => by
    by_contra hne
    exact l_mul_m_ne hne (h _ _), fun h => mul_comm_of_sq_eq_one h⟩

/-- At `θ = 0` the Laurent algebra is commutative. -/
theorem mul_comm_zero (x y : LaurentAlgebra 0) : x * y = y * x :=
  mul_comm_of_sq_eq_one (by rw [parameter_zero, one_pow]) x y

/-- At `θ = 1`, where `t = -1`, the Laurent algebra is commutative. -/
theorem mul_comm_one (x y : LaurentAlgebra 1) : x * y = y * x :=
  mul_comm_of_sq_eq_one (by rw [parameter_one]; norm_num) x y

/-- The Laurent algebra is not the zero ring. -/
theorem nontrivial_laurentAlgebra (θ : ℂ) : Nontrivial (LaurentAlgebra θ) :=
  LaurentAlgebra.nontrivial θ

/-- The four generators generate the Laurent algebra. -/
theorem adjoin_generators_eq_top (θ : ℂ) :
    Algebra.adjoin ℂ {l θ, lInv θ, m θ, mInv θ} = ⊤ :=
  adjoin_generators θ

/-! ### The universal property -/

/-- The Laurent algebra is subject only to its defining relations: for units `L`, `M` of a
complex algebra with `L * M = exp (2 π i θ) • (M * L)` there is exactly one algebra map sending
`l` to `L` and `m` to `M`. -/
theorem existsUnique_algHom (θ : ℂ) {B : Type} [Ring B] [Algebra ℂ B] (L M : Bˣ)
    (h : (L : B) * M = Complex.exp (2 * Real.pi * Complex.I * θ) • ((M : B) * L)) :
    ∃! φ : LaurentAlgebra θ →ₐ[ℂ] B, φ (l θ) = L ∧ φ (m θ) = M :=
  existsUnique_lift L M (by rw [commFactor_eq_exp]; exact h)

/-- An algebra map out of the Laurent algebra sends `l⁻¹` and `m⁻¹` to the inverses of the
images of `l` and `m`. -/
theorem algHom_lInv_mInv (θ : ℂ) {B : Type} [Ring B] [Algebra ℂ B]
    (φ : LaurentAlgebra θ →ₐ[ℂ] B) :
    φ (l θ) * φ (lInv θ) = 1 ∧ φ (lInv θ) * φ (l θ) = 1 ∧ φ (m θ) * φ (mInv θ) = 1 ∧
      φ (mInv θ) * φ (m θ) = 1 := by
  simp only [← map_mul, l_mul_lInv, lInv_mul_l, m_mul_mInv, mInv_mul_m, map_one, and_self]

/-- At `θ = 0` the Laurent algebra has characters: the evaluation at the point `(2, 3)`. -/
theorem exists_character_zero : ∃ φ : LaurentAlgebra 0 →ₐ[ℂ] ℂ, φ (l 0) = 2 ∧ φ (m 0) = 3 :=
  ⟨lift 0 (Units.mk0 2 two_ne_zero) (Units.mk0 3 three_ne_zero)
    (by rw [commFactor_eq_sq, parameter_zero, one_pow, one_smul, mul_comm]),
    lift_l _ _ _, lift_m _ _ _⟩

/-- At `θ = 1 / 2` the Laurent algebra has no character: the images of `l` and `m` would be
nonzero complex numbers that anticommute. -/
theorem isEmpty_character_half : IsEmpty (LaurentAlgebra (1 / 2) →ₐ[ℂ] ℂ) := by
  refine ⟨fun φ => ?_⟩
  have h := congrArg φ l_mul_m_half
  rw [map_mul, map_neg, map_mul, mul_comm (φ (m (1 / 2)))] at h
  have h0 : φ (l (1 / 2)) * φ (m (1 / 2)) = 0 := by
    linear_combination (1 / 2 : ℂ) * h
  have h1 : φ (l (1 / 2) * m (1 / 2)) * φ (mInv (1 / 2) * lInv (1 / 2)) = 1 := by
    rw [← map_mul, mul_assoc, ← mul_assoc (m (1 / 2)), m_mul_mInv, one_mul, l_mul_lInv, map_one]
  rw [map_mul, h0, zero_mul] at h1
  exact zero_ne_one h1

/-! ### The representation by a shift and a multiplication operator -/

/-- For every `θ` the Laurent algebra acts on the complex functions on the integers with `l`
the shift `f ↦ f (· + 1)` and `m` the multiplication of `f n` by `exp (2 π i θ n)`. -/
theorem exists_shift_representation (θ : ℂ) :
    ∃ φ : LaurentAlgebra θ →ₐ[ℂ] Module.End ℂ (ℤ → ℂ),
      (∀ (f : ℤ → ℂ) (n : ℤ), φ (l θ) f n = f (n + 1)) ∧
        ∀ (f : ℤ → ℂ) (n : ℤ),
          φ (m θ) f n = Complex.exp (2 * Real.pi * Complex.I * θ * n) * f n := by
  refine ⟨shiftRep θ, shiftRep_l θ, fun f n => ?_⟩
  rw [shiftRep_m, parameter_zpow_eq]
  congr 2
  push_cast
  ring

/-- In the shift representation the vector `e p q` acts by
`f ↦ (n ↦ exp (π i θ q (2 n + p)) * f (n + p))`. -/
theorem shift_representation_e (θ : ℂ) (p q : ℤ) (f : ℤ → ℂ) (n : ℤ) :
    shiftRep θ (e θ p q) f n =
      Complex.exp (Real.pi * Complex.I * θ * (q * (2 * n + p))) * f (n + p) := by
  rw [shiftRep_e, parameter_zpow_eq]
  congr 2
  push_cast
  ring

/-! ### The vectors `e p q` -/

/-- The vector `e p q` is `t ^ (-(p * q)) • (l ^ p * m ^ q)`, with integer powers of the
generators taken among the units. -/
theorem e_eq_smul_zpow_mul_zpow (θ : ℂ) (p q : ℤ) :
    e θ p q = parameter θ ^ (-(p * q)) •
      ((lUnit θ ^ p * mUnit θ ^ q : (LaurentAlgebra θ)ˣ) : LaurentAlgebra θ) :=
  rfl

/-- `e 0 0 = 1`. -/
theorem e_zero_zero_eq (θ : ℂ) : e θ 0 0 = 1 :=
  e_zero_zero θ

/-- `e 1 0 = l`. -/
theorem e_one_zero_eq (θ : ℂ) : e θ 1 0 = l θ :=
  e_one_zero θ

/-- `e 0 1 = m`. -/
theorem e_zero_one_eq (θ : ℂ) : e θ 0 1 = m θ :=
  e_zero_one θ

/-- `e (-1) 0 = l⁻¹`. -/
theorem e_neg_one_zero_eq (θ : ℂ) : e θ (-1) 0 = lInv θ :=
  e_neg_one_zero θ

/-- `e 0 (-1) = m⁻¹`. -/
theorem e_zero_neg_one_eq (θ : ℂ) : e θ 0 (-1) = mInv θ :=
  e_zero_neg_one θ

/-- `e 1 1 = t⁻¹ • (l * m)`. -/
theorem e_one_one_eq (θ : ℂ) : e θ 1 1 = (parameter θ)⁻¹ • (l θ * m θ) :=
  e_one_one θ

/-- `e 1 1 = t • (m * l)`: the vector `e 1 1` lies halfway between `l * m` and `m * l`. -/
theorem e_one_one_eq_smul_m_mul_l (θ : ℂ) : e θ 1 1 = parameter θ • (m θ * l θ) := by
  rw [m_mul_l_eq, smul_smul, mul_inv_cancel₀ (parameter_ne_zero θ), one_smul]

/-- `e 2 3 = t ^ (-6) • (l ^ 2 * m ^ 3)`, with powers in the algebra. -/
theorem e_two_three_eq (θ : ℂ) : e θ 2 3 = parameter θ ^ (-6 : ℤ) • (l θ ^ 2 * m θ ^ 3) := by
  rw [e]
  norm_num [coe_lUnit, coe_mUnit]

/-- Rieffel's multiplication rule:
`e p q * e r s = t ^ (p * s - q * r) • e (p + r) (q + s)`. -/
theorem e_mul_e_rieffel (θ : ℂ) (p q r s : ℤ) :
    e θ p q * e θ r s = parameter θ ^ (p * s - q * r) • e θ (p + r) (q + s) :=
  e_mul_e θ p q r s

/-- Rieffel's multiplication rule in exponential form:
`e p q * e r s = exp (π i θ (p s - q r)) • e (p + r) (q + s)`. -/
theorem e_mul_e_exp (θ : ℂ) (p q r s : ℤ) :
    e θ p q * e θ r s =
      Complex.exp (Real.pi * Complex.I * θ * (p * s - q * r)) • e θ (p + r) (q + s) := by
  rw [e_mul_e, parameter_zpow_eq]
  push_cast
  rfl

/-- A value of the rule: `e 1 2 * e 3 4 = t ^ (-2) • e 4 6`. -/
theorem e_one_two_mul_e_three_four (θ : ℂ) :
    e θ 1 2 * e θ 3 4 = parameter θ ^ (-2 : ℤ) • e θ 4 6 := by
  rw [e_mul_e]
  norm_num

/-- The vectors `e p q` commute up to a power of `t ^ 2`. -/
theorem e_mul_e_comm_eq (θ : ℂ) (p q r s : ℤ) :
    e θ p q * e θ r s = parameter θ ^ (2 * (p * s - q * r)) • (e θ r s * e θ p q) :=
  e_mul_e_comm θ p q r s

/-- The inverse of `e p q` is `e (-p) (-q)`. -/
theorem e_mul_e_neg_eq_one (θ : ℂ) (p q : ℤ) : e θ p q * e θ (-p) (-q) = 1 :=
  e_mul_e_neg θ p q

/-- The vectors `e p q` are linearly independent over the complex numbers. -/
theorem e_linearIndependent (θ : ℂ) : LinearIndependent ℂ fun a : ℤ × ℤ => e θ a.1 a.2 :=
  linearIndependent_e θ

/-- The vectors `e p q` span the Laurent algebra. -/
theorem e_span_eq_top (θ : ℂ) :
    Submodule.span ℂ (Set.range fun a : ℤ × ℤ => e θ a.1 a.2) = ⊤ :=
  span_e θ

/-- The vectors `e p q` form a basis of the Laurent algebra. -/
theorem exists_basis_e (θ : ℂ) :
    ∃ b : Module.Basis (ℤ × ℤ) ℂ (LaurentAlgebra θ), ∀ p q : ℤ, b (p, q) = e θ p q :=
  ⟨basis θ, fun p q => basis_apply θ (p, q)⟩

/-- The vectors `e p q` are pairwise different: `e 1 0 ≠ e 0 1`, that is, `l ≠ m`. -/
theorem l_ne_m (θ : ℂ) : l θ ≠ m θ := by
  rw [← e_one_zero, ← e_zero_one]
  exact fun h => absurd (e_injective θ (a₁ := (1, 0)) (a₂ := (0, 1)) h) (by decide)

/-- The monomials `l ^ p * m ^ q` are not all that there is to a basis vector: `l * m` is not
`e 1 1` unless `t = 1`. -/
theorem l_mul_m_ne_e_one_one (θ : ℂ) (h : parameter θ ≠ 1) : l θ * m θ ≠ e θ 1 1 := by
  rw [l_mul_m_eq]
  intro hc
  have h1 : (parameter θ - 1) • e θ 1 1 = 0 := by
    rw [sub_smul, one_smul, hc, sub_self]
  rcases smul_eq_zero.mp h1 with h2 | h2
  · exact h (sub_eq_zero.mp h2)
  · exact (linearIndependent_e θ).ne_zero (1, 1) h2

/-! ### Examples -/

/-- At `θ = 0` the Laurent algebra is the algebra of complex Laurent polynomials in two
variables, the functions on the classical torus: `e p q` is the monomial of `(p, q)`. -/
theorem exists_algEquiv_laurentPolynomial :
    ∃ φ : LaurentAlgebra 0 ≃ₐ[ℂ] AddMonoidAlgebra ℂ (ℤ × ℤ),
      ∀ p q : ℤ, φ (e 0 p q) = AddMonoidAlgebra.single (p, q) 1 :=
  ⟨equivLaurentPolynomial, toLaurentPolynomial_e⟩

/-- At `θ = 1 / 2`, where `l * m = -(m * l)`, the Laurent algebra is represented by the Pauli
matrices: `l`, `m` and `e 1 1` act as `σ_z`, `σ_x` and `σ_y`. -/
theorem exists_pauli_representation :
    ∃ φ : LaurentAlgebra (1 / 2) →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      φ (l (1 / 2)) = !![1, 0; 0, -1] ∧ φ (m (1 / 2)) = !![0, 1; 1, 0] ∧
        φ (e (1 / 2) 1 1) = !![0, -Complex.I; Complex.I, 0] := by
  have hz : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, -1] = 1 := by
    simp [Matrix.one_fin_two]
  have hx : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 1, 0] = 1 := by
    simp [Matrix.one_fin_two]
  let L : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨!![1, 0; 0, -1], !![1, 0; 0, -1], hz, hz⟩
  let M : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], hx, hx⟩
  have h : (L : Matrix (Fin 2) (Fin 2) ℂ) * M =
      commFactor (1 / 2) • ((M : Matrix (Fin 2) (Fin 2) ℂ) * L) := by
    rw [commFactor_half_eq]
    simp [L, M]
  refine ⟨lift (1 / 2) L M h, lift_l L M h, lift_m L M h, ?_⟩
  rw [e_one_one, map_smul, map_mul, lift_l, lift_m, parameter_half]
  simp [L, M]

/-! ### Comparison with the other models of the quantum torus -/

/-- The Laurent algebra is the twisted group algebra of `ℤ × ℤ` with the determinant form at the
unit `t`, in which Rieffel's rule is the definition of the product: an isomorphism sends `e p q`
to the basis vector of `(p, q)` and the `Θ`-invariant subalgebra onto the symmetric part. -/
theorem exists_algEquiv_quantumTorus (θ : ℂ) :
    ∃ φ : LaurentAlgebra θ ≃ₐ[ℂ]
        Skein.QuantumTorus ℂ (Units.mk0 (parameter θ) (parameter_ne_zero θ)) Skein.detForm,
      (∀ p q : ℤ, φ (e θ p q) =
        Skein.QuantumTorus.e (Units.mk0 (parameter θ) (parameter_ne_zero θ)) Skein.detForm
          (p, q)) ∧
      (invariantSubalgebra θ).map φ.toAlgHom =
        Skein.QuantumTorus.symmetricSubalgebra (Units.mk0 (parameter θ) (parameter_ne_zero θ))
          Skein.detForm :=
  ⟨equivQuantumTorus θ, equivQuantumTorus_e θ, map_invariantSubalgebra θ⟩

/-- The Laurent algebra is the quotient `QuantumTorus ℂ t` of the group algebra of the free
group on two letters by the relation `l * m = t ^ 2 • (m * l)`: an isomorphism matches the
generators, sends `e p q` to `QuantumTorus.rieffelGen t p q` and carries the `Θ`-invariant
subalgebra onto `QuantumTorus.invariantSubalgebra t`. -/
theorem exists_algEquiv_freeGroupQuotient (θ : ℂ) :
    ∃ φ : LaurentAlgebra θ ≃ₐ[ℂ] QuantumTorus ℂ (Units.mk0 (parameter θ) (parameter_ne_zero θ)),
      φ (l θ) = QuantumTorus.l (Units.mk0 (parameter θ) (parameter_ne_zero θ)) ∧
      φ (m θ) = QuantumTorus.m (Units.mk0 (parameter θ) (parameter_ne_zero θ)) ∧
      (∀ p q : ℤ, φ (e θ p q) =
        QuantumTorus.rieffelGen (Units.mk0 (parameter θ) (parameter_ne_zero θ)) p q) ∧
      (invariantSubalgebra θ).map φ.toAlgHom =
        QuantumTorus.invariantSubalgebra (Units.mk0 (parameter θ) (parameter_ne_zero θ)) :=
  ⟨equivFreeGroupQuotient θ, equivFreeGroupQuotient_l θ, equivFreeGroupQuotient_m θ,
    equivFreeGroupQuotient_e θ, map_invariantSubalgebra_equivFreeGroupQuotient θ⟩

/-! ### Real `θ`: the Laurent algebra inside the rotation algebra -/

open scoped lp in
/-- For real `θ` the Laurent algebra is the algebra of noncommutative Laurent polynomials inside
the rotation algebra `A_θ`, the closure of the algebra generated by Rieffel's operators on
`ℓ²(ℤ × ℤ)`: an injective algebra map sends `e p q` to Rieffel's operator of `(p, q)`, and the
closure of its image is `A_θ`. -/
theorem exists_injective_algHom_regularRotationAlgebra (θ : ℝ) :
    ∃ ρ : LaurentAlgebra θ →ₐ[ℂ] (ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)),
      Function.Injective ρ ∧ (∀ p q : ℤ, ρ (e θ p q) = RotationAlgebra.regularUnitary θ p q) ∧
        closure (Set.range ρ) = (regularRotationAlgebra θ : Set (ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ))) :=
  ⟨regularRep θ, regularRep_injective θ, regularRep_e θ, closure_range_regularRep θ⟩

open scoped lp in
/-- Such a map sends `l`, `m` and all the vectors `e p q` to unitary operators: the adjoint of
the image of `e p q` is the image of its inverse `e (-p) (-q)`. -/
theorem star_algHom_e (θ : ℝ)
    (ρ : LaurentAlgebra θ →ₐ[ℂ] (ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)))
    (hρ : ∀ p q : ℤ, ρ (e θ p q) = RotationAlgebra.regularUnitary θ p q) (p q : ℤ) :
    star (ρ (e θ p q)) = ρ (e θ (-p) (-q)) ∧ star (ρ (e θ p q)) * ρ (e θ p q) = 1 := by
  have h : star (ρ (e θ p q)) = ρ (e θ (-p) (-q)) := by
    rw [hρ, hρ, regularUnitary_star]
  refine ⟨h, ?_⟩
  rw [h, ← map_mul]
  have h1 := e_mul_e_neg θ (-p) (-q)
  rw [neg_neg, neg_neg] at h1
  rw [h1, map_one]

/-! ### The endomorphism `Θ` -/

/-- `Θ` sends the generators to their inverses. -/
theorem theta_generators (θ : ℂ) :
    theta θ (l θ) = lInv θ ∧ theta θ (m θ) = mInv θ ∧ theta θ (lInv θ) = l θ ∧
      theta θ (mInv θ) = m θ :=
  ⟨theta_l θ, theta_m θ, theta_lInv θ, theta_mInv θ⟩

/-- `Θ (e p q) = e (-p) (-q)`. -/
theorem theta_e_eq (θ : ℂ) (p q : ℤ) : theta θ (e θ p q) = e θ (-p) (-q) :=
  theta_e θ p q

/-- `Θ` is determined by its values `e (-p) (-q)` on the vectors `e p q`. -/
theorem eq_theta_of_forall_e (θ : ℂ) (φ : LaurentAlgebra θ →ₐ[ℂ] LaurentAlgebra θ)
    (h : ∀ p q : ℤ, φ (e θ p q) = e θ (-p) (-q)) : φ = theta θ :=
  algHom_ext (by rw [← e_one_zero, h, theta_e]) (by rw [← e_zero_one, h, theta_e])

/-- `Θ` has order two. -/
theorem theta_theta_eq (θ : ℂ) (x : LaurentAlgebra θ) : theta θ (theta θ x) = x :=
  theta_theta θ x

/-- `Θ` is an automorphism. -/
theorem theta_bijective' (θ : ℂ) : Function.Bijective (theta θ) :=
  theta_bijective θ

/-- `Θ` is not the identity: `Θ l ≠ l`. -/
theorem theta_l_ne_l (θ : ℂ) : theta θ (l θ) ≠ l θ :=
  l_notMem_invariantSubalgebra θ

/-! ### The `Θ`-invariant subalgebra and the noncommutative cosines -/

/-- The invariant subalgebra consists of the elements fixed by `Θ`. -/
theorem mem_invariantSubalgebra_iff (θ : ℂ) (x : LaurentAlgebra θ) :
    x ∈ invariantSubalgebra θ ↔ theta θ x = x :=
  mem_invariantSubalgebra

/-- The noncommutative cosine of `(p, q)` is `e p q + e (-p) (-q)`. -/
theorem cosine_eq (θ : ℂ) (p q : ℤ) : cosine θ p q = e θ p q + e θ (-p) (-q) :=
  rfl

/-- The noncommutative cosines are invariant. -/
theorem cosine_mem (θ : ℂ) (p q : ℤ) : cosine θ p q ∈ invariantSubalgebra θ :=
  cosine_mem_invariantSubalgebra θ p q

/-- `l + l⁻¹`, the cosine of `(1, 0)`, is invariant. -/
theorem l_add_lInv_mem (θ : ℂ) : l θ + lInv θ ∈ invariantSubalgebra θ := by
  have h := cosine_mem_invariantSubalgebra θ 1 0
  rwa [cosine, neg_zero, e_one_zero, e_neg_one_zero] at h

/-- `m + m⁻¹`, the cosine of `(0, 1)`, is invariant. -/
theorem m_add_mInv_mem (θ : ℂ) : m θ + mInv θ ∈ invariantSubalgebra θ := by
  have h := cosine_mem_invariantSubalgebra θ 0 1
  rwa [cosine, neg_zero, e_zero_one, e_zero_neg_one] at h

/-- The cosine of `(0, 0)` is `2`. -/
theorem cosine_zero_zero (θ : ℂ) : cosine θ 0 0 = 2 := by
  rw [cosine, neg_zero, e_zero_zero, one_add_one_eq_two]

/-- The cosine is even: the cosines of `(p, q)` and `(-p, -q)` agree. -/
theorem cosine_neg (θ : ℂ) (p q : ℤ) : cosine θ (-p) (-q) = cosine θ p q := by
  rw [cosine, cosine, neg_neg, neg_neg, add_comm]

/-- The generator `l` is not invariant. -/
theorem l_notMem (θ : ℂ) : l θ ∉ invariantSubalgebra θ :=
  l_notMem_invariantSubalgebra θ

/-- A vector `e p q` is invariant only for `p = q = 0`. -/
theorem e_mem_iff (θ : ℂ) (p q : ℤ) : e θ p q ∈ invariantSubalgebra θ ↔ p = 0 ∧ q = 0 := by
  rw [mem_invariantSubalgebra, theta_e]
  constructor
  · intro h
    have h1 := e_injective θ (a₁ := (-p, -q)) (a₂ := (p, q)) h
    rw [Prod.mk.injEq] at h1
    exact ⟨by omega, by omega⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The invariant subalgebra is a proper subalgebra. -/
theorem invariantSubalgebra_ne_top' (θ : ℂ) : invariantSubalgebra θ ≠ ⊤ :=
  invariantSubalgebra_ne_top θ

/-- The invariant subalgebra is the linear span of the noncommutative cosines. -/
theorem invariantSubalgebra_eq_span_cosine (θ : ℂ) :
    Subalgebra.toSubmodule (invariantSubalgebra θ) =
      Submodule.span ℂ (Set.range fun a : ℤ × ℤ => cosine θ a.1 a.2) :=
  invariantSubalgebra_toSubmodule θ

/-- The product-to-sum formula of the noncommutative cosines. -/
theorem cosine_mul_cosine_eq (θ : ℂ) (p q r s : ℤ) :
    cosine θ p q * cosine θ r s =
      parameter θ ^ (p * s - q * r) • cosine θ (p + r) (q + s) +
        parameter θ ^ (-(p * s - q * r)) • cosine θ (p - r) (q - s) :=
  cosine_mul_cosine θ p q r s

/-- A value of the product-to-sum formula:
`(l + l⁻¹) * (m + m⁻¹) = t • cos (1, 1) + t⁻¹ • cos (1, -1)`. -/
theorem l_add_lInv_mul_m_add_mInv (θ : ℂ) :
    (l θ + lInv θ) * (m θ + mInv θ) =
      parameter θ • cosine θ 1 1 + (parameter θ)⁻¹ • cosine θ 1 (-1) := by
  have h := cosine_mul_cosine θ 1 0 0 1
  simpa [cosine] using h

/-- The Laurent algebra is the direct sum of its `Θ`-invariant part and its antisymmetric part:
every element is in exactly one way the sum of an invariant element and an element that `Θ`
sends to its negative. -/
theorem existsUnique_symmetric_add_antisymmetric (θ : ℂ) (x : LaurentAlgebra θ) :
    ∃! ab : LaurentAlgebra θ × LaurentAlgebra θ,
      ab.1 ∈ invariantSubalgebra θ ∧ theta θ ab.2 = -ab.2 ∧ x = ab.1 + ab.2 :=
  existsUnique_add_of_theta θ x

end LaurentAlgebraTest

end NoncommutativeTorus
