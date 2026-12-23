/-
Tests of the quantum coordinate ring `O_q(SL(2))` at `q = A²`.
-/
import Canon.QuantumGroup.OqSL2OfSqrt
import Canon.QuantumGroup.OqSL2.Sanity
import Canon.RingTheory.HopfAlgebra.QuantumSLTwo

/-!
# Tests of `QuantumGroup.OqSL2OfSqrt`

* The seven relations of the source, with the scalars `A ^ 2` and `A⁻¹ ^ 2`, and the universal
  property that they give.
* The generators `a` and `b` commute exactly when `A ^ 2 = 1`; over the rationals with `A = 2`
  they do not.  For `A = -1`, as for `A = 1`, the algebra is commutative and its characters are
  the matrices of determinant one.
* If `A ^ 4 ≠ 1` in a field, every character vanishes on `b` and `c`.
* The Hopf algebra structure of Costantino and Lê on the generators, with the antipode
  `S b = -A² b`, `S c = -A⁻² c`.
* The algebra is the algebra `QuantumSLTwo R (A ^ 2)`, generator by generator.
-/

namespace QuantumGroup

namespace OqSL2OfSqrtSanity

open OqSL2OfSqrt

variable {R : Type*} [CommRing R] (A : Rˣ)

/-! ### The algebra `QuantumGroup.OqSL2` at the parameter `A ^ 2` -/

/-- The algebra is `QuantumGroup.OqSL2 R (A ^ 2)`: an isomorphism of algebras matches the four
generators. -/
theorem exists_algEquiv_oqSL2 :
    ∃ e : OqSL2OfSqrt R A ≃ₐ[R] OqSL2 R (A ^ 2),
      e a = OqSL2.a ∧ e b = OqSL2.b ∧ e c = OqSL2.c ∧ e d = OqSL2.d :=
  ⟨AlgEquiv.refl, rfl, rfl, rfl, rfl⟩

/-! ### The relations of the source -/

/-- `a b = q⁻¹ b a` with `q = A ^ 2`. -/
theorem a_mul_b_eq : (a * b : OqSL2OfSqrt R A) = ((A⁻¹ : Rˣ) : R) ^ 2 • (b * a) := by
  have key : (OqSL2.a * OqSL2.b : OqSL2 R (A ^ 2)) =
      ((A⁻¹ : Rˣ) : R) ^ 2 • (OqSL2.b * OqSL2.a) := by
    rw [OqSL2.b_mul_a, Units.smul_def, smul_smul, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      inv_pow, inv_mul_cancel, Units.val_one, one_smul]
  exact key

/-- `a c = q⁻¹ c a` with `q = A ^ 2`. -/
theorem a_mul_c_eq : (a * c : OqSL2OfSqrt R A) = ((A⁻¹ : Rˣ) : R) ^ 2 • (c * a) := by
  have key : (OqSL2.a * OqSL2.c : OqSL2 R (A ^ 2)) =
      ((A⁻¹ : Rˣ) : R) ^ 2 • (OqSL2.c * OqSL2.a) := by
    rw [OqSL2.a_mul_c, Units.smul_def, ← inv_pow, Units.val_pow_eq_pow_val]
  exact key

/-- `d b = q b d` with `q = A ^ 2`. -/
theorem d_mul_b_eq : (d * b : OqSL2OfSqrt R A) = (A : R) ^ 2 • (b * d) := by
  have key : (OqSL2.d * OqSL2.b : OqSL2 R (A ^ 2)) = (A : R) ^ 2 • (OqSL2.b * OqSL2.d) := by
    rw [OqSL2.d_mul_b, Units.smul_def, Units.val_pow_eq_pow_val]
  exact key

/-- `d c = q c d` with `q = A ^ 2`. -/
theorem d_mul_c_eq : (d * c : OqSL2OfSqrt R A) = (A : R) ^ 2 • (c * d) := by
  have key : (OqSL2.d * OqSL2.c : OqSL2 R (A ^ 2)) = (A : R) ^ 2 • (OqSL2.c * OqSL2.d) := by
    rw [OqSL2.d_mul_c, Units.smul_def, Units.val_pow_eq_pow_val]
  exact key

/-- `a d = 1 + q⁻¹ b c` with `q = A ^ 2`. -/
theorem a_mul_d_eq : (a * d : OqSL2OfSqrt R A) = 1 + ((A⁻¹ : Rˣ) : R) ^ 2 • (b * c) := by
  have key : (OqSL2.a * OqSL2.d : OqSL2 R (A ^ 2)) =
      1 + ((A⁻¹ : Rˣ) : R) ^ 2 • (OqSL2.b * OqSL2.c) := by
    rw [OqSL2.a_mul_d, OqSL2.b_mul_c, Units.smul_def, ← inv_pow, Units.val_pow_eq_pow_val]
  exact key

/-- `d a = 1 + q b c` with `q = A ^ 2`. -/
theorem d_mul_a_eq : (d * a : OqSL2OfSqrt R A) = 1 + (A : R) ^ 2 • (b * c) := by
  have key : (OqSL2.d * OqSL2.a : OqSL2 R (A ^ 2)) =
      1 + (A : R) ^ 2 • (OqSL2.b * OqSL2.c) := by
    rw [OqSL2.d_mul_a, OqSL2.b_mul_c, Units.smul_def, Units.val_pow_eq_pow_val]
  exact key

/-- `b c = c b`. -/
theorem b_mul_c_eq : (b * c : OqSL2OfSqrt R A) = c * b :=
  OqSL2.b_mul_c (q := A ^ 2)

/-! ### The universal property -/

/-- The universal property: four elements of an `R`-algebra that satisfy the seven relations of
the source are the images of the generators under exactly one algebra map. -/
theorem existsUnique_algHom_of_relations {B : Type*} [Ring B] [Algebra R B] (a' b' c' d' : B)
    (hab : a' * b' = ((A⁻¹ : Rˣ) : R) ^ 2 • (b' * a'))
    (hac : a' * c' = ((A⁻¹ : Rˣ) : R) ^ 2 • (c' * a')) (hdb : d' * b' = (A : R) ^ 2 • (b' * d'))
    (hdc : d' * c' = (A : R) ^ 2 • (c' * d'))
    (had : a' * d' = 1 + ((A⁻¹ : Rˣ) : R) ^ 2 • (b' * c'))
    (hda : d' * a' = 1 + (A : R) ^ 2 • (b' * c')) (hbc : b' * c' = c' * b') :
    ∃! f : OqSL2OfSqrt R A →ₐ[R] B, f a = a' ∧ f b = b' ∧ f c = c' ∧ f d = d' := by
  have hA : (A : R) ^ 2 * ((A⁻¹ : Rˣ) : R) ^ 2 = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  have hq : ((A ^ 2 : Rˣ) : R) = (A : R) ^ 2 := Units.val_pow_eq_pow_val A 2
  have hq' : (((A ^ 2)⁻¹ : Rˣ) : R) = ((A⁻¹ : Rˣ) : R) ^ 2 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  refine OqSL2Test.existsUnique_algHom (q := A ^ 2) a' b' c' d' ?_ ?_ ?_ ?_ hbc ?_ ?_
  · rw [Units.smul_def, hq, hac, smul_smul, hA, one_smul]
  · rw [Units.smul_def, hq, hdb]
  · rw [Units.smul_def, hq, hab, smul_smul, hA, one_smul]
  · rw [Units.smul_def, hq, hdc]
  · rw [Units.smul_def, hq', had, add_sub_cancel_right]
  · rw [Units.smul_def, hq, hda, hbc, add_sub_cancel_right]

/-! ### The parameter is the square of `A` -/

/-- The generators `a` and `b` commute exactly when `A ^ 2 = 1`. -/
theorem a_mul_b_eq_b_mul_a_iff : (a * b : OqSL2OfSqrt R A) = b * a ↔ A ^ 2 = 1 :=
  eq_comm.trans (OqSL2Test.b_mul_a_eq_a_mul_b_iff (q := A ^ 2))

/-- Over the rational numbers with `A = 2`, so that `q = 4`, the generators `a` and `b` do not
commute. -/
theorem a_mul_b_ne_b_mul_a_two :
    (a * b : OqSL2OfSqrt ℚ (Units.mk0 2 two_ne_zero)) ≠ b * a := by
  rw [Ne, a_mul_b_eq_b_mul_a_iff, Units.ext_iff]
  norm_num

/-- If `A ^ 2 = 1`, the algebra is commutative. -/
theorem mul_comm_of_sq_eq_one {A : Rˣ} (h : A ^ 2 = 1) (x y : OqSL2OfSqrt R A) :
    x * y = y * x := by
  have key : ∀ (q : Rˣ), q = 1 → ∀ u v : OqSL2 R q, u * v = v * u := by
    rintro q rfl
    exact OqSL2Test.mul_comm_of_one
  exact key (A ^ 2) h x y

/-- For `A = -1` the algebra is commutative: the parameter is `(-1) ^ 2 = 1`. -/
theorem mul_comm_neg_one (x y : OqSL2OfSqrt R (-1)) : x * y = y * x :=
  mul_comm_of_sq_eq_one (neg_one_sq) x y

/-- For `A = -1` the characters are the points of the group `SL(2)`: every matrix of determinant
one is the matrix of values of exactly one character. -/
theorem existsUnique_point_neg_one (M : Matrix.SpecialLinearGroup (Fin 2) R) :
    ∃! φ : OqSL2OfSqrt R (-1) →ₐ[R] R,
      φ a = M 0 0 ∧ φ b = M 0 1 ∧ φ c = M 1 0 ∧ φ d = M 1 1 := by
  have key : ∀ (q : Rˣ), q = 1 → ∃! φ : OqSL2 R q →ₐ[R] R,
      φ OqSL2.a = M 0 0 ∧ φ OqSL2.b = M 0 1 ∧ φ OqSL2.c = M 1 0 ∧ φ OqSL2.d = M 1 1 := by
    rintro q rfl
    exact OqSL2Test.existsUnique_point M
  exact key ((-1) ^ 2) neg_one_sq

/-! ### Characters -/

/-- Every unit `t` of the ground ring gives a character `a ↦ t`, `b, c ↦ 0`, `d ↦ t⁻¹`. -/
theorem exists_diagonal_character (t : Rˣ) :
    ∃ φ : OqSL2OfSqrt R A →ₐ[R] R, φ a = t ∧ φ b = 0 ∧ φ c = 0 ∧ φ d = (t⁻¹ : Rˣ) :=
  OqSL2Test.exists_diagonal_character (q := A ^ 2) t

/-- Over a field in which `A ^ 4 ≠ 1`, every character vanishes on `b` and on `c`, and its
values on `a` and `d` are inverse to each other. -/
theorem character_diagonal_of_pow_four_ne_one {K : Type*} [Field K] {A : Kˣ}
    (hA : (A : K) ^ 4 ≠ 1) (φ : OqSL2OfSqrt K A →ₐ[K] K) :
    φ b = 0 ∧ φ c = 0 ∧ φ a * φ d = 1 :=
  OqSL2Test.character_diagonal (q := A ^ 2)
    (by rwa [Units.val_pow_eq_pow_val, ← pow_mul]) φ

/-- Over a nontrivial ring the algebra is not zero. -/
theorem one_ne_zero_of_nontrivial [Nontrivial R] : (1 : OqSL2OfSqrt R A) ≠ 0 :=
  OqSL2Test.one_ne_zero_of_nontrivial (q := A ^ 2)

/-! ### The Hopf algebra structure -/

section Hopf

open scoped TensorProduct

/-- The comultiplication of the four generators: the matrix of generators goes to the product
of two copies of itself. -/
theorem comul_generators_eq :
    Coalgebra.comul (R := R) (a : OqSL2OfSqrt R A) = a ⊗ₜ a + b ⊗ₜ c ∧
      Coalgebra.comul (R := R) (b : OqSL2OfSqrt R A) = a ⊗ₜ b + b ⊗ₜ d ∧
      Coalgebra.comul (R := R) (c : OqSL2OfSqrt R A) = c ⊗ₜ a + d ⊗ₜ c ∧
      Coalgebra.comul (R := R) (d : OqSL2OfSqrt R A) = c ⊗ₜ b + d ⊗ₜ d :=
  OqSL2Test.comul_generators (q := A ^ 2)

/-- The counit of the four generators: the identity matrix. -/
theorem counit_generators_eq :
    Coalgebra.counit (R := R) (a : OqSL2OfSqrt R A) = 1 ∧
      Coalgebra.counit (R := R) (b : OqSL2OfSqrt R A) = 0 ∧
      Coalgebra.counit (R := R) (c : OqSL2OfSqrt R A) = 0 ∧
      Coalgebra.counit (R := R) (d : OqSL2OfSqrt R A) = 1 :=
  OqSL2Test.counit_generators (q := A ^ 2)

/-- The antipode of the four generators: `S a = d`, `S b = -A² b`, `S c = -A⁻² c`, `S d = a`. -/
theorem antipode_generators_eq :
    HopfAlgebra.antipode R (a : OqSL2OfSqrt R A) = d ∧
      HopfAlgebra.antipode R (b : OqSL2OfSqrt R A) = -((A : R) ^ 2 • b) ∧
      HopfAlgebra.antipode R (c : OqSL2OfSqrt R A) = -(((A⁻¹ : Rˣ) : R) ^ 2 • c) ∧
      HopfAlgebra.antipode R (d : OqSL2OfSqrt R A) = a :=
  ⟨(OqSL2Test.antipode_generators (q := A ^ 2)).1, (OqSL2Test.antipode_sq A).1,
    (OqSL2Test.antipode_sq A).2, (OqSL2Test.antipode_generators (q := A ^ 2)).2.2.2⟩

end Hopf

/-! ### The other presentation in the library -/

/-- The algebra is the algebra `QuantumSLTwo R (A ^ 2)`, which is presented by the same seven
relations on the free algebra: an isomorphism of algebras matches the generators. -/
theorem exists_algEquiv_quantumSLTwo :
    ∃ e : OqSL2OfSqrt R A ≃ₐ[R] QuantumSLTwo R (A ^ 2),
      e a = QuantumSLTwo.gen 0 0 ∧ e b = QuantumSLTwo.gen 0 1 ∧ e c = QuantumSLTwo.gen 1 0 ∧
        e d = QuantumSLTwo.gen 1 1 :=
  OqSL2Test.exists_algEquiv_quantumSLTwo

end OqSL2OfSqrtSanity

end QuantumGroup
