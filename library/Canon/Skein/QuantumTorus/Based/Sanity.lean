import Canon.Skein.QuantumTorus.Based
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for monomial maps between quantum tori

The value on monomials, the unit, functoriality in the additive map, the agreement with the algebra
map `QuantumTorus.map` when the forms are compatible, the exact condition for multiplicativity,
its matrix form `H * B * Hᵀ = r • A` away from roots of unity, and the doubling map on the
quantum plane, which is linear and not multiplicative.
-/

namespace LinearMap.BilinForm.QuantumTorus.monomialMap

section General

variable {R : Type*} [CommRing R] {E F G : Type*} [AddCommGroup E] [AddCommGroup F]
  [AddCommGroup G] {ω ω' ω'' : Rˣ} {B : LinearMap.BilinForm ℤ E} {B' : LinearMap.BilinForm ℤ F}
  {B'' : LinearMap.BilinForm ℤ G}

/-- The basis of a quantum torus consists of its monomials. -/
theorem basis_eq_monomial (a : E) : basis ω B a = monomial R ω B a := by
  simp only [basis, Module.Basis.mk_apply]

/-- The product rule `x^a * x^b = ω ^ (B a b) • x^(a + b)` of the monomials. -/
theorem monomial_mul_eq (a b : E) :
    monomial R ω B a * monomial R ω B b = (↑(ω ^ B a b) : R) • monomial R ω B (a + b) := by
  simp only [monomial, Algebra.smul_def]
  rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
  exact RingQuot.mkAlgHom_rel R (Or.inl ⟨a, b, rfl, rfl⟩)

/-- The monomial of exponent `0` is the unit. -/
theorem monomial_zero_eq : monomial R ω B 0 = 1 :=
  Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)

/-- The defining values: `ψ_f (x^a) = y^(f a)`. -/
theorem apply_monomial (f : E →+ F) (a : E) :
    monomialMap ω ω' B B' f (monomial R ω B a) = monomial R ω' B' (f a) := by
  rw [monomialMap, ← basis_eq_monomial, Module.Basis.constr_basis]

/-- A monomial map is determined by its values on monomials: any linear map with the values
`y^(f a)` is `ψ_f`. -/
theorem eq_of_apply_monomial (f : E →+ F) (φ : QuantumTorus R ω B →ₗ[R] QuantumTorus R ω' B')
    (h : ∀ a, φ (monomial R ω B a) = monomial R ω' B' (f a)) : φ = monomialMap ω ω' B B' f :=
  (basis ω B).ext fun a => by rw [basis_eq_monomial, h, apply_monomial]

/-- Every monomial map sends the unit to the unit. -/
theorem apply_one (f : E →+ F) : monomialMap ω ω' B B' f 1 = 1 := by
  rw [← monomial_zero_eq, apply_monomial, map_zero, monomial_zero_eq]

/-- The monomial map of the identity is the identity. -/
theorem id_eq : monomialMap ω ω B B (AddMonoidHom.id E) = LinearMap.id :=
  (eq_of_apply_monomial _ _ fun _ => rfl).symm

/-- Monomial maps compose as their additive maps do. -/
theorem comp_eq (g : F →+ G) (f : E →+ F) :
    monomialMap ω' ω'' B' B'' g ∘ₗ monomialMap ω ω' B B' f = monomialMap ω ω'' B B'' (g.comp f) :=
  eq_of_apply_monomial _ _ fun a => by
    rw [LinearMap.comp_apply, apply_monomial, apply_monomial, AddMonoidHom.comp_apply]

/-- When `f` carries the commutation exponents of the source to those of the target, the
monomial map is the underlying linear map of the algebra map `QuantumTorus.map f`. -/
theorem eq_map (f : E →+ F) (hf : ∀ a b, ω' ^ B' (f a) (f b) = ω ^ B a b) :
    monomialMap ω ω' B B' f = (map f hf).toLinearMap :=
  (eq_of_apply_monomial _ _ fun a => by
    rw [AlgHom.toLinearMap_apply, map, monomial, RingQuot.liftAlgHom_mkAlgHom_apply,
      FreeAlgebra.lift_ι_apply]).symm

/-- The products of two monomials before and after a monomial map. -/
theorem apply_monomial_mul (f : E →+ F) (a b : E) :
    monomialMap ω ω' B B' f (monomial R ω B a * monomial R ω B b) =
        (↑(ω ^ B a b) : R) • monomial R ω' B' (f (a + b)) ∧
      monomialMap ω ω' B B' f (monomial R ω B a) * monomialMap ω ω' B B' f (monomial R ω B b) =
        (↑(ω' ^ B' (f a) (f b)) : R) • monomial R ω' B' (f (a + b)) := by
  rw [monomial_mul_eq, map_smul, apply_monomial, apply_monomial, apply_monomial, monomial_mul_eq,
    map_add]
  exact ⟨rfl, rfl⟩

/-- A monomial map respects products exactly when `f` carries the commutation exponents of the
source to those of the target: `ω' ^ B' (f a) (f b) = ω ^ B a b` for all `a`, `b`. -/
theorem mul_iff [Nontrivial R] (f : E →+ F) :
    (∀ x y, monomialMap ω ω' B B' f (x * y) =
        monomialMap ω ω' B B' f x * monomialMap ω ω' B B' f y) ↔
      ∀ a b, ω' ^ B' (f a) (f b) = ω ^ B a b := by
  refine ⟨fun h a b => ?_, fun h x y => ?_⟩
  · have h1 := h (monomial R ω B a) (monomial R ω B b)
    rw [(apply_monomial_mul f a b).1, (apply_monomial_mul f a b).2, ← basis_eq_monomial] at h1
    have h2 := congrArg (fun v => (basis ω' B').repr v (f (a + b))) h1
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] at h2
    exact Units.ext h2.symm
  · rw [eq_map f h]
    exact map_mul (map f h) x y

end General

section Matrices

variable {R : Type*} [CommRing R] {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
  [DecidableEq J]

/-- In the source's form: for exponent vectors `k : I → ℤ` and an integer matrix `H`, the
monomial map of `k ↦ k ᵥ* H` sends `x^k` to `y^(k ᵥ* H)`. -/
theorem apply_monomial_vecMul (ω ω' : Rˣ) (A : Matrix I I ℤ) (C : Matrix J J ℤ) (H : Matrix I J ℤ)
    (k : I → ℤ) :
    monomialMap ω ω' (Matrix.toBilin' A) (Matrix.toBilin' C) (Matrix.vecMulLinear H).toAddMonoidHom
        (monomial R ω (Matrix.toBilin' A) k) =
      monomial R ω' (Matrix.toBilin' C) (Matrix.vecMul k H) :=
  apply_monomial _ _

/-- The source's criterion. Let `ω'` have infinite order, and let the source torus have parameter
`ω' ^ r` and exponent matrix `A`, the target torus parameter `ω'` and exponent matrix `C`. Then
the monomial map of `H` respects products exactly when `H * C * Hᵀ = r • A`. -/
theorem mul_iff_matrix [Nontrivial R] (ω' : Rˣ) (hω' : ∀ n : ℤ, ω' ^ n = 1 → n = 0) (r : ℤ)
    (A : Matrix I I ℤ) (C : Matrix J J ℤ) (H : Matrix I J ℤ) :
    (∀ x y, monomialMap (ω' ^ r) ω' (Matrix.toBilin' A) (Matrix.toBilin' C)
          (Matrix.vecMulLinear H).toAddMonoidHom (x * y) =
        monomialMap (ω' ^ r) ω' (Matrix.toBilin' A) (Matrix.toBilin' C)
            (Matrix.vecMulLinear H).toAddMonoidHom x *
          monomialMap (ω' ^ r) ω' (Matrix.toBilin' A) (Matrix.toBilin' C)
            (Matrix.vecMulLinear H).toAddMonoidHom y) ↔
      H * C * H.transpose = r • A := by
  have hinj : ∀ m n : ℤ, ω' ^ m = ω' ^ n ↔ m = n := fun m n =>
    ⟨fun h => sub_eq_zero.1 (hω' _ (by rw [zpow_sub, h, mul_inv_cancel])), fun h => h ▸ rfl⟩
  have key : ∀ k l : I → ℤ, Matrix.toBilin' C (Matrix.vecMul k H) (Matrix.vecMul l H) =
      Matrix.toBilin' (H * C * H.transpose) k l := fun k l => by
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec k H]
  rw [mul_iff]
  constructor
  · intro h
    apply Matrix.toBilin'.injective
    refine LinearMap.ext fun k => LinearMap.ext fun l => ?_
    have h1 := h k l
    rw [← zpow_mul, hinj] at h1
    have h2 := key k l
    simp only [LinearMap.toAddMonoidHom_coe, Matrix.vecMulLinear_apply] at h1
    rw [← h2, h1, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  · intro h a b
    simp only [LinearMap.toAddMonoidHom_coe, Matrix.vecMulLinear_apply]
    rw [key, h, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, zpow_mul]

end Matrices

section Plane

/-- The exponent matrix of the quantum plane: `x₀ x₁ = u x₁ x₀` with `u = ω ^ 2`. -/
def planeMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

/-- `2` has infinite order among the units of `ℚ`. -/
theorem two_zpow_eq_one (n : ℤ) (h : (Units.mk0 (2 : ℚ) two_ne_zero) ^ n = 1) : n = 0 := by
  have h' : (2 : ℚ) ^ n = 1 := by
    have := congrArg Units.val h
    simpa using this
  exact (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).1 h'

/-- On the rational quantum plane with `ω = 2`, the doubling of exponents `x^k ↦ x^(2k)` is a
linear map of the plane to itself that does not respect products: here `H * A * Hᵀ = 4 • A`,
not `A`. -/
theorem doubling_not_mul :
    ¬ ∀ x y, monomialMap (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (2 : ℚ) two_ne_zero)
          (Matrix.toBilin' planeMatrix) (Matrix.toBilin' planeMatrix)
          (Matrix.vecMulLinear ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ))).toAddMonoidHom (x * y) =
        monomialMap (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (2 : ℚ) two_ne_zero)
            (Matrix.toBilin' planeMatrix) (Matrix.toBilin' planeMatrix)
            (Matrix.vecMulLinear ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ))).toAddMonoidHom x *
          monomialMap (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (2 : ℚ) two_ne_zero)
            (Matrix.toBilin' planeMatrix) (Matrix.toBilin' planeMatrix)
            (Matrix.vecMulLinear ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ))).toAddMonoidHom y := by
  intro h
  have h1 := congrArg Units.val ((mul_iff _).1 h (Pi.single 0 1) (Pi.single 1 1))
  simp [planeMatrix, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h1
  norm_num at h1

/-- With the source parameter `ω' ^ 4` the doubling of exponents does respect products: the
Frobenius-type map of the quantum plane. -/
theorem doubling_mul {R : Type*} [CommRing R] [Nontrivial R] (ω' : Rˣ) :
    ∀ x y, monomialMap (ω' ^ (4 : ℤ)) ω' (Matrix.toBilin' planeMatrix) (Matrix.toBilin' planeMatrix)
          (Matrix.vecMulLinear ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ))).toAddMonoidHom (x * y) =
        monomialMap (ω' ^ (4 : ℤ)) ω' (Matrix.toBilin' planeMatrix) (Matrix.toBilin' planeMatrix)
            (Matrix.vecMulLinear ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ))).toAddMonoidHom x *
          monomialMap (ω' ^ (4 : ℤ)) ω' (Matrix.toBilin' planeMatrix) (Matrix.toBilin' planeMatrix)
            (Matrix.vecMulLinear ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ))).toAddMonoidHom y := by
  refine (mul_iff _).2 fun a b => ?_
  simp only [LinearMap.toAddMonoidHom_coe, Matrix.vecMulLinear_apply, Matrix.vecMul_smul,
    Matrix.vecMul_one, map_smul, LinearMap.smul_apply, smul_eq_mul, ← zpow_mul]
  congr 1
  ring

end Plane

end LinearMap.BilinForm.QuantumTorus.monomialMap
