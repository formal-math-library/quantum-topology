import Canon.RepresentationTheory.FiniteGroup.Linear
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Representation.LinearSanity

open Representation

/-- The unit `2 ∈ ℚˣ`. -/
noncomputable abbrev two : ℚˣ := Units.mk0 2 two_ne_zero

/-- `ℚˣ` acting on `ℚ` by multiplication. -/
abbrev scalar : Representation ℚ ℚˣ ℚ := ofDistribMulAction ℚ ℚˣ ℚ

/-- `ℚˣ` acting on `ℚ²` by scalar multiplication. -/
abbrev scalar2 : Representation ℚ ℚˣ (Fin 2 → ℚ) := ofDistribMulAction ℚ ℚˣ (Fin 2 → ℚ)

/-- For `V = Rⁿ`, `GL(V)` is isomorphic to the group `GL(n, R)` of invertible matrices. -/
theorem generalLinearGroup_fin_mulEquiv (R : Type*) [CommRing R] (n : ℕ) :
    Nonempty (Matrix.GeneralLinearGroup (Fin n) R ≃* LinearMap.GeneralLinearGroup R (Fin n → R)) :=
  ⟨Matrix.GeneralLinearGroup.toLin⟩

/-- The trivial representation on `V = R` is the homomorphism `G → GL(R)`, `g ↦ 1`. -/
theorem trivial_asGroupHom (R G : Type*) [CommRing R] [Group G] :
    (trivial R G R).asGroupHom = 1 := by
  ext g : 1
  apply Units.ext
  rw [asGroupHom_apply]
  rfl

/-- The `(i, j)` entry of the matrix of `g` is the `i`-th coordinate of `ρ g (b j)`. -/
theorem matrixRep_apply_entry {R G V ι : Type*} [CommRing R] [Group G] [AddCommGroup V]
    [Module R V] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R V)
    (ρ : Representation R G V) (g : G) (i j : ι) :
    (ρ.matrixRep b g : Matrix ι ι R) i j = b.repr (ρ g (b j)) i := by
  simp [matrixRep, asGroupHom_apply, LinearMap.toMatrixAlgEquiv_apply]

/-- The scalar action of `2 ∈ ℚˣ` on `ℚ` has `1 × 1` matrix `(2)`. -/
theorem matrixRep_scalar_two :
    (scalar.matrixRep (Module.Basis.singleton (Fin 1) ℚ) two : Matrix (Fin 1) (Fin 1) ℚ) = !![2] := by
  ext i j
  fin_cases i
  fin_cases j
  simp [matrixRep, asGroupHom_apply, LinearMap.toMatrixAlgEquiv_apply, Units.smul_def]

/-- The trivial representation has the identity matrix at every group element. -/
theorem matrixRep_trivial {R G V ι : Type*} [CommRing R] [Group G] [AddCommGroup V]
    [Module R V] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R V) :
    (trivial R G V).matrixRep b = 1 := by
  ext g i j
  simp [matrixRep, asGroupHom_apply, LinearMap.toMatrixAlgEquiv_apply, Matrix.one_apply,
    Finsupp.single_apply, eq_comm]

/-- On a quadratic monomial, `g` substitutes `g v` for each factor `v` in `S(V)`. -/
theorem substSymmetric_monomial {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V]
    [Module R V] (ρ : Representation R G V) (g : G) (v w : V) :
    ρ.substSymmetric g (SymmetricAlgebra.ι R V v * SymmetricAlgebra.ι R V w) =
      SymmetricAlgebra.ι R V (ρ g v) * SymmetricAlgebra.ι R V (ρ g w) := by
  simp [substSymmetric]

/-- The scalar `2` acts on quadratic monomials of `S(ℚ)` by `2² = 4`. -/
theorem substSymmetric_scalar_two (v w : ℚ) :
    scalar.substSymmetric two (SymmetricAlgebra.ι ℚ ℚ v * SymmetricAlgebra.ι ℚ ℚ w) =
      (4 : ℚ) • (SymmetricAlgebra.ι ℚ ℚ v * SymmetricAlgebra.ι ℚ ℚ w) := by
  rw [substSymmetric_monomial]
  simp only [ofDistribMulAction_apply_apply, Units.smul_def, Units.val_mk0]
  rw [map_smul, map_smul, smul_mul_smul_comm]
  norm_num

/-- The trivial representation acts trivially on `S(V)`. -/
theorem substSymmetric_trivial {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V]
    [Module R V] (g : G) : (trivial R G V).substSymmetric g = LinearMap.id := by
  show (SymmetricAlgebra.lift (SymmetricAlgebra.ι R V ∘ₗ LinearMap.id)).toLinearMap = _
  rw [LinearMap.comp_id, SymmetricAlgebra.lift_ι]
  rfl

/-- On a wedge monomial, `g` substitutes `g v` for each factor `v` in `Λ(V)`. -/
theorem substExterior_monomial {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V]
    [Module R V] (ρ : Representation R G V) (g : G) (v w : V) :
    ρ.substExterior g (ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R w) =
      ExteriorAlgebra.ι R (ρ g v) * ExteriorAlgebra.ι R (ρ g w) := by
  simp [substExterior]

/-- The scalar `2` acts on wedge monomials `v ∧ w` of `Λ(ℚ²)` by `2² = 4`. -/
theorem substExterior_scalar_two (v w : Fin 2 → ℚ) :
    scalar2.substExterior two (ExteriorAlgebra.ι ℚ v * ExteriorAlgebra.ι ℚ w) =
      (4 : ℚ) • (ExteriorAlgebra.ι ℚ v * ExteriorAlgebra.ι ℚ w) := by
  rw [substExterior_monomial]
  simp only [ofDistribMulAction_apply_apply, Units.smul_def, Units.val_mk0]
  rw [map_smul, map_smul, smul_mul_smul_comm]
  norm_num

/-- Degenerate case: the trivial representation acts trivially on `Λ(V)`. -/
theorem substExterior_trivial {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V]
    [Module R V] (g : G) : (trivial R G V).substExterior g = LinearMap.id := by
  simp [substExterior, ExteriorAlgebra.map_id]

/-- Equivalence is symmetric. -/
theorem Equivalent.symm' {R G V W : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {ρ : Representation R G V} {σ : Representation R G W}
    (h : ρ.Equivalent σ) : σ.Equivalent ρ :=
  let ⟨e⟩ := h
  ⟨e.symm⟩

/-- The trivial representations of `ℚˣ` on `ℚ` and on `ℚ¹ = Fin 1 → ℚ` are equivalent. -/
theorem trivial_equivalent_fin_one :
    (trivial ℚ ℚˣ ℚ).Equivalent (trivial ℚ ℚˣ (Fin 1 → ℚ)) :=
  ⟨Equiv.mk (LinearEquiv.funUnique (Fin 1) ℚ ℚ).symm fun _ => LinearMap.ext fun _ => rfl⟩

/-- Non-instance: the trivial and the scalar representations of `ℚˣ` on `ℚ` are isomorphic as
vector spaces but not as representations. -/
theorem not_trivial_equivalent_scalar : ¬ (trivial ℚ ℚˣ ℚ).Equivalent scalar := by
  rintro ⟨e⟩
  have h := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' two) 1
  simp only [LinearMap.comp_apply, trivial_apply, ofDistribMulAction_apply_apply, Units.smul_def,
    Units.val_mk0, smul_eq_mul] at h
  have h0 : e.toIntertwiningMap.toLinearMap 1 = 0 := by linarith
  have h1 : e.toLinearEquiv 1 = e.toLinearEquiv 0 := by
    rw [map_zero]
    exact h0
  exact one_ne_zero (e.toLinearEquiv.injective h1)

/-- The trivial representation on `ℚ` has degree `1`. -/
theorem degree_trivial_self (G : Type*) [Group G] : (trivial ℚ G ℚ).degree = 1 := by
  simp [degree]

/-- Degenerate case: a representation on the zero module has degree `0`. -/
theorem degree_punit (G : Type) [Group G] : (trivial ℚ G PUnit).degree = 0 := by
  simp [degree]

/-- A representation on `ℚⁿ` has degree `n`. -/
theorem degree_fin_fun (G : Type*) [Group G] (n : ℕ) : (trivial ℚ G (Fin n → ℚ)).degree = n := by
  simp [degree]

/-- Degree is not truncated to finite rank: a representation on `ℚ^(ℕ)` has degree `ℵ₀`. -/
theorem degree_finsupp_nat (G : Type*) [Group G] :
    (trivial ℚ G (ℕ →₀ ℚ)).degree = Cardinal.aleph0 := by
  simp [degree]

end Representation.LinearSanity
