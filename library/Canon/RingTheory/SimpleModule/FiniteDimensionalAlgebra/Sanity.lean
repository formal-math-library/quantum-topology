import Canon.RingTheory.SimpleModule.FiniteDimensionalAlgebra
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Quaternion
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.SimpleModule.Rank
import Canon.Aliases.RingA

universe u v w

namespace FiniteDimensionalAlgebraSanity

/-- `M_n(k)` is a finite-dimensional `k`-algebra of dimension `n²`, not commutative for
`n > 1` (`E_{01} E_{10} = E_{00} ≠ E_{11} = E_{10} E_{01}`), and the finite field extension `ℂ/ℝ`
is a finite-dimensional `ℝ`-algebra.
Catalogue: nt-def-finite-dimensional-algebra-over-a-field. -/
theorem matrix_finiteDimensional_finrank_noncomm (k : Type u) [Field k] (n : ℕ) :
    FiniteDimensional k (Matrix (Fin n) (Fin n) k) ∧
      Module.finrank k (Matrix (Fin n) (Fin n) k) = n ^ 2 ∧
      (1 < n → ∃ a b : Matrix (Fin n) (Fin n) k, a * b ≠ b * a) ∧
      FiniteDimensional ℝ ℂ ∧ Module.finrank ℝ ℂ = 2 := by
  refine ⟨inferInstance, by simp [Module.finrank_matrix, sq], fun hn => ?_,
    inferInstance, Complex.finrank_real_complex⟩
  refine ⟨Matrix.single ⟨0, by omega⟩ ⟨1, hn⟩ 1, Matrix.single ⟨1, hn⟩ ⟨0, by omega⟩ 1, ?_⟩
  intro h
  have := congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
  simp only [Matrix.single_mul_single_same, mul_one, Matrix.single_apply, Fin.ext_iff] at this
  simp at this

/-- Degenerate: the zero ring is a finite-dimensional `k`-algebra, of dimension `0` (Mathlib's
convention, recorded in the module's Decisions).
Catalogue: nt-def-finite-dimensional-algebra-over-a-field. -/
theorem finiteDimensional_punit_finrank_eq_zero (k : Type u) [Field k] :
    FiniteDimensional k PUnit.{v + 1} ∧ Module.finrank k PUnit.{v + 1} = 0 :=
  ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩

/-- Non-instance: the polynomial ring `k[X]` is a `k`-algebra but not a finite-dimensional one.
Catalogue: nt-def-finite-dimensional-algebra-over-a-field. -/
theorem not_finiteDimensional_polynomial (k : Type u) [Field k] :
    ¬ FiniteDimensional k (Polynomial k) :=
  Polynomial.not_finite

/-- `(A^opp)^opp = A`, as `k`-algebras.
Catalogue: nt-def-opposite-algebra. -/
theorem nonempty_algEquiv_opOp (k : Type u) (A : Type v) [CommSemiring k] [Semiring A]
    [Algebra k A] : Nonempty (A ≃ₐ[k] Aᵐᵒᵖᵐᵒᵖ) :=
  ⟨AlgEquiv.opOp k A⟩

/-- Characterisation: the multiplication of `Aᵐᵒᵖ` is that of `A` reversed,
`op a * op b = op (b * a)`, and for `A = M_2(k)` it differs from that of `A`: some
`op a * op b ≠ op (a * b)`.
Catalogue: nt-def-opposite-algebra. -/
theorem op_mul_op_matrix_fin_two (k : Type u) [Field k] :
    (∀ a b : Matrix (Fin 2) (Fin 2) k,
      MulOpposite.op a * MulOpposite.op b = MulOpposite.op (b * a)) ∧
      ∃ a b : Matrix (Fin 2) (Fin 2) k,
        MulOpposite.op a * MulOpposite.op b ≠ MulOpposite.op (a * b) := by
  refine ⟨fun a b => (MulOpposite.op_mul b a).symm, !![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  rw [← MulOpposite.op_mul, Ne, MulOpposite.op_inj]
  intro h
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two] at h
  have := congrFun (congrFun h 0) 0
  simp at this

section ModuleOverAlgebra

variable (k : Type u) (A : Type v) (V : Type w) [Field k] [Ring A] [Algebra k A]
  [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V]

/-- Characterisation: a finitely generated module over a finite-dimensional `k`-algebra is
finite-dimensional over `k`.
Catalogue: nt-def-module-over-an-algebra. -/
theorem finiteDimensional_of_finite_algebra [FiniteDimensional k A] [Module.Finite A V] :
    FiniteDimensional k V :=
  Module.Finite.trans A V

/-- Characterisation: the representation `A → End_k(V)` of an `A`-module is `Algebra.lsmul`, and
it is the only `k`-algebra map `A →ₐ[k] End_k(V)` whose action is the module's: `ρ a v = a • v`
for all `a`, `v` exactly when `ρ = Algebra.lsmul k k V`.
Catalogue: nt-def-module-over-an-algebra. -/
theorem forall_apply_eq_smul_iff_eq_lsmul (ρ : A →ₐ[k] Module.End k V) :
    (∀ a v, ρ a v = a • v) ↔ ρ = Algebra.lsmul k k V :=
  ⟨fun h => AlgHom.ext fun a => LinearMap.ext fun v => h a v,
    fun h a v => by rw [h, Algebra.lsmul_coe]⟩

/-- Degenerate: the zero module is a finitely generated `A`-module.
Catalogue: nt-def-module-over-an-algebra. -/
theorem finite_punit : Module.Finite A PUnit.{w + 1} :=
  inferInstance

end ModuleOverAlgebra

/-- Agreement: `V` is a faithful `A`-module (Mathlib's `FaithfulSMul`) exactly when the
representation `A →ₐ[k] End_k(V)` is injective, the source's definition.
Catalogue: nt-def-faithful-module. -/
theorem faithfulSMul_iff_injective_lsmul (k : Type u) (A : Type v) (V : Type w) [Field k]
    [Ring A] [Algebra k A] [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V] :
    FaithfulSMul A V ↔ Function.Injective (Algebra.lsmul k k V : A →ₐ[k] Module.End k V) :=
  ⟨fun h _ _ hab => h.eq_of_smul_eq_smul fun v => LinearMap.congr_fun hab v,
    fun h => ⟨fun hab => h (LinearMap.ext hab)⟩⟩

/-- Non-instance: the zero module over a nonzero ring `A` is not faithful (`0` and `1` act alike).
Catalogue: nt-def-faithful-module. -/
theorem not_faithfulSMul_punit (A : Type v) [Ring A] [Nontrivial A] :
    ¬ FaithfulSMul A PUnit.{w + 1} :=
  fun h => zero_ne_one (h.eq_of_smul_eq_smul fun _ => Subsingleton.elim _ _)

section StructureConstants

variable {k : Type u} {A : Type v} {ι : Type w} [CommSemiring k] [Semiring A] [Algebra k A]

/-- Characterisation: `e_i e_j = ∑_l a_{ij}^l e_l`.
Catalogue: nt-def-structure-constants. -/
theorem mul_eq_sum_structureConstants [Fintype ι] (b : Module.Basis ι k A) (i j : ι) :
    b i * b j = ∑ l, b.structureConstants i j l • b l :=
  (b.sum_repr (b i * b j)).symm

/-- Characterisation: the structure constants determine the multiplication, the `l`-th coordinate
of `x y` being `∑_{i,j} x_i y_j a_{ij}^l`.
Catalogue: nt-def-structure-constants. -/
theorem repr_mul [Fintype ι] (b : Module.Basis ι k A) (x y : A) (l : ι) :
    b.repr (x * y) l = ∑ i, ∑ j, b.repr x i * b.repr y j * b.structureConstants i j l := by
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
    Module.Basis.structureConstants]
  exact Finset.sum_comm

/-- Computation: for the Hamilton quaternions over `ℚ` with basis `1, i, j, k`, the
`k`-coordinate of `i j` is `1` and that of `j i` is `-1`.
Catalogue: nt-def-structure-constants. -/
theorem structureConstants_quaternion :
    (QuaternionAlgebra.basisOneIJK (-1 : ℚ) 0 (-1)).structureConstants 1 2 3 = 1 ∧
      (QuaternionAlgebra.basisOneIJK (-1 : ℚ) 0 (-1)).structureConstants 2 1 3 = -1 := by
  classical
  simp [Module.Basis.structureConstants, QuaternionAlgebra.basisOneIJK,
    Module.Basis.coe_ofEquivFun]

/-- Agreement with Mathlib: for a finite basis, `a_{ij}^l` is the `(l, j)` entry of
`Algebra.leftMulMatrix b (e_i)`, the matrix of left multiplication by `e_i`.
Catalogue: nt-def-structure-constants. -/
theorem structureConstants_eq_leftMulMatrix [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k A)
    (i j l : ι) : b.structureConstants i j l = Algebra.leftMulMatrix b (b i) l j :=
  (Algebra.leftMulMatrix_eq_repr_mul b (b i) l j).symm

end StructureConstants

section Isotypic

/-- Agreement: for a semisimple module `M` and a simple module `S`, being a direct sum of copies
of `S` is Mathlib's `IsIsotypicOfType` (every simple submodule is isomorphic to `S`).
Catalogue: nt-def-isotypic-component-2. -/
theorem isIsotypicOfSimpleType_iff_isIsotypicOfType {R : Type u} {M : Type v} {S : Type w}
    [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup S] [Module R S] [IsSimpleModule R S]
    [IsSemisimpleModule R M] : IsIsotypicOfSimpleType R M S ↔ IsIsotypicOfType R M S := by
  constructor
  · rintro ⟨-, ι, ⟨e⟩⟩
    refine e.isIsotypicOfType_iff.2 (IsIsotypicOfType.of_isotypicComponent_eq_top ?_)
    refine eq_top_iff.2 (Finsupp.iSup_lsingle_range.symm.le.trans
      (iSup_le fun i => le_sSup ⟨?_⟩))
    exact (LinearEquiv.ofInjective (Finsupp.lsingle i) (Finsupp.single_injective i)).symm
  · exact fun h => ⟨inferInstance, h.linearEquiv_finsupp⟩

/-- Degenerate: the zero module (the empty sum) and the simple module `S` itself are isotypic of
type `S`.
Catalogue: nt-def-isotypic-component-2. -/
theorem isIsotypicOfSimpleType_punit_and_self {R : Type u} {S : Type w} [Ring R]
    [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    IsIsotypicOfSimpleType R PUnit.{v + 1} S ∧ IsIsotypicOfSimpleType R S S :=
  ⟨⟨inferInstance, PEmpty, ⟨LinearEquiv.ofSubsingleton _ _⟩⟩,
    ⟨inferInstance, PUnit, ⟨(Finsupp.uniqueLinearEquiv R S PUnit.unit).symm⟩⟩⟩

/-- Non-instance: `ℤ/4` is not isotypic of type `ℤ/2` over `ℤ` (it is not a sum of copies of
`ℤ/2`: `2 · 1 ≠ 0`), although its only simple submodule `2ℤ/4` is isomorphic to `ℤ/2`.
Catalogue: nt-def-isotypic-component-2. -/
theorem not_isIsotypicOfSimpleType_zmod_four : ¬ IsIsotypicOfSimpleType ℤ (ZMod 4) (ZMod 2) := by
  rintro ⟨-, ι, ⟨e⟩⟩
  have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
  have h4 : ((2 : ℤ) : ZMod 4) ≠ 0 := by decide
  have : e ((2 : ℤ) • (1 : ZMod 4)) = e 0 := by
    rw [map_smul, map_zero]
    ext i
    rw [Finsupp.smul_apply, zsmul_eq_mul, h2, zero_mul, Finsupp.coe_zero, Pi.zero_apply]
  have := e.injective this
  rw [zsmul_eq_mul, mul_one] at this
  exact h4 this

/-- Non-instance: over a field `K`, `K²` is not isotypic of type `K²` (it is `K²` once, but `K²`
is not simple).
Catalogue: nt-def-isotypic-component-2. -/
theorem not_isIsotypicOfSimpleType_prod_self (K : Type u) [Field K] :
    ¬ IsIsotypicOfSimpleType K (K × K) (K × K) := by
  rintro ⟨h, -⟩
  have := isSimpleModule_iff_finrank_eq_one.1 h
  simp [Module.finrank_prod] at this

end Isotypic

end FiniteDimensionalAlgebraSanity

namespace AliasAgreement.RingA
open TensorProduct

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: nt-def-finite-dimensional-algebra-over-a-field. -/
theorem finiteDimensional_algebra_agreement (k A : Type*) [Field k] [Ring A] [Nontrivial A]
    [Algebra k A] :
    Function.Injective (algebraMap k A) ∧ Set.range (algebraMap k A) ⊆ Subring.center A ∧
      (FiniteDimensional k A ↔ ∃ s : Finset A, Submodule.span k (s : Set A) = ⊤) := by
  first
  | exact Aliases.RingA.finiteDimensional_algebra_agreement
      (k := k)
      (A := A)
  | exact Aliases.RingA.finiteDimensional_algebra_agreement
      (k := k)
      (A := A) ..
  | (apply Aliases.RingA.finiteDimensional_algebra_agreement <;> assumption)

end AliasAgreement.RingA
