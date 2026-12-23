import Canon.AlgebraicGeometry.DModule.Twisted
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.RingTheory.Polynomial.Basic


noncomputable section

open Polynomial

namespace RT.Witnesses.AlgebraicGeometry.DModule.Twisted

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

def higgsFiltration (n : ℕ) : AddSubgroup A[X] :=
  (degreeLE A n).toAddSubgroup

variable {R A} in
theorem mem_higgsFiltration {n : ℕ} {p : A[X]} : p ∈ higgsFiltration A n ↔ p.natDegree ≤ n := by
  rw [higgsFiltration, Submodule.mem_toAddSubgroup, mem_degreeLE, natDegree_le_iff_degree_le]

def higgsSymbol (n : ℕ) : higgsFiltration A n →+ SymmetricAlgebra A A :=
  AddMonoidHom.mk' (fun p => algebraMap A _ ((p : A[X]).coeff n) * SymmetricAlgebra.ι A A 1 ^ n)
    fun p q => by simp [add_mul]

def higgsEval : SymmetricAlgebra A A →ₐ[A] A[X] :=
  SymmetricAlgebra.lift (LinearMap.toSpanSingleton A A[X] X)

variable {A} in
theorem higgsEval_symbol (n : ℕ) (c : A) :
    higgsEval A (algebraMap A _ c * SymmetricAlgebra.ι A A 1 ^ n) = C c * X ^ n := by
  simp [higgsEval, SymmetricAlgebra.lift_ι_apply, Polynomial.algebraMap_eq]

variable {A} in
theorem symbol_eq_zero_iff_coeff (n : ℕ) (c : A) :
    algebraMap A (SymmetricAlgebra A A) c * SymmetricAlgebra.ι A A 1 ^ n = 0 ↔ c = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have := congrArg (fun s => (higgsEval A s).coeff n) h
  simpa [higgsEval_symbol] using this

variable {A} in
theorem range_ι_pow (n : ℕ) :
    LinearMap.range (SymmetricAlgebra.ι A A) ^ n =
      Submodule.span A {SymmetricAlgebra.ι A A 1 ^ n} := by
  have : LinearMap.range (SymmetricAlgebra.ι A A) =
      Submodule.span A {SymmetricAlgebra.ι A A 1} := by
    rw [LinearMap.span_singleton_eq_range]
    congr 1
    exact LinearMap.ext_ring (by simp)
  rw [this, Submodule.span_pow, Set.singleton_pow]

def higgsSplitAlmostPolynomial : Algebra.SplitAlmostPolynomial R A A[X] A where
  ι := (Algebra.ofId A A[X]).restrictScalars R
  F := higgsFiltration A
  mono i j hij p hp := mem_higgsFiltration.2 ((mem_higgsFiltration.1 hp).trans hij)
  mul_mem hx hy :=
    mem_higgsFiltration.2 (natDegree_mul_le_of_le (mem_higgsFiltration.1 hx)
      (mem_higgsFiltration.1 hy))
  exhaustive x := ⟨x.natDegree, mem_higgsFiltration.2 le_rfl⟩
  mem_zero_iff x := by
    rw [mem_higgsFiltration, Nat.le_zero, natDegree_eq_zero]
    simp [Polynomial.algebraMap_eq, eq_comm]
  symbol := higgsSymbol A
  symbol_ι a := by simp [higgsSymbol, Polynomial.algebraMap_eq]
  symbol_mul x y := by
    simp only [higgsSymbol, AddMonoidHom.mk'_apply,
      coeff_mul_add_eq_of_natDegree_le (mem_higgsFiltration.1 x.2) (mem_higgsFiltration.1 y.2),
      map_mul, pow_add]
    ring
  symbol_eq_zero_iff n x := by
    simp only [higgsSymbol, AddMonoidHom.mk'_apply, symbol_eq_zero_iff_coeff]
    obtain ⟨x, hx⟩ := x
    have hx' := mem_higgsFiltration.1 hx
    simp only [mem_higgsFiltration]
    constructor
    · intro h
      rcases n with _ | n
      · left
        rw [eq_C_of_natDegree_le_zero hx', h, C_0]
      · exact Or.inr ⟨n, n.lt_succ_self, natDegree_le_pred hx' h⟩
    · rintro (rfl | ⟨m, hm, hxm⟩)
      · exact coeff_zero n
      · exact coeff_eq_zero_of_natDegree_lt (hxm.trans_lt hm)
  mem_pow_iff n s := by
    rw [range_ι_pow, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨⟨C c * X ^ n, mem_higgsFiltration.2 ?_⟩, ?_⟩
      · exact (natDegree_C_mul_X_pow_le c n)
      · simp [higgsSymbol, Algebra.smul_def]
    · rintro ⟨x, rfl⟩
      exact ⟨(x : A[X]).coeff n, by simp [higgsSymbol, Algebra.smul_def]⟩
  ψ := (LinearMap.toSpanSingleton A A[X] X).toAddMonoidHom
  ψ_mem m := mem_higgsFiltration.2 <|
    (natDegree_smul_le m (X : A[X])).trans natDegree_X_le
  ψ_smul a m := by simp [Polynomial.algebraMap_eq, mul_smul, smul_eq_C_mul]
  symbol_ψ m := by
    simp only [higgsSymbol, AddMonoidHom.mk'_apply, LinearMap.toAddMonoidHom_coe,
      LinearMap.toSpanSingleton_apply, smul_eq_C_mul, coeff_C_mul_X, pow_one]
    rw [← Algebra.smul_def, ← map_smul, smul_eq_mul, mul_one, if_true]

def affineLineHiggs : Algebra.SplitAlmostPolynomial ℚ ℚ[X] (ℚ[X])[X] ℚ[X] :=
  higgsSplitAlmostPolynomial ℚ ℚ[X]

def affineLineHiggsAlmostPolynomial : Algebra.AlmostPolynomial ℚ ℚ[X] (ℚ[X])[X] ℚ[X] :=
  affineLineHiggs.toAlmostPolynomial

end RT.Witnesses.AlgebraicGeometry.DModule.Twisted
