import Canon.RingTheory.FiniteDimensionalAlgebra
import Mathlib.Algebra.Quaternion
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests for `Algebra.IsFiniteDimensional`
-/

namespace Algebra.IsFiniteDimensional.Sanity

open Polynomial

variable (k : Type*) [Field k]

/-- The field is a finite-dimensional algebra over itself. -/
theorem field_self : Algebra.IsFiniteDimensional k k :=
  ⟨(algebraMap k k).injective, inferInstance⟩

/-- Square matrices of positive size over `k` form a finite-dimensional `k`-algebra. -/
theorem matrix (n : ℕ) [NeZero n] : Algebra.IsFiniteDimensional k (Matrix (Fin n) (Fin n) k) :=
  ⟨(algebraMap k (Matrix (Fin n) (Fin n) k)).injective, inferInstance⟩

/-- The algebra of `2 × 2` matrices is not commutative, so commutativity is not implied. -/
theorem matrix_two_not_commutative :
    Algebra.IsFiniteDimensional k (Matrix (Fin 2) (Fin 2) k) ∧
      ∃ a b : Matrix (Fin 2) (Fin 2) k, a * b ≠ b * a := by
  refine ⟨matrix k 2, !![0, 1; 0, 0], !![0, 0; 1, 0], fun h => ?_⟩
  have := congrFun (congrFun h 0) 0
  simp at this

/-- The `0 × 0` matrices are the zero ring, into which `k` does not embed. -/
theorem not_matrix_zero : ¬ Algebra.IsFiniteDimensional k (Matrix (Fin 0) (Fin 0) k) := fun h =>
  one_ne_zero (h.injective_algebraMap (Subsingleton.elim (algebraMap k _ 1) (algebraMap k _ 0)))

/-- The zero ring `PUnit` is not a finite-dimensional algebra, although it has finite dimension. -/
theorem not_punit : ¬ Algebra.IsFiniteDimensional k PUnit := fun h =>
  one_ne_zero (h.injective_algebraMap (Subsingleton.elim (algebraMap k PUnit 1) (algebraMap k PUnit 0)))

/-- The polynomial ring contains `k` in its centre but has infinite dimension. -/
theorem not_polynomial : ¬ Algebra.IsFiniteDimensional k k[X] := fun h => by
  have := h.finiteDimensional
  exact Polynomial.not_finite (R := k) this

variable {k} {A : Type*} [Ring A] [Algebra k A]

/-- The notion in Mathlib's terms: a nonzero ring of finite dimension over `k`. -/
theorem iff_nontrivial_and_finiteDimensional :
    Algebra.IsFiniteDimensional k A ↔ Nontrivial A ∧ FiniteDimensional k A :=
  ⟨fun h => ⟨h.injective_algebraMap.nontrivial, h.finiteDimensional⟩,
    fun h => haveI := h.1; ⟨(algebraMap k A).injective, h.2⟩⟩

/-- The dimension of a finite-dimensional algebra is a positive natural number. -/
theorem finrank_pos (h : Algebra.IsFiniteDimensional k A) : 0 < Module.finrank k A :=
  haveI := h.finiteDimensional
  haveI := h.injective_algebraMap.nontrivial
  Module.finrank_pos

/-- The image of `k` lies in the centre of `A`. -/
theorem algebraMap_mem_center (c : k) : algebraMap k A c ∈ Subring.center A :=
  Subring.mem_center_iff.2 fun a => (Algebra.commutes c a).symm

/-- The source's wording: a ring with an injective ring homomorphism from `k` whose image is
central and over which finitely many elements span gives a finite-dimensional algebra. -/
theorem of_ringHom {B : Type*} [Ring B] (ι : k →+* B) (hι : Function.Injective ι)
    (hc : ∀ c b, ι c * b = b * ι c) (s : Finset B)
    (hs : ∀ b, ∃ c : B → k, b = ∑ x ∈ s, ι (c x) * x) :
    @Algebra.IsFiniteDimensional k B _ _ (ι.toAlgebra' hc) := by
  let _ : Algebra k B := ι.toAlgebra' hc
  refine ⟨hι, Module.finite_def.2 ⟨s, ?_⟩⟩
  refine Submodule.eq_top_iff'.2 fun b => ?_
  obtain ⟨c, hb⟩ := hs b
  rw [hb]
  refine Submodule.sum_mem _ fun x hx => ?_
  have : ι (c x) * x = c x • x := (Algebra.smul_def (c x) x).symm
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hx)

/-- Conversely a finite-dimensional algebra is spanned over `k` by finitely many elements. -/
theorem exists_finset_span (h : Algebra.IsFiniteDimensional k A) :
    ∃ s : Finset A, ∀ a, ∃ c : A → k, a = ∑ x ∈ s, algebraMap k A (c x) * x := by
  obtain ⟨s, hs⟩ := Module.finite_def.1 h.finiteDimensional
  refine ⟨s, fun a => ?_⟩
  have ha : a ∈ Submodule.span k (s : Set A) := hs ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_finset (R := k)).1 ha
  exact ⟨c, by simp_rw [← Algebra.smul_def]; exact hc.2.symm⟩

/-- The opposite algebra of a finite-dimensional algebra is one. -/
theorem op (h : Algebra.IsFiniteDimensional k A) : Algebra.IsFiniteDimensional k Aᵐᵒᵖ :=
  haveI := h.finiteDimensional
  haveI := h.injective_algebraMap.nontrivial
  iff_nontrivial_and_finiteDimensional.2
    ⟨inferInstance, Module.Finite.equiv (MulOpposite.opLinearEquiv k : A ≃ₗ[k] Aᵐᵒᵖ)⟩

/-- A subalgebra of a finite-dimensional algebra is one. -/
theorem subalgebra (h : Algebra.IsFiniteDimensional k A) (S : Subalgebra k A) :
    Algebra.IsFiniteDimensional k S :=
  haveI := h.finiteDimensional
  haveI := h.injective_algebraMap.nontrivial
  iff_nontrivial_and_finiteDimensional.2
    ⟨inferInstance, FiniteDimensional.finiteDimensional_submodule (Subalgebra.toSubmodule S)⟩

/-- The product of two finite-dimensional algebras is one. -/
theorem prod {B : Type*} [Ring B] [Algebra k B] (hA : Algebra.IsFiniteDimensional k A)
    (hB : Algebra.IsFiniteDimensional k B) : Algebra.IsFiniteDimensional k (A × B) :=
  haveI := hA.finiteDimensional
  haveI := hB.finiteDimensional
  haveI := hA.injective_algebraMap.nontrivial
  iff_nontrivial_and_finiteDimensional.2 ⟨inferInstance, inferInstance⟩

/-- A finite-dimensional algebra of dimension one is `k` itself. -/
theorem bijective_algebraMap_of_finrank_eq_one (h : Algebra.IsFiniteDimensional k A)
    (h1 : Module.finrank k A = 1) : Function.Bijective (algebraMap k A) := by
  have := h.finiteDimensional
  refine ⟨h.injective_algebraMap, fun a => ?_⟩
  have hne : (1 : A) ≠ 0 := by
    have := h.injective_algebraMap.nontrivial
    exact one_ne_zero
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : A) hne).1 h1 a
  exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one, hc]⟩

/-- The complex numbers are a finite-dimensional algebra over the reals, of dimension two. -/
theorem complex : Algebra.IsFiniteDimensional ℝ ℂ ∧ Module.finrank ℝ ℂ = 2 :=
  ⟨⟨(algebraMap ℝ ℂ).injective, inferInstance⟩, Complex.finrank_real_complex⟩

/-- Hamilton's quaternions are a finite-dimensional algebra over the reals, of dimension four. -/
theorem quaternion : Algebra.IsFiniteDimensional ℝ (Quaternion ℝ) ∧
    Module.finrank ℝ (Quaternion ℝ) = 4 :=
  ⟨⟨(algebraMap ℝ (Quaternion ℝ)).injective, inferInstance⟩, Quaternion.finrank_eq_four⟩

end Algebra.IsFiniteDimensional.Sanity
