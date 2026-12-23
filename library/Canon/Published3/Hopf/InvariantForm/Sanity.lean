import Canon.Published.Hopf.Comatrix.Sanity
import Canon.Published3.Comodule.Hom
import Canon.Published3.Hopf.InvariantForm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.Tactic.LinearCombination

/-!
# Tests for invariant forms

The invariant forms of degree one are the maps from the comodule to the trivial one; the matrix
fixes them as row vectors.  A form of degree two with the matrix `E` is invariant exactly if
`vᵀ * E * v = E`, with the factors in this order; for the alternating form and a commutative
bialgebra this says that the determinant is one.  Under a diagonal matrix of group-like elements a
form is invariant exactly if along each of its words the elements multiply to one.  Every form is
invariant under the trivial corepresentation, and products of invariant forms are invariant.
-/

namespace Published3.InvariantFormSanity

open Matrix Published.Hopf TensorProduct

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k A : Type*} [CommSemiring k] [Semiring A]
  [Bialgebra k A] {v : Matrix ι ι A}

/-- Value. A form of degree one is invariant if the matrix fixes it as a row vector. -/
theorem isInvariantForm_one_iff (hv : IsComatrix k v) (g : ι → k) :
    IsInvariantForm v (fun J : Fin 1 → ι => g (J 0)) ↔
      (fun i => algebraMap k A (g i)) ᵥ* v = fun j => algebraMap k A (g j) := by
  rw [IsInvariantForm, and_iff_right hv, funext_iff, (Equiv.funUnique (Fin 1) ι).forall_congr_left]
  refine forall_congr' fun j => ?_
  rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
  simp [Matrix.vecMul, dotProduct, Algebra.smul_def]

/-- The trivial comodule. -/
noncomputable def trivialComodule (k A : Type*) [CommSemiring k] [Semiring A] [Bialgebra k A] :
    RightComodule k A k where
  coact := (TensorProduct.mk k k A).flip 1
  coassoc := by
    ext
    simp [Algebra.TensorProduct.one_def]
  coact_counit := by
    ext
    simp

/-- Property. The invariant forms of degree one on a comodule with a basis are the maps of comodules
to the trivial comodule. -/
theorem isInvariantForm_iff_mem_comoduleHom {M : Type*} [AddCommMonoid M] [Module k M]
    (P : RightComodule k A M) (b : Module.Basis ι k M) (f : M →ₗ[k] k) :
    IsInvariantForm (coefficientMatrix P b) (fun J : Fin 1 → ι => f (b (J 0))) ↔
      f ∈ comoduleHom P (trivialComodule k A) := by
  have key (j : ι) : ((fun i => algebraMap k A (f (b i))) ᵥ* coefficientMatrix P b) j =
      TensorProduct.lid k A (f.rTensor A (P.coact (b j))) := by
    rw [coact_basis P b, map_sum, map_sum]
    simp [vecMul, dotProduct, Algebra.smul_def]
  rw [isInvariantForm_one_iff (isComatrix_coefficientMatrix P b) fun i => f (b i), comoduleHom,
    LinearMap.mem_eqLocus]
  constructor
  · refine fun h => b.ext fun j => (TensorProduct.lid k A).injective ?_
    refine Eq.trans ?_ ((congrFun h j).symm.trans (key j))
    simp [trivialComodule, Algebra.algebraMap_eq_smul_one]
  · refine fun h => funext fun j => (key j).trans ?_
    refine (congrArg (TensorProduct.lid k A) (LinearMap.congr_fun h (b j))).symm.trans ?_
    simp [trivialComodule, Algebra.algebraMap_eq_smul_one]

/-- Value. A form of degree two with the matrix `E` is invariant if `vᵀ * E * v = E`. -/
theorem isInvariantForm_two_iff (hv : IsComatrix k v) (E : Matrix ι ι k) :
    IsInvariantForm v (fun J : Fin 2 → ι => E (J 0) (J 1)) ↔
      vᵀ * (E.map (algebraMap k A) * v) = E.map (algebraMap k A) := by
  rw [IsInvariantForm, and_iff_right hv, ← Matrix.ext_iff, (finTwoArrowEquiv ι).forall_congr_left,
    Prod.forall]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [← (finTwoArrowEquiv ι).symm.sum_comp, Fintype.sum_prod_type]
  simp [Matrix.mul_apply, Finset.mul_sum, List.ofFn_succ, ← Algebra.smul_def]

/-- Value. Under a diagonal matrix of group-like elements a form is invariant exactly if the
elements along each word on which it does not vanish multiply to one. -/
theorem isInvariantForm_diagonal_iff (x : ι → GroupLike k A) {m : ℕ} (g : (Fin m → ι) → k) :
    IsInvariantForm (diagonal fun i => (x i : A)) g ↔
      ∀ J, g J • (List.ofFn fun p => (x (J p) : A)).prod = g J • 1 := by
  rw [IsInvariantForm, and_iff_right (isComatrix_diagonal x)]
  refine forall_congr' fun J => ?_
  rw [Finset.sum_eq_single J, Algebra.algebraMap_eq_smul_one]
  · simp
  · intro I _ hI
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hI
    have h : (0 : A) ∈ List.ofFn fun p => diagonal (fun i => (x i : A)) (I p) (J p) :=
      List.mem_ofFn.2 ⟨p, Matrix.diagonal_apply_ne _ hp⟩
    rw [List.prod_eq_zero h, smul_zero]
  · simp

/-- Property. Every form is invariant under the trivial corepresentation. -/
theorem isInvariantForm_one {m : ℕ} (g : (Fin m → ι) → k) :
    IsInvariantForm (1 : Matrix ι ι A) g := by
  have h := (isInvariantForm_diagonal_iff (A := A) (fun _ => 1) g).2 fun J => by simp
  simpa using h

/-- Property. The product of two invariant forms is invariant. -/
theorem isInvariantForm_mul {m n : ℕ} {g : (Fin m → ι) → k} {g' : (Fin n → ι) → k}
    (h : IsInvariantForm v g) (h' : IsInvariantForm v g') :
    IsInvariantForm v fun J : Fin (m + n) → ι =>
      g (fun p => J (Fin.castAdd n p)) * g' fun p => J (Fin.natAdd m p) := by
  refine ⟨h.1, fun J => ?_⟩
  rw [map_mul, ← h.2, ← h'.2, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
    ← (Fin.appendEquiv m n).sum_comp]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [smul_mul_smul_comm]
  simp [Fin.appendEquiv, List.ofFn_add]
  rfl

end

/-- Example. The alternating form of degree two on a two-dimensional corepresentation of a
commutative bialgebra is invariant exactly if the determinant is one. -/
theorem isInvariantForm_alternating_iff {k A : Type*} [CommRing k] [CommRing A] [Bialgebra k A]
    {v : Matrix (Fin 2) (Fin 2) A} (hv : IsComatrix k v) :
    IsInvariantForm v (fun J : Fin 2 → Fin 2 => (!![0, 1; -1, 0] : Matrix _ _ k) (J 0) (J 1)) ↔
      v.det = 1 := by
  rw [isInvariantForm_two_iff hv, ← Matrix.ext_iff, Matrix.det_fin_two]
  simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · rintro ⟨⟨-, h⟩, -⟩
    linear_combination h
  · intro h
    refine ⟨⟨by ring, by linear_combination h⟩, by linear_combination -h, by ring⟩

/-- Failing example. The corepresentation on a line that is given by a generator of an infinite
cyclic group, as an element of the group algebra, has no invariant form of positive degree but
zero. -/
theorem not_isInvariantForm_generator {m : ℕ} (hm : m ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    ¬ IsInvariantForm !![MonoidAlgebra.of ℚ (Multiplicative ℤ) (.ofAdd 1)]
      fun _ : Fin m → Fin 1 => c := by
  intro h
  have h1 := h.2 0
  rw [Fintype.sum_unique] at h1
  have h2 : MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ) ^ m) c =
      MonoidAlgebra.single 1 c := by
    simpa [List.ofFn_const, Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def] using h1
  have h3 := congrArg Multiplicative.toAdd ((MonoidAlgebra.single_left_inj hc).1 h2)
  simp [hm] at h3

/-- Failing example. A matrix that is no corepresentation has no invariant forms. -/
theorem not_isInvariantForm_two :
    ¬ IsInvariantForm (!![2] : Matrix (Fin 1) (Fin 1) ℤ) (fun _ : Fin 2 → Fin 1 => (0 : ℤ)) :=
  fun h => absurd (congrFun (congrFun h.1.map_counit 0) 0) (by simp)

end Published3.InvariantFormSanity
