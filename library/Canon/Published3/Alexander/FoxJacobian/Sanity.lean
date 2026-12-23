import Canon.Published3.Alexander.FoxJacobian
import Canon.Lemmas.Alexander.FoxCalculus
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Tests for the Fox Jacobian matrix

* Read in the group ring of the abelianised presented group it is the Alexander matrix.
* The rules of the free differential calculus for the rows, the fundamental formula, the chain
  rule and the change of the ring.
* The matrix of the trefoil group with both generators sent to `t`, and of a product of two
  generators, which tells the left derivatives from the right ones; the exponent sums; the
  commutator.
* The matrix of the relators of a Wirtinger presentation with every generator sent to `t`; for
  `t = -1` it is the colouring matrix.
-/

namespace Published3.FoxJacobianTest

open FreeGroup LaurentPolynomial

variable {α β ι R S : Type*} [DecidableEq α] [DecidableEq β] [Ring R] [Ring S]

/-- Read in the integral group ring of the abelianised presented group, the Fox Jacobian matrix
is the Alexander matrix of the presentation. -/
theorem alexander_matrix_eq (r : ι → FreeGroup α) :
    Alexander.matrix r = foxJacobian ((MonoidAlgebra.of ℤ _).comp
      (Abelianization.of.comp (PresentedGroup.mk (Set.range r)))) r := by
  refine Matrix.ext fun i j => ?_
  rw [Alexander.matrix_apply]
  change _ = MonoidAlgebra.lift ℤ (MonoidAlgebra ℤ
    (Abelianization (PresentedGroup (Set.range r)))) (FreeGroup α) _ _
  generalize foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (r i)) = u
  have h : (MonoidAlgebra.lift ℤ _ (FreeGroup α) ((MonoidAlgebra.of ℤ _).comp
      (Abelianization.of.comp (PresentedGroup.mk (Set.range r))))).toRingHom =
        MonoidAlgebra.mapDomainRingHom ℤ
          (Abelianization.of.comp (PresentedGroup.mk (Set.range r))) := by
    ext <;> simp
  exact (congrArg (fun f => f u) h).symm

/-- The row of the identity is zero. -/
theorem row_one (φ : FreeGroup α →* R) (r : ι → FreeGroup α) (i : ι) (hi : r i = 1) :
    foxJacobian φ r i = 0 := by
  ext j
  change MonoidAlgebra.lift ℤ R (FreeGroup α) φ _ = 0
  rw [hi, _root_.map_one, foxDerivative_one, map_zero]

/-- The product rule: the row of `u v` is the row of `u` plus `φ(u)` times the row of `v`. -/
theorem row_mul (φ : FreeGroup α →* R) (u v : ι → FreeGroup α) (i : ι) (j : α) :
    foxJacobian φ (u * v) i j = foxJacobian φ u i j + φ (u i) * foxJacobian φ v i j := by
  change MonoidAlgebra.lift ℤ R (FreeGroup α) φ _ = MonoidAlgebra.lift ℤ R (FreeGroup α) φ _ +
    _ * MonoidAlgebra.lift ℤ R (FreeGroup α) φ _
  rw [Pi.mul_apply, foxDerivative_of_mul, map_add, _root_.map_mul, MonoidAlgebra.lift_of]

/-- The rule for inverses: the row of `u⁻¹` is `-φ(u⁻¹)` times the row of `u`. -/
theorem row_inv (φ : FreeGroup α →* R) (u : ι → FreeGroup α) (i : ι) (j : α) :
    foxJacobian φ u⁻¹ i j = -(φ (u i)⁻¹ * foxJacobian φ u i j) := by
  change MonoidAlgebra.lift ℤ R (FreeGroup α) φ _ = -(_ * MonoidAlgebra.lift ℤ R (FreeGroup α) φ _)
  rw [Pi.inv_apply, foxDerivative_of_inv, map_neg, _root_.map_mul, MonoidAlgebra.lift_of]

/-- The Fox Jacobian matrix of the generators themselves is the identity matrix. -/
theorem generators (φ : FreeGroup α →* R) : foxJacobian φ FreeGroup.of = 1 := by
  ext i j
  change MonoidAlgebra.lift ℤ R (FreeGroup α) φ _ = _
  rw [foxDerivative_of_of, Matrix.one_apply]
  split_ifs <;> simp

/-- The fundamental formula: the matrix times the column of the `φ(x_j) - 1` is the column of the
`φ(r i) - 1`. -/
theorem mulVec_sub_one [Fintype α] (φ : FreeGroup α →* R) (r : ι → FreeGroup α) :
    (foxJacobian φ r).mulVec (fun j => φ (FreeGroup.of j) - 1) = fun i => φ (r i) - 1 := by
  ext i
  have h := congrArg (MonoidAlgebra.lift ℤ R (FreeGroup α) φ)
    (of_sub_one_eq_sum_foxDerivative (r i))
  simp only [map_sub, map_sum, _root_.map_mul, MonoidAlgebra.lift_of, _root_.map_one] at h
  exact h.symm

/-- If the homomorphism sends the relators to `1`, the columns `φ(x_j) - 1` are killed: the matrix
has a linear relation between its columns. -/
theorem mulVec_sub_one_eq_zero [Fintype α] (φ : FreeGroup α →* R) (r : ι → FreeGroup α)
    (hr : ∀ i, φ (r i) = 1) :
    (foxJacobian φ r).mulVec (fun j => φ (FreeGroup.of j) - 1) = 0 := by
  rw [mulVec_sub_one]
  ext i
  simp [hr]

/-- A ring homomorphism `f` applied to the entries is the same as `f` applied to the values of
`φ`. -/
theorem map_ringHom (φ : FreeGroup α →* R) (r : ι → FreeGroup α) (f : R →+* S) :
    (foxJacobian φ r).map f = foxJacobian ((f : R →* S).comp φ) r := by
  ext i j
  change f (MonoidAlgebra.lift ℤ R (FreeGroup α) φ _) = MonoidAlgebra.lift ℤ S (FreeGroup α) _ _
  generalize foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (r i)) = u
  have h : f.comp (MonoidAlgebra.lift ℤ R (FreeGroup α) φ).toRingHom =
      (MonoidAlgebra.lift ℤ S (FreeGroup α) ((f : R →* S).comp φ)).toRingHom := by
    ext <;> simp
  exact congrArg (fun g => g u) h

/-- The chain rule: for a homomorphism `f` of free groups, the matrix of the elements `f (r i)` is
the matrix of the `r i` times the matrix of the images of the generators. -/
theorem chain_rule [Fintype β] (φ : FreeGroup α →* R) (f : FreeGroup β →* FreeGroup α)
    (r : ι → FreeGroup β) :
    foxJacobian φ (f ∘ r) = foxJacobian (φ.comp f) r * foxJacobian φ (f ∘ FreeGroup.of) := by
  ext i j
  rw [Matrix.mul_apply]
  change MonoidAlgebra.lift ℤ R (FreeGroup α) φ (foxDerivativeB j (MonoidAlgebra.of ℤ _ (f (r i))))
    = ∑ k, MonoidAlgebra.lift ℤ R (FreeGroup β) (φ.comp f) _ *
      MonoidAlgebra.lift ℤ R (FreeGroup α) φ (foxDerivativeB j (MonoidAlgebra.of ℤ _ (f (of k))))
  rw [← Alexander.mapDomainRingHom_of, foxDerivative_mapDomainRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [_root_.map_mul]
  congr 1
  generalize foxDerivativeB k (MonoidAlgebra.of ℤ (FreeGroup β) (r i)) = u
  have h : (MonoidAlgebra.lift ℤ R (FreeGroup α) φ).toRingHom.comp
      (MonoidAlgebra.mapDomainRingHom ℤ f) =
        (MonoidAlgebra.lift ℤ R (FreeGroup β) (φ.comp f)).toRingHom := by
    ext <;> simp
  exact congrArg (fun g => g u) h

/-- In the group ring of the free group itself, the matrix of the single element `y x` has the
entries `y` at `x` and `1` at `y`. -/
theorem left_convention :
    foxJacobian (MonoidAlgebra.of ℤ (FreeGroup (Fin 2)))
        (fun _ : Fin 1 => FreeGroup.of 1 * FreeGroup.of 0) =
      !![MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) (FreeGroup.of 1), 1] := by
  refine Matrix.ext fun i j => ?_
  rw [show (fun _ : Fin 1 => (FreeGroup.of 1 * FreeGroup.of 0 : FreeGroup (Fin 2))) =
    (fun _ => FreeGroup.of 1) * fun _ => FreeGroup.of 0 from rfl, row_mul]
  have h (k : Fin 2) : foxJacobian (MonoidAlgebra.of ℤ (FreeGroup (Fin 2)))
      (fun _ : Fin 1 => FreeGroup.of k) i j = if k = j then 1 else 0 := by
    rw [← Matrix.one_apply, ← generators (MonoidAlgebra.of ℤ (FreeGroup (Fin 2)))]
    rfl
  rw [h, h]
  fin_cases i
  fin_cases j <;> simp

/-- Along the trivial homomorphism to the integers the entries are the exponent sums of the
generators in the relators, here in `x² y⁻¹`. -/
theorem exponent_sums :
    foxJacobian (1 : FreeGroup (Fin 2) →* ℤ)
        (fun _ : Fin 1 => FreeGroup.of 0 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) = !![2, -1] := by
  let g (k : Fin 2) : Fin 1 → FreeGroup (Fin 2) := fun _ => FreeGroup.of k
  refine Matrix.ext fun i j => ?_
  have hg (k : Fin 2) : foxJacobian (1 : FreeGroup (Fin 2) →* ℤ) (g k) i j =
      if k = j then 1 else 0 := by
    rw [← Matrix.one_apply, ← generators (1 : FreeGroup (Fin 2) →* ℤ)]
    rfl
  change foxJacobian (1 : FreeGroup (Fin 2) →* ℤ) (g 0 * g 0 * (g 1)⁻¹) i j = _
  simp only [row_mul, row_inv, hg, MonoidHom.one_apply]
  fin_cases i
  fin_cases j <;> simp

/-- The homomorphism to the units of `ℤ[t, t⁻¹]` that sends both generators to `t`. -/
noncomputable def toT : FreeGroup (Fin 2) →* ℤ[T;T⁻¹] :=
  (Units.coeHom ℤ[T;T⁻¹]).comp (FreeGroup.lift fun _ => (isUnit_T 1).unit)

/-- The relator `x y x (y x y)⁻¹` of the trefoil group `⟨x, y | x y x = y x y⟩` with both
generators sent to `t`: the Fox Jacobian matrix is the row `(t² - t + 1, -(t² - t + 1))`, whose
entries are the Alexander polynomial of the trefoil up to sign. -/
theorem trefoil :
    foxJacobian toT (fun _ : Fin 1 => (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
        (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹ : FreeGroup (Fin 2))) =
      !![T 2 - T 1 + 1, -(T 2 - T 1 + 1)] := by
  let g (k : Fin 2) : Fin 1 → FreeGroup (Fin 2) := fun _ => FreeGroup.of k
  have hx (k : Fin 2) : toT (FreeGroup.of k) = T 1 := by simp [toT]
  have hinv (w : FreeGroup (Fin 2)) (n : ℤ) (hw : toT w = T n) : toT w⁻¹ = T (-n) := by
    have h := _root_.map_mul toT w⁻¹ w
    rw [inv_mul_cancel, _root_.map_one, hw] at h
    rw [← mul_one (toT w⁻¹), ← T_zero, ← add_neg_cancel n, T_add, ← mul_assoc, ← h, one_mul]
  refine Matrix.ext fun i j => ?_
  have hg (k : Fin 2) : foxJacobian toT (g k) i j = if k = j then 1 else 0 := by
    rw [← Matrix.one_apply, ← generators toT]
    rfl
  change foxJacobian toT (g 0 * g 1 * g 0 * (g 1 * g 0 * g 1)⁻¹) i j = _
  have h3 : toT (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹ = T (-3) :=
    hinv _ 3 (by rw [_root_.map_mul, _root_.map_mul, hx, hx, ← T_add, ← T_add]; norm_num)
  simp only [row_mul, row_inv, hg, Pi.mul_apply, g, _root_.map_mul, hx, h3]
  fin_cases i
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, mul_one, mul_add, mul_neg, ← T_add]
    norm_num
    ring
  · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, mul_one, mul_add, mul_neg, ← T_add]
    norm_num
    ring

/-- The relators `x_l x_j⁻¹ x_k⁻¹ x_j` of a Wirtinger presentation, one for each crossing `i`, with
every generator sent to one unit `t`: the row of a crossing has the entry `1` at `x_l`, the entry
`t⁻¹ - 1` at the arc `x_j` that passes over and the entry `-t⁻¹` at `x_k`, which are added up if two
of the arcs are the same. -/
theorem wirtinger (t : Rˣ) (l j k : ι → α) (i : ι) (c : α) :
    foxJacobian ((Units.coeHom R).comp (FreeGroup.lift fun _ => t))
        (fun i => of (l i) * (of (j i))⁻¹ * (of (k i))⁻¹ * of (j i)) i c =
      (if l i = c then 1 else 0) + (if j i = c then (↑t⁻¹ - 1 : R) else 0) -
        if k i = c then (↑t⁻¹ : R) else 0 := by
  set φ := (Units.coeHom R).comp (FreeGroup.lift fun _ : α => t) with hφ
  have hg (m : ι → α) : foxJacobian φ (fun i => of (m i)) i c = if m i = c then 1 else 0 := by
    rw [← Matrix.one_apply, ← generators φ]
    rfl
  change foxJacobian φ ((fun i => of (l i)) * (fun i => of (j i))⁻¹ * (fun i => of (k i))⁻¹ *
    fun i => of (j i)) i c = _
  simp only [row_mul, row_inv, hg, Pi.mul_apply, Pi.inv_apply]
  have h (a : α) : φ (of a) = t := by simp [hφ]
  have h' (a : α) : φ (of a)⁻¹ = ↑t⁻¹ := by simp [hφ]
  simp only [_root_.map_mul, h, h']
  split_ifs <;> simp [sub_eq_add_neg, add_comm]

/-- At `t = -1` the matrix of the Wirtinger relators is the colouring matrix: the row of a crossing
is the relation `x_l + x_k = 2 x_j` between the colours of its arcs. -/
theorem colouring [Fintype α] (l j k : ι → α) (x : α → ℤ) (i : ι) :
    (foxJacobian ((Units.coeHom ℤ).comp (FreeGroup.lift fun _ => -1))
        (fun i => of (l i) * (of (j i))⁻¹ * (of (k i))⁻¹ * of (j i))).mulVec x i =
      x (l i) - 2 * x (j i) + x (k i) := by
  simp only [Matrix.mulVec, dotProduct, wirtinger]
  simp [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- The row of the commutator `x y x⁻¹ y⁻¹` in the group ring of the free group on `x` and `y`. -/
theorem commutator :
    foxJacobian (MonoidAlgebra.of ℤ (FreeGroup (Fin 2)))
        (fun _ : Fin 1 => of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹) =
      !![1 - MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) (of 0 * of 1 * (of 0)⁻¹),
        MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) (of 0) -
          MonoidAlgebra.of ℤ (FreeGroup (Fin 2)) (of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹)] := by
  let g (k : Fin 2) : Fin 1 → FreeGroup (Fin 2) := fun _ => FreeGroup.of k
  refine Matrix.ext fun i j => ?_
  have hg (k : Fin 2) : foxJacobian (MonoidAlgebra.of ℤ (FreeGroup (Fin 2))) (g k) i j =
      if k = j then 1 else 0 := by
    rw [← Matrix.one_apply, ← generators (MonoidAlgebra.of ℤ (FreeGroup (Fin 2)))]
    rfl
  change foxJacobian (MonoidAlgebra.of ℤ (FreeGroup (Fin 2)))
    (g 0 * g 1 * (g 0)⁻¹ * (g 1)⁻¹) i j = _
  simp only [row_mul, row_inv, hg, Pi.mul_apply, Pi.inv_apply, g, _root_.map_mul]
  fin_cases i
  fin_cases j <;> simp [sub_eq_add_neg, mul_assoc]

end Published3.FoxJacobianTest
