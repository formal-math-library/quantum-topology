/-
Tests for the homomorphisms out of the quantum matrix algebra.
-/
import Canon.Published2.QuantumMatrix.Basic.Sanity
import Canon.Published2.QuantumMatrix.Hom

/-!
# Tests for the homomorphisms out of the quantum matrix algebra

The homomorphism that a quantum matrix gives: its values on generators, on products and on the
quantum determinant, and that every homomorphism arises from exactly one quantum matrix.  The map
onto `O_q(SL_n)`: its values, that it is surjective, that it is compatible with the bialgebra
structures and sends the quantum determinant to `1`, and that it is not injective.
-/

namespace Published2.QuantumMatrix.HomSanity

open QuantumGroup
open scoped TensorProduct

universe u v

variable {R : Type u} [CommRing R] {q : Rˣ} {n : ℕ} {B : Type v} [Ring B] [Algebra R B]

/-- Value. The homomorphism that a quantum matrix gives, on a generator. -/
theorem lift_gen_eq (X : Matrix (Fin n) (Fin n) B) (hX : IsQuantumMatrix q X) (i j : Fin n) :
    lift X hX (FRTBialgebra.gen _ i j) = X i j :=
  FRTBialgebra.lift_gen X _ i j

/-- Property. Quantum matrices are the same as homomorphisms out of `O_q(M_n)`. -/
theorem existsUnique_eq_lift (f : OqM R q n →ₐ[R] B) :
    ∃! X : Matrix (Fin n) (Fin n) B, ∃ hX : IsQuantumMatrix q X, f = lift X hX := by
  refine ⟨Matrix.of fun i j => f (FRTBialgebra.gen _ i j), ⟨isRTT_iff_isQuantumMatrix.1
    ((FRTBialgebra.isRTT_gen _).map f), FRTBialgebra.hom_ext fun i j => ?_⟩, ?_⟩
  · rw [lift_gen_eq]
    rfl
  · rintro X ⟨hX, rfl⟩
    ext i j
    exact (lift_gen_eq X hX i j).symm

/-- Value. The homomorphism that a quantum matrix gives sends the quantum determinant of `O_q(M_n)`
to that of the matrix. -/
theorem lift_det (X : Matrix (Fin n) (Fin n) B) (hX : IsQuantumMatrix q X) :
    lift X hX (det R q n) = qdet q fun i j => X i j :=
  (map_qdet (lift X hX) q _).trans (congrArg (qdet q) (funext₂ (lift_gen_eq X hX)))

/-- Example. A quantum matrix for `q = 2` with rational `3 × 3` matrices as entries gives a
homomorphism whose image is not commutative. -/
theorem lift_example :
    ∃ (X : Matrix (Fin 2) (Fin 2) (Matrix (Fin 3) (Fin 3) ℚ))
      (hX : IsQuantumMatrix (Units.mk0 (2 : ℚ) two_ne_zero) X),
      lift X hX (FRTBialgebra.gen _ 0 1 * FRTBialgebra.gen _ 0 0) ≠
        lift X hX (FRTBialgebra.gen _ 0 0 * FRTBialgebra.gen _ 0 1) := by
  refine ⟨_, BasicSanity.isQuantumMatrix_example, ?_⟩
  rw [map_mul, map_mul, lift_gen_eq, lift_gen_eq]
  decide +kernel

/-- Value. The map onto `O_q(SL_n)` on a generator. -/
theorem toOqSL_gen_eq (i j : Fin n) : toOqSL R q n (FRTBialgebra.gen _ i j) = OqSL.x i j :=
  lift_gen_eq _ _ i j

/-- Property. The map onto `O_q(SL_n)` is surjective. -/
theorem toOqSL_surjective : Function.Surjective (toOqSL R q n) := by
  rw [← AlgHom.range_eq_top, eq_top_iff, ← OqSL.adjoin_range_x, Algebra.adjoin_le_iff]
  rintro _ ⟨p, rfl⟩
  exact ⟨FRTBialgebra.gen _ p.1 p.2, toOqSL_gen_eq p.1 p.2⟩

/-- Value. The map onto `O_q(SL_n)` sends the quantum determinant to `1`. -/
theorem toOqSL_det_eq : toOqSL R q n (det R q n) = 1 :=
  (lift_det _ _).trans OqSL.qdet_x

/-- Property. The map onto `O_q(SL_n)` is compatible with the comultiplications and the counits. -/
theorem toOqSL_comul (a : OqM R q n) :
    Coalgebra.comul (R := R) (toOqSL R q n a) =
        TensorProduct.map (toOqSL R q n).toLinearMap (toOqSL R q n).toLinearMap
          (Coalgebra.comul (R := R) a) ∧
      Coalgebra.counit (R := R) (toOqSL R q n a) = Coalgebra.counit (R := R) a := by
  have h1 : (Bialgebra.comulAlgHom R (OqSL R q n).1).comp (toOqSL R q n) =
      (Algebra.TensorProduct.map (toOqSL R q n) (toOqSL R q n)).comp
        (Bialgebra.comulAlgHom R (OqM R q n)) :=
    FRTBialgebra.hom_ext fun i j => by
      simp [toOqSL_gen_eq, OqSL.coalgebra_comul_x, FRTBialgebra.comul_gen]
  have h2 : (Bialgebra.counitAlgHom R (OqSL R q n).1).comp (toOqSL R q n) =
      Bialgebra.counitAlgHom R (OqM R q n) :=
    FRTBialgebra.hom_ext fun i j => by
      simp [toOqSL_gen_eq, OqSL.coalgebra_counit_x, FRTBialgebra.counit_gen]
  exact ⟨DFunLike.congr_fun h1 a, DFunLike.congr_fun h2 a⟩

/-- Non-example. The map onto `O_q(SL_n)` is not injective for `n ≥ 1`, over a non-trivial ring. -/
theorem toOqSL_not_injective [Nontrivial R] :
    ¬ Function.Injective (toOqSL R q (n + 1)) := by
  intro h
  have h1 : det R q (n + 1) = 1 := h (toOqSL_det_eq.trans (map_one _).symm)
  have h2 := lift_det (q := q) _ (BasicSanity.isQuantumMatrix_diagonal
    (fun _ : Fin (n + 1) => (0 : R)) fun _ _ => rfl)
  rw [h1, map_one] at h2
  refine one_ne_zero (h2.trans ((qdet_diagonal q fun _ : Fin (n + 1) => (0 : R)).trans ?_))
  simp

end Published2.QuantumMatrix.HomSanity
