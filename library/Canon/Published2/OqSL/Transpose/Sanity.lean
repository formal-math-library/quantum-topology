import Canon.Published2.OqSL.Transpose

/-!
# Tests for the transposition of `O_q(SL_n)`

* The generators are transposed, and doing it twice changes nothing.
* The counit is preserved and the comultiplication is reversed.
-/

namespace Published2.OqSL.Sanity

open QuantumGroup QuantumGroup.OqSL

variable {R : Type} [CommRing R] (q : Rˣ) {n : ℕ}

/-- The generators are transposed. -/
theorem transpose_x (i j : Fin n) : transpose R q n (x i j) = x j i :=
  lift_x _ _ i j

/-- The transposition is an involution. -/
theorem transpose_transpose (a : (OqSL R q n).1) : transpose R q n (transpose R q n a) = a :=
  (transpose R q n).left_inv a

/-- The counit is preserved. -/
theorem counit_transpose (a : (OqSL R q n).1) :
    Coalgebra.counit (R := R) (transpose R q n a) = Coalgebra.counit (R := R) a := by
  have h : (Bialgebra.counitAlgHom R (OqSL R q n).1).comp (transpose R q n).toAlgHom =
      Bialgebra.counitAlgHom R (OqSL R q n).1 := hom_ext fun i j => by
    change Coalgebra.counit (R := R) (transpose R q n (x i j)) =
      Coalgebra.counit (R := R) (x i j : (OqSL R q n).1)
    rw [transpose_x, coalgebra_counit_x, coalgebra_counit_x]
    exact if_congr eq_comm rfl rfl
  exact AlgHom.congr_fun h a

/-- The comultiplication is reversed, as for the transposes of a product of matrices. -/
theorem comul_transpose (a : (OqSL R q n).1) :
    Coalgebra.comul (R := R) (transpose R q n a) =
      Algebra.TensorProduct.map (transpose R q n).toAlgHom (transpose R q n).toAlgHom
        (Algebra.TensorProduct.comm R _ _ (Coalgebra.comul (R := R) a)) := by
  have h : (Bialgebra.comulAlgHom R (OqSL R q n).1).comp (transpose R q n).toAlgHom =
      (Algebra.TensorProduct.map (transpose R q n).toAlgHom (transpose R q n).toAlgHom).comp
        ((Algebra.TensorProduct.comm R _ _).toAlgHom.comp
          (Bialgebra.comulAlgHom R (OqSL R q n).1)) := hom_ext fun i j => by
    change Coalgebra.comul (R := R) (transpose R q n (x i j)) =
      Algebra.TensorProduct.map (transpose R q n).toAlgHom (transpose R q n).toAlgHom
        (Algebra.TensorProduct.comm R _ _ (Coalgebra.comul (R := R) (x i j : (OqSL R q n).1)))
    rw [transpose_x, coalgebra_comul_x, coalgebra_comul_x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul]
    exact congrArg₂ _ (transpose_x q k j).symm (transpose_x q i k).symm
  exact AlgHom.congr_fun h a

end Published2.OqSL.Sanity
