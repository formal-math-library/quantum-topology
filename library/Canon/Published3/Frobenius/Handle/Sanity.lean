import Canon.CategoryTheory.Monoidal.FrobeniusAlgebra.Sanity
import Canon.CategoryTheory.Monoidal.FrobeniusAlgebra.WindowElement
import Canon.Frobenius.Handle
import Canon.Lemmas.Links3.Frobenius.Objects
import Canon.Published3.Frobenius.Handle

/-!
# Tests of the handle and of the genus states of a Frobenius object

* The handle commutes with multiplication on either side, and it is the multiplication by the state
  of genus one, which is the window element of the library.
* Multiplying the states of genus `g` and `h` gives the state of genus `g + h`: joining two surfaces
  by a pair of pants adds their genera.
* Frobenius homomorphisms carry handles to handles and states to states.
* For a Frobenius algebra `A` over a commutative ring, the handle is the multiplication by the
  handle element of the library and the state of genus `g` is its `g`-th power.
* Values: for the `2 × 2` matrices with the trace, the state of genus `g` is `2 ^ g` times the
  identity matrix and its counit is `2 ^ (g + 1)`; at `g = 1` this is the dimension four of the
  algebra, as for the torus. For `k × k` with the sum of the coordinates the handle is the identity.
-/

namespace Published3.Frobenius.HandleTests

open CategoryTheory MonoidalCategory MonObj ComonObj

open scoped TensorProduct

universe v u

section Category

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The handle is linear for the multiplication on the right. -/
theorem mul_handle_eq_handle_whiskerRight (X : C) [FrobeniusObj X] :
    μ[X] ≫ handle X = handle X ▷ X ≫ μ[X] := by
  rw [handle, ← Category.assoc, FrobeniusObj.mul_comul, comp_whiskerRight]
  simp only [Category.assoc, MonObj.mul_assoc]

/-- The handle is linear for the multiplication on the left. -/
theorem mul_handle_eq_whiskerLeft_handle (X : C) [FrobeniusObj X] :
    μ[X] ≫ handle X = X ◁ handle X ≫ μ[X] := by
  rw [handle, ← Category.assoc, FrobeniusObj.mul_comul', MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc, MonObj.mul_assoc, Iso.inv_hom_id_assoc]

/-- The state of genus one is the window element of the Frobenius algebra. -/
theorem genusState_one (A : FrobeniusAlgebraIn C) :
    letI : FrobeniusObj A.Q := A.toFrob.frob
    genusState A.Q 1 = A.windowElement :=
  rfl

/-- The handle is the multiplication by the state of genus one. -/
theorem handle_eq_mul_genusState_one (X : C) [FrobeniusObj X] :
    handle X = (λ_ X).inv ≫ genusState X 1 ▷ X ≫ μ[X] := by
  rw [genusState, genusState, comp_whiskerRight, Category.assoc,
    ← mul_handle_eq_handle_whiskerRight, MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]

/-- Multiplying the states of genus `g` and `h` gives the state of genus `g + h`. -/
theorem genusState_mul_genusState (X : C) [FrobeniusObj X] (g h : ℕ) :
    (λ_ (𝟙_ C)).inv ≫ (genusState X g ⊗ₘ genusState X h) ≫ μ[X] = genusState X (g + h) := by
  induction h with
  | zero =>
    rw [Nat.add_zero, genusState, tensorHom_def, Category.assoc, MonObj.mul_one,
      rightUnitor_naturality, unitors_inv_equal, Iso.inv_hom_id_assoc]
  | succ h ih =>
    rw [← Nat.add_assoc, genusState, genusState, ← ih, Category.assoc, Category.assoc,
      mul_handle_eq_whiskerLeft_handle, ← tensorHom_comp_whiskerLeft, Category.assoc]

/-- A Frobenius homomorphism commutes with the handles. -/
theorem handle_comp {X Y : C} [FrobeniusObj X] [FrobeniusObj Y] (f : X ⟶ Y) [IsFrobeniusHom f] :
    handle X ≫ f = f ≫ handle Y := by
  rw [handle, handle, Category.assoc, IsMonHom.mul_hom, IsComonHom.hom_comul_assoc]

/-- A Frobenius homomorphism carries the state of genus `g` to the state of genus `g`. -/
theorem genusState_comp {X Y : C} [FrobeniusObj X] [FrobeniusObj Y] (f : X ⟶ Y) [IsFrobeniusHom f]
    (g : ℕ) : genusState X g ≫ f = genusState Y g := by
  induction g with
  | zero => exact IsMonHom.one_hom f
  | succ g ih => rw [genusState, genusState, Category.assoc, handle_comp, reassoc_of% ih]

/-- The handle of the unit object is the identity. -/
theorem handle_tensorUnit :
    letI := FrobeniusObj.instTensorUnit (C := C)
    handle (𝟙_ C) = 𝟙 (𝟙_ C) := by
  simp [handle]

end Category

section Algebra

variable (k : Type u) [CommRing k]

/-- For a Frobenius algebra over `k` the handle is the multiplication by the handle element. -/
theorem handle_apply (A : Type u) [Ring A] [Algebra k A] [Coalgebra k A] [FrobeniusAlgebra k A]
    (a : A) :
    letI := FrobeniusAlgebra.toFrobeniusObj k A
    (handle (ModuleCat.of k A)).hom a = a * FrobeniusAlgebra.handleElement k A :=
  FrobeniusAlgebra.mul'_comul_eq_mul_left a

/-- For a Frobenius algebra over `k` the state of genus `g` is the `g`-th power of the handle
element. -/
theorem genusState_apply (A : Type u) [Ring A] [Algebra k A] [Coalgebra k A] [FrobeniusAlgebra k A]
    (g : ℕ) :
    letI := FrobeniusAlgebra.toFrobeniusObj k A
    (genusState (ModuleCat.of k A) g).hom (1 : k) = FrobeniusAlgebra.handleElement k A ^ g := by
  induction g with
  | zero => exact (map_one (algebraMap k A)).trans (pow_zero _).symm
  | succ g ih => rw [pow_succ, ← ih, ← handle_apply]; rfl

/-- For the `2 × 2` matrices with the trace, the state of genus `g` is `2 ^ g` times the identity
matrix. -/
theorem genusState_matrixObj (g : ℕ) :
    letI := matrixObj k
    (genusState (ModuleCat.of k (Matrix (Fin 2) (Fin 2) k)) g).hom (1 : k) =
      2 ^ g • (1 : Matrix (Fin 2) (Fin 2) k) := by
  let := Frobenius.matrixCoalgebra k (Fin 2)
  have : FrobeniusAlgebra k (Matrix (Fin 2) (Fin 2) k) :=
    FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  have h : FrobeniusAlgebra.handleElement k (Matrix (Fin 2) (Fin 2) k) = 2 • 1 :=
    Frobenius.mul'_comul_one_matrix k (Fin 2)
  refine (genusState_apply k (Matrix (Fin 2) (Fin 2) k) g).trans ?_
  rw [h, smul_pow, one_pow]

/-- The closed surface of genus `g` has the value `2 ^ (g + 1)` for the `2 × 2` matrices with the
trace: two for the sphere, and for the torus the dimension four of the algebra. -/
theorem genusState_matrixObj_counit (g : ℕ) :
    letI := matrixObj k
    (genusState (ModuleCat.of k (Matrix (Fin 2) (Fin 2) k)) g ≫ ε[_]).hom (1 : k) =
      (2 ^ (g + 1) : k) := by
  let := matrixObj k
  show Matrix.trace ((genusState (ModuleCat.of k (Matrix (Fin 2) (Fin 2) k)) g).hom (1 : k)) = _
  rw [genusState_matrixObj, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [pow_succ]

/-- For `ℚ × ℚ` with the sum of the coordinates as counit the handle is the identity. -/
theorem handle_pairObj :
    letI := pairObj
    handle (ModuleCat.of ℚ (ℚ × ℚ)) = 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (a, b) => ?_)
  show LinearMap.mul' ℚ (ℚ × ℚ) (Coalgebra.comul (R := ℚ) ((a, b) : ℚ × ℚ)) = (a, b)
  simp [_root_.Prod.comul_apply]

end Algebra

end Published3.Frobenius.HandleTests
