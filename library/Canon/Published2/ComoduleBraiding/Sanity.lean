import Canon.Lemmas.Comodule.BicharacterForm
import Canon.Lemmas.Comodule.RFormCoquasitriangular
import Canon.Published2.ComoduleBraiding
import Canon.RingTheory.Bialgebra.Coquasitriangular.Sanity
import Canon.RingTheory.Coalgebra.Comodule.Braiding

/-!
# Tests for the R-matrix and the monodromy of two comodules

For vectors of degrees `a` and `b` the R-matrix is multiplication with the value of the form on `a`
and `b`, and the monodromy is multiplication with the product of its two values.  Over a Hopf
algebra the R-matrix followed by the exchange of the factors is a map of comodules.  For vector
spaces graded by the integers both operators are powers of a parameter.
-/

namespace Published2.ComoduleBraidingSanity

open scoped TensorProduct

open ComoduleBraiding

universe u v w

section Bialgebra

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A] {r : A →ₗ[k] A →ₗ[k] k}
  (hr : HopfAlgebra.IsCoquasitriangular r) (X Y : Comod.{u, v, w} k A)

/-- The R-matrix in terms of the coactions. -/
theorem rMatrix_tmul {ι κ : Type*} [Fintype ι] [Fintype κ] {x : X} {y : Y} {x₀ : ι → X} {x₁ : ι → A}
    {y₀ : κ → Y} {y₁ : κ → A} (hx : X.coact x = ∑ i, x₀ i ⊗ₜ x₁ i)
    (hy : Y.coact y = ∑ j, y₀ j ⊗ₜ y₁ j) :
    rMatrix hr X Y (x ⊗ₜ y) = ∑ i, ∑ j, r (x₁ i) (y₁ j) • (x₀ i ⊗ₜ[k] y₀ j) := by
  simp only [rMatrix, LinearMap.comp_apply, TensorProduct.map_tmul, hx, hy, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, map_sum, LinearEquiv.coe_coe, TensorProduct.tensorTensorTensorComm_tmul,
    LinearMap.lTensor_tmul, TensorProduct.lift.tmul, TensorProduct.rid_tmul]
  exact Finset.sum_comm

/-- Two vectors of degrees `a` and `b`, that is `x ↦ x ⊗ a` and `y ↦ y ⊗ b` under the coactions. -/
theorem rMatrix_tmul_of_degree {x : X} {y : Y} {a b : A} (hx : X.coact x = x ⊗ₜ a)
    (hy : Y.coact y = y ⊗ₜ b) : rMatrix hr X Y (x ⊗ₜ y) = r a b • (x ⊗ₜ[k] y) := by
  refine (rMatrix_tmul hr X Y (ι := Unit) (κ := Unit) (x₀ := fun _ => x) (x₁ := fun _ => a)
    (y₀ := fun _ => y) (y₁ := fun _ => b) ?_ ?_).trans ?_ <;> simp [hx, hy]

/-- The monodromy of two vectors of degrees `a` and `b`. -/
theorem monodromy_tmul_of_degree {x : X} {y : Y} {a b : A} (hx : X.coact x = x ⊗ₜ a)
    (hy : Y.coact y = y ⊗ₜ b) : monodromy hr X Y (x ⊗ₜ y) = (r a b * r b a) • (x ⊗ₜ[k] y) := by
  simp only [monodromy, LinearMap.comp_apply, rMatrix_tmul_of_degree hr X Y hx hy, map_smul,
    LinearEquiv.coe_coe, TensorProduct.comm_tmul, rMatrix_tmul_of_degree hr Y X hy hx, smul_smul]

end Bialgebra

/-- Over a commutative bialgebra the R-matrix of the trivial form is the identity. -/
theorem rMatrix_trivialForm {k : Type u} {A : Type v} [Field k] [CommRing A] [Bialgebra k A]
    (X Y : Comod.{u, v, w} k A) :
    rMatrix (CoquasitriangularSanity.isCoquasitriangular_trivialForm_iff.2 mul_comm) X Y = 1 := by
  refine TensorProduct.ext' fun x y => ?_
  have h (s : X ⊗[k] A) (t : Y ⊗[k] A) :
      TensorProduct.rid k (X ⊗[k] Y) ((TensorProduct.lift
        (CoquasitriangularSanity.trivialForm (k := k))).lTensor (X ⊗[k] Y)
          (TensorProduct.tensorTensorTensorComm k X A Y A (s ⊗ₜ t))) =
      TensorProduct.rid k X (Coalgebra.counit.lTensor X s) ⊗ₜ
        TensorProduct.rid k Y (Coalgebra.counit.lTensor Y t) := by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s s' hs hs' => simp only [TensorProduct.add_tmul, map_add, hs, hs']
    | tmul x a =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' => simp only [TensorProduct.tmul_add, map_add, ht, ht']
      | tmul y b =>
        simp [CoquasitriangularSanity.trivialForm_apply, TensorProduct.smul_tmul',
          TensorProduct.tmul_smul, smul_smul, mul_comm]
  refine (h _ _).trans ?_
  rw [X.counit_apply, Y.counit_apply, TensorProduct.rid_tmul, TensorProduct.rid_tmul, one_smul,
    one_smul]
  rfl

section HopfAlgebra

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] (r : FDComod.RForm k A)
  (X Y : FDComod k A)

/-- For an r-form the R-matrix followed by the exchange of the factors is the braiding of the
library. -/
theorem comm_comp_rMatrix :
    (TensorProduct.comm k X Y).toLinearMap ∘ₗ rMatrix r.isCoquasitriangular X.toComod Y.toComod =
      r.braidMap X Y := by
  refine FDComod.RForm.ext_basis_tmul (Module.finBasis k X) (Module.finBasis k Y) fun i j => ?_
  rw [r.braidMap_basis X Y, LinearMap.comp_apply,
    rMatrix_tmul _ X.toComod Y.toComod (FDComod.coact_basis X _ i) (FDComod.coact_basis Y _ j),
    map_sum, Finset.sum_comm]
  simp only [map_sum, map_smul, LinearEquiv.coe_coe, TensorProduct.comm_tmul, LinearMap.flip_apply]

/-- For an r-form the R-matrix followed by the exchange of the factors is a map of comodules. -/
theorem comm_comp_rMatrix_mem : (TensorProduct.comm k X Y).toLinearMap ∘ₗ
    rMatrix r.isCoquasitriangular X.toComod Y.toComod ∈
      FDComod.homSubmodule (X.tensorObj Y) (Y.tensorObj X) := by
  rw [comm_comp_rMatrix]
  exact r.braidMap_comm X Y

end HopfAlgebra

/-! ### Left comodules -/

/-- If the coactions are written on the left, the R-matrix followed by the exchange of the factors
is the braiding of left comodules. -/
theorem comm_comp_rMatrix_eq_braiding {k : Type u} {A : Type v} [Field k] [Ring A]
    [Bialgebra k A] {r : A →ₗ[k] A →ₗ[k] k} (hr : HopfAlgebra.IsCoquasitriangular r)
    (X Y : Comod.{u, v, w} k A) (ρX : LeftComodule k A X) (ρY : LeftComodule k A Y)
    (hX : ρX.coact = (TensorProduct.comm k X A).toLinearMap ∘ₗ X.coact)
    (hY : ρY.coact = (TensorProduct.comm k Y A).toLinearMap ∘ₗ Y.coact) :
    (TensorProduct.comm k X Y).toLinearMap ∘ₗ rMatrix hr X Y =
      LeftComodule.braiding r.flip ρX ρY := by
  have key (s : X ⊗[k] A) (t : Y ⊗[k] A) :
      TensorProduct.comm k X Y (TensorProduct.rid k (X ⊗[k] Y)
          ((TensorProduct.lift r).lTensor (X ⊗[k] Y)
            (TensorProduct.tensorTensorTensorComm k X A Y A (s ⊗ₜ t)))) =
        TensorProduct.lid k (Y ⊗[k] X) (TensorProduct.map (TensorProduct.lift r.flip) LinearMap.id
          (TensorProduct.tensorTensorTensorComm k A Y A X
            (TensorProduct.comm k Y A t ⊗ₜ TensorProduct.comm k X A s))) := by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s s' hs hs' =>
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hs, hs']
    | tmul x a =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' =>
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, ht, ht']
      | tmul y b => simp
  refine TensorProduct.ext' fun x y => (key _ _).trans ?_
  rw [LeftComodule.braiding, hX, hY]
  rfl

/-! ### Graded vector spaces -/

section Graded

variable {k : Type u} [Field k] (q : kˣ)

/-- The one-dimensional comodule of degree `m` over the group algebra of the integers. -/
noncomputable def line (m : ℤ) : Comod.{u, u, u} k (MonoidAlgebra k (Multiplicative ℤ)) where
  carrier := k
  coact := (TensorProduct.mk k k _).flip (MonoidAlgebra.single (.ofAdd m) 1)
  coassoc := by ext; simp
  counit := by ext; simp

/-- The bicharacter of the integers with the values `q ^ (m n)`. -/
def powerCharacter : Multiplicative ℤ →* Multiplicative ℤ →* kˣ :=
  (zpowersMulHom kˣ).toMonoidHom.comp (zpowersHom kˣ q)

/-- Its form is coquasitriangular, so that the graded vector spaces form a braided category. -/
theorem isCoquasitriangular_powerForm :
    HopfAlgebra.IsCoquasitriangular (HopfAlgebra.bicharacterForm (powerCharacter q)) :=
  HopfAlgebra.isCoquasitriangular_bicharacterForm _

/-- The R-matrix of two lines of degrees `m` and `n` is the number `q ^ (m n)`, and their monodromy
is the number `q ^ (2 m n)`. -/
theorem monodromy_line (m n : ℤ) :
    rMatrix (isCoquasitriangular_powerForm q) (line m) (line n) = ((q ^ (m * n) : kˣ) : k) • 1 ∧
      monodromy (isCoquasitriangular_powerForm q) (line m) (line n) =
        ((q ^ (2 * m * n) : kˣ) : k) • 1 := by
  have hq := isCoquasitriangular_powerForm q
  have h (m n : ℤ) : HopfAlgebra.bicharacterForm (powerCharacter q)
      (MonoidAlgebra.single (.ofAdd m) 1) (MonoidAlgebra.single (.ofAdd n) 1) =
        ((q ^ (m * n) : kˣ) : k) := by
    simp [powerCharacter, HopfAlgebra.bicharacterForm_single, zpow_mul, zpow_comm]
  constructor <;> refine TensorProduct.ext' fun x y => ?_
  · exact (rMatrix_tmul_of_degree hq (line m) (line n) rfl rfl).trans (by rw [h]; rfl)
  · refine (monodromy_tmul_of_degree hq (line m) (line n) rfl rfl).trans ?_
    rw [h, h, ← Units.val_mul, ← zpow_add, mul_comm n, ← two_mul, ← mul_assoc]
    rfl

end Graded

end Published2.ComoduleBraidingSanity
