import Canon.RingTheory.HopfAlgebra.RepresentationTensor
import Canon.Lemmas.Hopf.Sweedler
import Canon.Hopf.Representation
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RepresentationTheory.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the tensor product and the unit of representations of a bialgebra

For `Bialgebra.tensorRep`: the formula in terms of the comultiplication, the value on `1 ⊗ 1` in
the tensor square of the regular representation (it is `Δ a`), the values over Sweedler's
four-dimensional Hopf algebra, which is not cocommutative, the diagonal action over a group
algebra and the agreement with Mathlib's tensor product of group representations, and the
compatibility with the rebracketing of threefold tensor products. For `Bialgebra.unitRep`: the
formula in terms of the counit, values over a group algebra and over Sweedler's Hopf algebra, the
agreement with Mathlib's trivial representation, and the unit laws for the tensor product.
Both are compared with the library's `Hopf.tensorRep` and `Hopf.trivialRep`.
-/

namespace BialgebraRepTests

open TensorProduct Bialgebra

/-- The printed formula `ρ_{X ⊗ Y}(a) = (ρ_X ⊗ ρ_Y)(Δ a)`, for `Δ a = a₁ ⊗ a₂`:
`a` sends `x ⊗ y` to `a₁ x ⊗ a₂ y`. -/
theorem tensorRep_tmul_of_comul_tmul (k H X Y : Type*) [CommSemiring k] [Semiring H]
    [Bialgebra k H] [AddCommMonoid X] [Module k X] [AddCommMonoid Y] [Module k Y]
    (ρX : H →ₐ[k] Module.End k X) (ρY : H →ₐ[k] Module.End k Y) (a a₁ a₂ : H)
    (h : Coalgebra.comul (R := k) a = a₁ ⊗ₜ a₂) (x : X) (y : Y) :
    tensorRep ρX ρY a (x ⊗ₜ y) = ρX a₁ x ⊗ₜ ρY a₂ y := by
  simp [tensorRep, h, Module.endTensorEndAlgHom_apply]

/-- The printed formula for `Δ a = a₁ ⊗ a₂ + b₁ ⊗ b₂`: the first factors act on `X` and the
second factors on `Y`. For a primitive element, `Δ a = a ⊗ 1 + 1 ⊗ a`, this is the Leibniz
rule. -/
theorem tensorRep_tmul_of_comul_add (k H X Y : Type*) [CommSemiring k] [Semiring H]
    [Bialgebra k H] [AddCommMonoid X] [Module k X] [AddCommMonoid Y] [Module k Y]
    (ρX : H →ₐ[k] Module.End k X) (ρY : H →ₐ[k] Module.End k Y) (a a₁ a₂ b₁ b₂ : H)
    (h : Coalgebra.comul (R := k) a = a₁ ⊗ₜ a₂ + b₁ ⊗ₜ b₂) (x : X) (y : Y) :
    tensorRep ρX ρY a (x ⊗ₜ y) = ρX a₁ x ⊗ₜ ρY a₂ y + ρX b₁ x ⊗ₜ ρY b₂ y := by
  simp [tensorRep, h, Module.endTensorEndAlgHom_apply]

/-- Over a group algebra a group element acts on a tensor product diagonally. -/
theorem tensorRep_of (k G X Y : Type*) [CommSemiring k] [Group G] [AddCommMonoid X]
    [Module k X] [AddCommMonoid Y] [Module k Y]
    (ρX : MonoidAlgebra k G →ₐ[k] Module.End k X) (ρY : MonoidAlgebra k G →ₐ[k] Module.End k Y)
    (g : G) (x : X) (y : Y) :
    tensorRep ρX ρY (MonoidAlgebra.of k G g) (x ⊗ₜ y) =
      ρX (MonoidAlgebra.of k G g) x ⊗ₜ ρY (MonoidAlgebra.of k G g) y := by
  simp [tensorRep, Module.endTensorEndAlgHom_apply]

/-- Over a group algebra the tensor product of representations is Mathlib's tensor product
`Representation.tprod` of representations of the group. -/
theorem tensorRep_asAlgebraHom (k G V W : Type*) [CommSemiring k] [Group G] [AddCommMonoid V]
    [Module k V] [AddCommMonoid W] [Module k W] (ρV : Representation k G V)
    (ρW : Representation k G W) :
    tensorRep ρV.asAlgebraHom ρW.asAlgebraHom = (ρV.tprod ρW).asAlgebraHom := by
  refine MonoidAlgebra.algHom_ext (fun g => ?_) (Subsingleton.elim _ _)
  apply TensorProduct.ext'
  intro x y
  simp [tensorRep, Module.endTensorEndAlgHom_apply]

/-- The standard rebracketing `(x ⊗ y) ⊗ z ↦ x ⊗ (y ⊗ z)` intertwines the two threefold tensor
products of representations: the tensor product is associative, by the coassociativity of `Δ`. -/
theorem tensorRep_assoc (k H X Y Z : Type*) [CommSemiring k] [Semiring H] [Bialgebra k H]
    [AddCommMonoid X] [Module k X] [AddCommMonoid Y] [Module k Y] [AddCommMonoid Z] [Module k Z]
    (ρX : H →ₐ[k] Module.End k X) (ρY : H →ₐ[k] Module.End k Y) (ρZ : H →ₐ[k] Module.End k Z)
    (a : H) :
    (TensorProduct.assoc k X Y Z).toLinearMap ∘ₗ tensorRep (tensorRep ρX ρY) ρZ a =
      tensorRep ρX (tensorRep ρY ρZ) a ∘ₗ (TensorProduct.assoc k X Y Z).toLinearMap := by
  let e := (TensorProduct.assoc k X Y Z).toLinearMap
  let AXY := (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    (Algebra.TensorProduct.map ρX ρY)
  let AYZ := (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    (Algebra.TensorProduct.map ρY ρZ)
  let Φ := (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    (Algebra.TensorProduct.map ρX AYZ)
  have key (s : H ⊗[k] H) (c : H) : e ∘ₗ Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (AXY s ⊗ₜ ρZ c) = Φ (TensorProduct.assoc k H H H (s ⊗ₜ c)) ∘ₗ e := by
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.zero_tmul, LinearMap.comp_zero,
        LinearMap.zero_comp]
    | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, LinearMap.comp_add,
        LinearMap.add_comp, hs, ht]
    | tmul b b' => exact TensorProduct.ext_threefold fun x y z => rfl
  have hL (t : H ⊗[k] H) : e ∘ₗ Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map (AXY.comp (comulAlgHom k H)) ρZ t) =
      Φ (TensorProduct.assoc k H H H (Coalgebra.comul.rTensor H t)) ∘ₗ e := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
    | add s t hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
    | tmul b c => exact key (Coalgebra.comul b) c
  have hR (t : H ⊗[k] H) : Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map ρX (AYZ.comp (comulAlgHom k H)) t) =
      Φ (Coalgebra.comul.lTensor H t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul b c => rfl
  have := hL (Coalgebra.comul a)
  rw [Coalgebra.coassoc_apply, ← hR] at this
  exact this

/-- In the tensor square of the regular representation, `a` sends `1 ⊗ 1` to `Δ a`. -/
theorem tensorRep_lmul_one_tmul_one (k H : Type*) [CommSemiring k] [Semiring H] [Bialgebra k H]
    (a : H) :
    tensorRep (Algebra.lmul k H) (Algebra.lmul k H) a ((1 : H) ⊗ₜ[k] (1 : H)) =
      Coalgebra.comul (R := k) a := by
  have key : ∀ t : H ⊗[k] H, Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map (Algebra.lmul k H) (Algebra.lmul k H) t)
        ((1 : H) ⊗ₜ[k] (1 : H)) = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [Module.endTensorEndAlgHom_apply]
    | add x y hx hy => rw [map_add, map_add, LinearMap.add_apply, hx, hy]
  exact key _

/-- Sweedler's four-dimensional Hopf algebra, with `Δ x = x ⊗ g + 1 ⊗ x`: in the tensor square
of its regular representation `x` sends `1 ⊗ 1` to `x ⊗ g + 1 ⊗ x`. -/
theorem tensorRep_sweedler_x :
    tensorRep (Algebra.lmul ℚ (Hopf.Sweedler ℚ)) (Algebra.lmul ℚ (Hopf.Sweedler ℚ))
        Hopf.Sweedler.x ((1 : Hopf.Sweedler ℚ) ⊗ₜ[ℚ] (1 : Hopf.Sweedler ℚ)) =
      Hopf.Sweedler.x ⊗ₜ[ℚ] Hopf.Sweedler.g + (1 : Hopf.Sweedler ℚ) ⊗ₜ[ℚ] Hopf.Sweedler.x := by
  rw [tensorRep_lmul_one_tmul_one, Hopf.Sweedler.comul_x]

/-- The order of the two factors of `Δ` matters: the image of `1 ⊗ 1` under `x` is not the
flipped element `g ⊗ x + x ⊗ 1`. -/
theorem tensorRep_sweedler_x_ne :
    tensorRep (Algebra.lmul ℚ (Hopf.Sweedler ℚ)) (Algebra.lmul ℚ (Hopf.Sweedler ℚ))
        Hopf.Sweedler.x ((1 : Hopf.Sweedler ℚ) ⊗ₜ[ℚ] (1 : Hopf.Sweedler ℚ)) ≠
      Hopf.Sweedler.g ⊗ₜ[ℚ] Hopf.Sweedler.x + Hopf.Sweedler.x ⊗ₜ[ℚ] (1 : Hopf.Sweedler ℚ) := by
  rw [tensorRep_sweedler_x]
  intro h
  have h' := congrArg
    (Hopf.Sweedler.tensorCoeff Hopf.Sweedler.coeffXLin Hopf.Sweedler.coeffGLin) h
  simp [Hopf.Sweedler.x, Hopf.Sweedler.g] at h'

/-- On the unit representation `a` acts by the scalar `ε(a)`. -/
theorem unitRep_apply (k H : Type*) [CommSemiring k] [Semiring H] [Bialgebra k H] (a : H)
    (c : k) : unitRep k H a c = Coalgebra.counit (R := k) a * c := by
  simp [unitRep]

/-- Over a group algebra every group element acts trivially on the unit representation. -/
theorem unitRep_of (k G : Type*) [CommSemiring k] [Group G] (g : G) (c : k) :
    unitRep k (MonoidAlgebra k G) (MonoidAlgebra.of k G g) c = c := by
  simp [unitRep]

/-- Over a group algebra the unit representation is Mathlib's trivial representation of the
group on the ground ring. -/
theorem unitRep_eq_trivial (k G : Type*) [CommSemiring k] [Group G] :
    unitRep k (MonoidAlgebra k G) = (Representation.trivial k G k).asAlgebraHom := by
  refine MonoidAlgebra.algHom_ext (fun g => ?_) (Subsingleton.elim _ _)
  apply LinearMap.ext
  intro c
  simp [unitRep]

/-- Values over the group algebra of the group with two elements, with `g` the non-trivial
element: `g - 1` acts by zero on the unit representation and `g + 1` by the scalar `2`. -/
theorem unitRep_of_sub_one :
    unitRep ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))
        (MonoidAlgebra.of ℚ _ (Multiplicative.ofAdd 1) - 1) = 0 ∧
      unitRep ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))
        (MonoidAlgebra.of ℚ _ (Multiplicative.ofAdd 1) + 1) 1 = 2 := by
  constructor
  · ext
    simp [unitRep]
  · simp [unitRep]
    norm_num

/-- The unit representation is a left unit for the tensor product, through the standard map
`c ⊗ x ↦ c • x`, by the counit law of `Δ`. -/
theorem tensorRep_unitRep_left (k H X : Type*) [CommSemiring k] [Semiring H] [Bialgebra k H]
    [AddCommMonoid X] [Module k X] (ρX : H →ₐ[k] Module.End k X) (a : H) :
    (TensorProduct.lid k X).toLinearMap ∘ₗ tensorRep (unitRep k H) ρX a =
      ρX a ∘ₗ (TensorProduct.lid k X).toLinearMap := by
  have key (t : H ⊗[k] H) : (TensorProduct.lid k X).toLinearMap ∘ₗ
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map ((Algebra.ofId k (Module.End k k)).comp
          (counitAlgHom k H)) ρX t) =
      ρX (TensorProduct.lid k H (Coalgebra.counit.rTensor H t)) ∘ₗ
        (TensorProduct.lid k X).toLinearMap := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
    | add s t hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
    | tmul b c =>
      refine TensorProduct.ext' fun c' x => ?_
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_comp, Function.comp_apply,
        counitAlgHom_apply, Algebra.ofId_apply, Module.endTensorEndAlgHom_apply,
        LinearMap.coe_comp, LinearEquiv.coe_coe, TensorProduct.AlgebraTensorModule.map_tmul,
        Module.algebraMap_end_apply, smul_eq_mul, TensorProduct.lid_tmul,
        LinearMap.rTensor_tmul, map_smul, LinearMap.coe_smul, Pi.smul_apply, smul_smul]
  have := key (Coalgebra.comul a)
  rwa [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul] at this

/-- The unit representation is a right unit for the tensor product, through the standard map
`x ⊗ c ↦ c • x`, by the counit law of `Δ`. -/
theorem tensorRep_unitRep_right (k H X : Type*) [CommSemiring k] [Semiring H] [Bialgebra k H]
    [AddCommMonoid X] [Module k X] (ρX : H →ₐ[k] Module.End k X) (a : H) :
    (TensorProduct.rid k X).toLinearMap ∘ₗ tensorRep ρX (unitRep k H) a =
      ρX a ∘ₗ (TensorProduct.rid k X).toLinearMap := by
  have key (t : H ⊗[k] H) : (TensorProduct.rid k X).toLinearMap ∘ₗ
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map ρX ((Algebra.ofId k (Module.End k k)).comp
          (counitAlgHom k H)) t) =
      ρX (TensorProduct.rid k H (Coalgebra.counit.lTensor H t)) ∘ₗ
        (TensorProduct.rid k X).toLinearMap := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
    | add s t hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
    | tmul b c =>
      refine TensorProduct.ext' fun x c' => ?_
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_comp, Function.comp_apply,
        counitAlgHom_apply, Algebra.ofId_apply, Module.endTensorEndAlgHom_apply,
        LinearMap.coe_comp, LinearEquiv.coe_coe, TensorProduct.AlgebraTensorModule.map_tmul,
        Module.algebraMap_end_apply, smul_eq_mul, TensorProduct.rid_tmul,
        LinearMap.lTensor_tmul, map_smul, LinearMap.coe_smul, Pi.smul_apply, smul_smul]
  have := key (Coalgebra.comul a)
  rwa [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul] at this

/-- Over Sweedler's Hopf algebra the group-like `g` acts on the unit representation as the
identity and the skew-primitive `x` by zero. -/
theorem unitRep_sweedler :
    unitRep ℚ (Hopf.Sweedler ℚ) Hopf.Sweedler.g = 1 ∧
      unitRep ℚ (Hopf.Sweedler ℚ) Hopf.Sweedler.x = 0 := by
  constructor
  · ext
    simp [unitRep, Hopf.Sweedler.g]
  · ext
    simp [unitRep, Hopf.Sweedler.x]

/-- The tensor product of representations agrees with the library's `Hopf.tensorRep`. -/
theorem tensorRep_eq_hopf_tensorRep (k H X Y : Type*) [CommSemiring k] [Semiring H]
    [Bialgebra k H] [AddCommMonoid X] [Module k X] [AddCommMonoid Y] [Module k Y]
    (ρX : H →ₐ[k] Module.End k X) (ρY : H →ₐ[k] Module.End k Y) :
    tensorRep ρX ρY = Hopf.tensorRep ρX ρY :=
  rfl

/-- The unit representation agrees with the library's `Hopf.trivialRep`. -/
theorem unitRep_eq_hopf_trivialRep (k H : Type*) [CommSemiring k] [Semiring H] [Bialgebra k H] :
    unitRep k H = Hopf.trivialRep k H := by
  ext a
  simp [unitRep, Hopf.trivialRep]

end BialgebraRepTests
