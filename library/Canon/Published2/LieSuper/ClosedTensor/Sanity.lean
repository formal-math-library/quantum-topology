import Canon.Published2.LieSuper.ClosedTensor
import Canon.Published2.LieSuper.StructureForm
import Canon.LieSuper.ClosedUniversalWeightSystem.Sanity
import Canon.LieSuper.ClosedWeightSystem
import Canon.Lemmas.LieSuper.MercedesWeight
import Canon.Lemmas.Links2.LieSuper.TensorPairing
import Canon.LieSuper.TensorCoeff.Sanity
import Canon.Lemmas.Links3.Jacobi.LieTensor

/-!
# Tests for the tensor of a closed Jacobi diagram
-/

namespace Published2.LieSuper.ClosedTensorSanity

open Jacobi Matrix LieSuperalgebraB LieSuperalgebraB.Witness LieSuperalgebraB.TensorCoeffSanity
  LieSuperalgebraB.HomogeneousBasisSanity

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L] [FiniteDimensional K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- The tensor may be computed with any numbering of the trivalent vertices and in any homogeneous
basis. -/
theorem closedTensor_eq (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) (D : TangleDiagram Unit)
    {n : ℕ} (e : D.V ≃ Fin n) :
    closedTensor g B D = ∑ a : Fin (D.legs ()).length → ι, g.tensorCoeff B b
        (D.graph.map (.sumCongr (.prodCongr e (.refl (Fin 3))) D.legIndex)) a •
      PiTensorProduct.tprod K fun i => b.basis (a i) := by
  obtain rfl : n = Fintype.card D.V := by simpa using (Fintype.card_congr e).symm
  have h1 : D.graph.map (.sumCongr (.prodCongr e (.refl (Fin 3))) D.legIndex) =
      (D.graph.map (.sumCongr (.prodCongr (Fintype.equivFin D.V) (.refl (Fin 3)))
        D.legIndex)).relabel ((Fintype.equivFin D.V).symm.trans e) := by
    rw [Diagram.relabel, Diagram.map_map]
    congr 1
    ext x
    rcases x with ⟨v, i⟩ | l <;> simp
  rw [closedTensor, if_pos h, sum_tensorCoeff_smul_tprod g B b, h1,
    tensorCoeff_relabel_of_isMetrized h]

/-- The value for a multilinear form in coordinates. -/
theorem closedPairing_eq (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) (D : TangleDiagram Unit)
    {n : ℕ} (e : D.V ≃ Fin n) (F : MultilinearMap K (fun _ : Fin (D.legs ()).length => L) K) :
    closedPairing g B D F = ∑ a : Fin (D.legs ()).length → ι, g.tensorCoeff B b
      (D.graph.map (.sumCongr (.prodCongr e (.refl (Fin 3))) D.legIndex)) a *
        F fun i => b.basis (a i) := by
  rw [closedPairing, closedTensor_eq h b D e, map_sum]
  simp

/-- For a form that does not metrize the Lie superalgebra the tensor is zero. -/
theorem closedTensor_of_not_isMetrized (h : ¬ g.IsMetrized B) (D : TangleDiagram Unit) :
    closedTensor g B D = 0 := if_neg h

/-- The tensor of one chord is the tensor of the form. -/
theorem closedTensor_strut (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) :
    closedTensor g B SmallDiagram.strut = ∑ i, ∑ j, casimirMatrix B b.basis i j •
      PiTensorProduct.tprod K ![b.basis i, b.basis j] := by
  have h1 : ∀ D : Diagram (Fin 0) (Fin 2), ∑ a : Fin 2 → ι, g.tensorCoeff B b D a •
      PiTensorProduct.tprod K (fun i => b.basis (a i)) = ∑ i, ∑ j, casimirMatrix B b.basis i j •
        PiTensorProduct.tprod K ![b.basis i, b.basis j] := by
    intro D
    rw [← (finTwoArrowEquiv ι).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [tensorCoeff_of_isEmpty_fin_two]
    congr 2
    ext k
    fin_cases k <;> rfl
  exact (closedTensor_eq h b _ (.equivOfIsEmpty Empty (Fin 0))).trans (h1 _)

/-- The universal weight system of `g` is obtained by multiplying the factors of the tensor in the
universal enveloping superalgebra. -/
theorem closedUniversalWeightSystem_eq [CharZero K] (h : g.IsMetrized B) (D : TangleDiagram Unit) :
    g.closedUniversalWeightSystem B (TangleSpace.of _ _ D) =
      PiTensorProduct.lift ((MultilinearMap.mkPiAlgebraFin K _ _).compLinearMap
        fun _ => LieSuper.UniversalEnveloping.ι g) (closedTensor g B D) := by
  rw [closedUniversalWeightSystem_eq_envelopingValue h g.finiteHomogeneousBasis D
    (Fintype.equivFin D.V), closedTensor_eq h g.finiteHomogeneousBasis D (Fintype.equivFin D.V),
    map_sum]
  simp [envelopingValue]

/-- The weight system of a representation of `g` is the value of the tensor for the supertrace of
the product of the operators. -/
theorem weightSystem_eq [CharZero K] {κ : Type*} [Fintype κ] [DecidableEq κ] {ε : κ → ZMod 2}
    {ρ : L →ₗ[K] Matrix κ κ K} (h : g.IsMetrized B) (hρ : g.IsRepresentation ε ρ)
    (D : TangleDiagram Unit) :
    g.weightSystem K B ε ρ (TangleSpace.of _ _ D) = closedPairing g B D
      ((Matrix.supertrace ε).compMultilinearMap
        ((MultilinearMap.mkPiAlgebraFin K _ _).compLinearMap fun _ => ρ)) := by
  rw [weightSystem_of_eq_supertrace K hρ, closedUniversalWeightSystem_eq h]
  refine LinearMap.congr_fun (f := Matrix.supertrace ε ∘ₗ hρ.envelopingMap.toLinearMap ∘ₗ
    PiTensorProduct.lift _) (PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)) _
  simp [map_list_prod, List.map_ofFn, Function.comp_def, envelopingMap_ι hρ]

/-- For the rotation algebra with the dot product, the tensor of the tripod, paired with the dot
products with three vectors, is the structure form. -/
theorem closedPairing_rotation_tripod (x y z : Fin 3 → ℚ) :
    closedPairing rotation dotForm SmallDiagram.tripod
      ((MultilinearMap.mkPiAlgebraFin ℚ 3 ℚ).compLinearMap fun i => dotForm (![x, y, z] i)) =
        structureForm rotation dotForm x y z := by
  obtain ⟨e⟩ : Nonempty (SmallDiagram.tripod.V ≃ Fin 1) := ⟨Equiv.ofUnique Unit (Fin 1)⟩
  refine (closedPairing_eq isMetrized_rotation_dotForm rotationBasis _ e _).trans
    (Eq.trans ?_ (sum_tensorCoeff_rotation_tripod rotationBasis x y z))
  exact Finset.sum_congr rfl fun a _ => congrArg (· * _)
    (congrArg (rotation.tensorCoeff dotForm rotationBasis · a) (tripod_map_refl e))

/-- For a Lie algebra it is the tensor of the weight system of the Lie algebra, written in the
tensor algebra. -/
theorem toTensorAlgebra_closedTensor {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra K 𝔤]
    [FiniteDimensional K 𝔤] {B : LinearMap.BilinForm K 𝔤}
    (hB : (ofLieAlgebra K 𝔤).IsMetrized B) (b : Module.Basis ι K 𝔤) (D : TangleDiagram Unit) :
    TensorPower.toTensorAlgebra (closedTensor (ofLieAlgebra K 𝔤) B D) = LieWeight.tensor B b D :=
  LieWeight.toTensorAlgebra_closedTensor hB b D

end Published2.LieSuper.ClosedTensorSanity
