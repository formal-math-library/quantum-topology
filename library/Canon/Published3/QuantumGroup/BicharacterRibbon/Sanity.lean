/-
Tests of the ribbon category of graded modules of a bicharacter.
-/
import Canon.Lemmas.Links3.QuantumGroup.ProjectiveWeightRepExample
import Canon.Published3.QuantumGroup.BicharacterRibbon

/-!
# The twist of a bicharacter, tested

The twist of a line of degree `x` is its self-braiding `β x x`. The pivotal structure of the ribbon
category is the canonical map of a module to its double dual, so that every line has the dimension
one.
-/

namespace Published3.BicharacterRibbonSanity

universe u

open CategoryTheory MonoidalCategory TensorProduct
open _root_.QuantumGroup Published3.QuantumGroup Published3.QuantumGroup.WeightRep

/-- A vector braided past a tensor in `V^* ⊗ V^**` and contracted with its first factor. -/
theorem lid_rTensor_rTensor {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {c : Module.Dual k V ⊗[k] V →ₗ[k] k} {b : V ⊗[k] Module.Dual k V →ₗ[k] Module.Dual k V ⊗[k] V}
    {v w : V} (hc : ∀ f, c (b (w ⊗ₜ f)) = f v)
    (t : Module.Dual k (Module.Dual k V) ⊗[k] Module.Dual k V) :
    TensorProduct.lid k _ (c.rTensor _ (b.rTensor _ ((TensorProduct.assoc k _ _ _).symm
      (w ⊗ₜ TensorProduct.comm k _ _ t)))) = Module.Dual.eval k V v ∘ₗ dualTensorHom k _ _ t := by
  induction t with
  | zero => simp
  | tmul φ f => ext g; simp [hc, mul_comm]
  | add s t hs ht => simp only [map_add, tmul_add, hs, ht, LinearMap.comp_add]

section

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X}
  {h : I → X →+ ℤ} {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}
  (β : AddChar X (AddChar X kˣ)) (M : ProjectiveWeightRep D k q)

/-- A vector `v` of weight `x`, braided past a linear form `f` and evaluated, gives
`(β x x)⁻¹ f(v)`. -/
theorem contractLeft_weightedFlip {x : X} {v : M.obj.V} (hv : v ∈ M.obj.weight x)
    (f : Module.Dual k M.obj.V) :
    contractLeft k M.obj.V
      (weightedFlip (fun x y => (β x y : k)) M.obj M.obj.dual (((β x x : k) • v) ⊗ₜ[k] f)) = f v := by
  refine LinearMap.congr_fun (M.obj.dual.linearMap_ext
    (f := contractLeft k M.obj.V ∘ₗ weightedFlip (fun x y => (β x y : k)) M.obj M.obj.dual ∘ₗ
      TensorProduct.mk k M.obj.V _ ((β x x : k) • v))
    (g := Module.Dual.eval k M.obj.V v) fun y (f : Module.Dual k M.obj.V) hf => ?_) f
  refine (congrArg (contractLeft k M.obj.V) (weightedFlip_tmul _ M.obj M.obj.dual
    (Submodule.smul_mem _ (β x x : k) hv) hf)).trans ?_
  change contractLeft k M.obj.V ((β x y : k) • f ⊗ₜ[k] ((β x x : k) • v)) = f v
  rw [map_smul, contractLeft_apply, map_smul]
  by_cases hy : x = -y
  · rw [smul_smul, ← Units.val_mul, ← AddChar.map_add_eq_mul, hy, add_neg_cancel,
      AddChar.map_zero_eq_one, Units.val_one, one_smul]
  · rw [mem_dualWeight.1 hf x hy v hv, smul_zero, smul_zero]

variable [IsEmpty I]

/-- The twist on a vector of weight `x`. -/
theorem twist_apply {x : X} {v : M.obj.V} (hv : v ∈ M.obj.weight x) :
    ((ProjectiveWeightRep.bicharacterRibbon β).twist M).hom.hom.1 v = (β x x : k) • v :=
  weightScalar_apply _ M.obj hv

/-- The twist of a homogeneous vector is the self-braiding. -/
theorem braiding_self {x : X} {v w : M.obj.V} (hv : v ∈ M.obj.weight x) (hw : w ∈ M.obj.weight x) :
    ((ProjectiveWeightRep.bicharacterBraided β).braiding M M).hom.hom.1 (v ⊗ₜ w) =
      w ⊗ₜ[k] ((ProjectiveWeightRep.bicharacterRibbon β).twist M).hom.hom.1 v := by
  rw [twist_apply β M hv, tmul_smul]
  exact weightedFlip_tmul _ M.obj M.obj hv hw

/-- The canonical map of a module to its double dual is the pivotal structure of the ribbon
category. -/
theorem canonicalPivotal_apply (v : M.obj.V) :
    letI := ProjectiveWeightRep.bicharacterBraided (D := D) (q := q) β
    letI := ProjectiveWeightRep.bicharacterRibbon (D := D) (q := q) β
    (RibbonCategory.canonicalPivotal M).hom.1 v = Module.Dual.eval k M.obj.V v := by
  let := ProjectiveWeightRep.bicharacterBraided (D := D) (q := q) β
  let := ProjectiveWeightRep.bicharacterRibbon (D := D) (q := q) β
  refine LinearMap.congr_fun (M.obj.linearMap_ext (f := (RibbonCategory.canonicalPivotal M).hom.1)
    (g := Module.Dual.eval k M.obj.V) fun x v hv => ?_) v
  have e := lid_rTensor_rTensor (contractLeft_weightedFlip β M hv)
    (canonicalTensor k (Module.Dual k M.obj.V))
  rw [dualTensorHom_canonicalTensor, LinearMap.comp_id, ← weightScalar_apply (fun x => (β x x : k)) M.obj hv,
    ← one_smul k (TensorProduct.comm k _ _ (canonicalTensor k (Module.Dual k M.obj.V)))] at e
  exact e

/-- The dimension of a free module is its rank. In particular every line has the dimension one. -/
theorem dim_apply {ι : Type*} [Fintype ι] (b : Module.Basis ι k M.obj.V) :
    letI := ProjectiveWeightRep.bicharacterBraided (D := D) (q := q) β
    letI := ProjectiveWeightRep.bicharacterRibbon (D := D) (q := q) β
    (RibbonCategory.dim M).hom.1 (1 : k) = (Fintype.card ι : k) := by
  let := ProjectiveWeightRep.bicharacterBraided (D := D) (q := q) β
  let := ProjectiveWeightRep.bicharacterRibbon (D := D) (q := q) β
  have e : (RibbonCategory.canonicalPivotal M).hom.1 = Module.Dual.eval k M.obj.V :=
    LinearMap.ext (canonicalPivotal_apply β M)
  refine (congrArg (fun g : M.obj.V →ₗ[k] Module.Dual k (Module.Dual k M.obj.V) =>
    contractLeft k (Module.Dual k M.obj.V) (g.rTensor _
      ((1 : k) • TensorProduct.comm k _ _ (canonicalTensor k M.obj.V)))) e).trans ?_
  simp [canonicalTensor_eq_sum b]

end

/-- The twist of the line of degree `1` is `β 1 1`. -/
theorem twist_line (β : AddChar ℤ (AddChar ℤ ℚˣ)) :
    ((ProjectiveWeightRep.bicharacterRibbon β).twist
      (ProjectiveWeightRep.torusRep ℚ 1 ![(1 : ℤ)])).hom.hom.1 (1 : Fin 1 → ℚ) =
        (β 1 1 : ℚ) • (1 : Fin 1 → ℚ) :=
  twist_apply β (ProjectiveWeightRep.torusRep ℚ 1 ![(1 : ℤ)]) fun i hi => (hi (by simp)).elim

end Published3.BicharacterRibbonSanity
