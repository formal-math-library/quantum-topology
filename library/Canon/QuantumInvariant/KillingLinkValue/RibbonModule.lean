/-
The ribbon category of the topologically free modules of finite rank over a topological ribbon
Hopf algebra.
-/
import Canon.Lemmas.CategoryTheory.MatMonoidal.Twist
import Canon.Lemmas.Hadic.ModuleDual
import Canon.Lemmas.Hadic.RibbonInverse
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The modules of finite rank over a topological ribbon Hopf algebra

Let `A` be a topological ribbon Hopf algebra over `k⟦X⟧`, `h = X`, with coproduct `Δ`, counit `ε`,
antipode `S`, universal R-matrix `R` and ribbon element `v`.  The topologically free modules
`V[[h]]` with `V` of finite rank form a ribbon category: `A` acts on a tensor product through `Δ`,
on the unit object `k[[h]]` through `ε` and on a dual module through `S`; the braiding is the action
of `R` followed by the exchange of the two factors, and the twist is the action of `v⁻¹`.

## Main definitions

* `QuantumInvariant.RibbonModule hS hv`: this category.
* `QuantumInvariant.RibbonModule.twist hS hv`: its twist.
* `QuantumInvariant.RibbonModule.scalar`: the power series by which an endomorphism of the unit
  object multiplies.

## Main result

* `QuantumInvariant.RibbonModule.isRibbon_twist`: the twist is a ribbon structure.
-/

open CategoryTheory MonoidalCategory PowerSeries Hadic
open scoped TensorProduct

universe u v

namespace QuantumInvariant

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
  {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {v : A}

/-- The topologically free modules `V[[h]]` of finite rank over a topological ribbon Hopf algebra.
The proofs of the laws of the antipode and of the ribbon element are arguments because the
structure of a ribbon category depends on them. -/
def RibbonModule (_ : IsAntipode k Δ ε S) (_ : IsRibbonElement k Δ ε S R v) : Type _ :=
  ObjectProperty.FullSubcategory fun M : TopologicallyFreeModule k A => Module.Finite k M.V

namespace RibbonModule

variable (hS : IsAntipode k Δ ε S) (hv : IsRibbonElement k Δ ε S R v)

/-- The homomorphisms of modules. -/
instance : Category (RibbonModule hS hv) :=
  inferInstanceAs (Category (ObjectProperty.FullSubcategory _))

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- The unit module has finite rank, and so has a tensor product of two modules of finite rank. -/
theorem isMonoidal_finite (h : IsBialgebra k Δ ε) :
    letI := TopologicallyFreeModule.monoidalCategory h
    ObjectProperty.IsMonoidal fun M : TopologicallyFreeModule k A => Module.Finite k M.V :=
  letI := TopologicallyFreeModule.monoidalCategory h
  { prop_unit := inferInstanceAs (Module.Finite k k)
    prop_tensor := fun X Y (_ : Module.Finite k X.V) (_ : Module.Finite k Y.V) =>
      inferInstanceAs (Module.Finite k (X.V ⊗[k] Y.V)) }

/-- The tensor product of modules: `A` acts through the coproduct. -/
noncomputable instance : MonoidalCategory (RibbonModule hS hv) :=
  letI := TopologicallyFreeModule.monoidalCategory hS.isBialgebra
  haveI := isMonoidal_finite hS.isBialgebra
  inferInstanceAs (MonoidalCategory (ObjectProperty.FullSubcategory _))

/-- The braiding: the action of `R` followed by the exchange of the two factors. -/
noncomputable instance : BraidedCategory (RibbonModule hS hv) :=
  letI := TopologicallyFreeModule.monoidalCategory hS.isBialgebra
  haveI := isMonoidal_finite hS.isBialgebra
  letI := TopologicallyFreeModule.braidedCategory hS.isBialgebra hv.toIsUniversalRMatrix
  inferInstanceAs (BraidedCategory (ObjectProperty.FullSubcategory _))

/-- The dual module, on which `a` acts by the transpose of the action of `S a`. -/
noncomputable instance : RightRigidCategory (RibbonModule hS hv) where
  rightDual M :=
    haveI : Module.Finite k M.obj.V := M.property
    letI := TopologicallyFreeModule.monoidalCategory hS.isBialgebra
    haveI := isMonoidal_finite hS.isBialgebra
    letI P := ModuleDual.exactPairing hS M.obj
    { rightDual := ⟨ModuleDual.dual hS M.obj,
        inferInstanceAs (Module.Finite k (Module.Dual k M.obj.V))⟩
      exact :=
        { coevaluation' := ObjectProperty.homMk P.coevaluation'
          evaluation' := ObjectProperty.homMk P.evaluation'
          coevaluation_evaluation' := ObjectProperty.hom_ext _ P.coevaluation_evaluation'
          evaluation_coevaluation' := ObjectProperty.hom_ext _ P.evaluation_coevaluation' } }

/-- The action of a central element, as an endomorphism of a module. -/
noncomputable def centralHom (M : RibbonModule hS hv) (w : A) (hw : ∀ a, w * a = a * w) : M ⟶ M :=
  ObjectProperty.homMk ⟨FormalHom.ofSeries (FormalSeries.toPowerSeries (M.obj.ρ w)), fun a =>
    intertwines_ofSeries (by rw [← map_mul, ← map_mul, hw])⟩

/-- The twist of the modules over a ribbon Hopf algebra: the action of the inverse `v⁻¹` of the
ribbon element. -/
noncomputable def twist : 𝟭 (RibbonModule hS hv) ≅ 𝟭 (RibbonModule hS hv) :=
  NatIso.ofComponents (fun M =>
    { hom := centralHom hS hv M (Ring.inverse v) (RibbonInverse.central hS hv)
      inv := centralHom hS hv M v hv.central
      hom_inv_id := by
        refine ObjectProperty.hom_ext _ (Subtype.ext ?_)
        refine (FormalHom.ofSeries_mul _ _).symm.trans ?_
        rw [← map_mul, ← map_mul, Ring.mul_inverse_cancel _ (RibbonInverse.isUnit hS hv), map_one,
          map_one, FormalHom.ofSeries_one]
        rfl
      inv_hom_id := by
        refine ObjectProperty.hom_ext _ (Subtype.ext ?_)
        refine (FormalHom.ofSeries_mul _ _).symm.trans ?_
        rw [← map_mul, ← map_mul, Ring.inverse_mul_cancel _ (RibbonInverse.isUnit hS hv), map_one,
          map_one, FormalHom.ofSeries_one]
        rfl })
    (fun {_ _} f => ObjectProperty.hom_ext _ (Subtype.ext (Eq.symm (f.hom.2 (Ring.inverse v)))))

/-- The power series by which an endomorphism of the unit object `k[[h]]` multiplies. -/
def scalar (f : 𝟙_ (RibbonModule hS hv) ⟶ 𝟙_ (RibbonModule hS hv)) : k⟦X⟧ :=
  PowerSeries.mk fun n => (show k →ₗ[k] k from f.hom.1 n) 1

open TopologicallyFreeModule ModuleDual

/-- The action of `v⁻¹` is a twist. -/
theorem isTwist_twist : TensorCat.IsTwist (twist hS hv) := by
  intro M N
  refine ObjectProperty.hom_ext _ (Subtype.ext ?_)
  let P (X Y : TopologicallyFreeModule k A) (z : completedTensor k A A) :=
    FormalHom.ofSeries (FormalSeries.toPowerSeries (tensorAction X Y z))
  let θ (X : TopologicallyFreeModule k A) :=
    FormalHom.ofSeries (FormalSeries.toPowerSeries (X.ρ (Ring.inverse v)))
  let σ (X Y : TopologicallyFreeModule k A) :=
    FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap
  change P M.obj N.obj (Δ (Ring.inverse v)) = FormalHom.comp (FormalHom.comp
      (FormalHom.comp (FormalHom.lTensor M.obj.V (θ N.obj)) (FormalHom.rTensor N.obj.V (θ M.obj)))
      (FormalHom.comp (σ N.obj M.obj) (P N.obj M.obj (braidElement Δ R))))
    (FormalHom.comp (σ M.obj N.obj) (P M.obj N.obj (braidElement Δ R)))
  have hθ : FormalHom.comp (FormalHom.lTensor M.obj.V (θ N.obj))
      (FormalHom.rTensor N.obj.V (θ M.obj)) =
        P M.obj N.obj (tmul k (Ring.inverse v) (Ring.inverse v)) := by
    rw [← FormalHom.rTensor_comp_lTensor, FormalHom.rTensor_ofSeries, FormalHom.lTensor_ofSeries,
      ← FormalHom.ofSeries_mul]
    simp only [P, tensorAction_tmul, map_mul]
    rfl
  have hR : FormalHom.comp (σ M.obj N.obj) (P M.obj N.obj (completedTensorComm k A A R)) =
      FormalHom.comp (P N.obj M.obj R) (σ M.obj N.obj) := intertwines_comm M.obj N.obj R
  have hσ : FormalHom.comp (σ N.obj M.obj) (σ M.obj N.obj) = FormalHom.const LinearMap.id := by
    rw [FormalHom.const_comp_const]
    exact congrArg _ (TensorProduct.comm k M.obj.V N.obj.V).symm_comp
  have hP : ∀ z z', P M.obj N.obj (z * z') = FormalHom.comp (P M.obj N.obj z) (P M.obj N.obj z') :=
    fun z z' => by simp only [P, map_mul, FormalHom.ofSeries_mul]
  rw [braidElement_of_forall Δ hv.mul_comul, hθ, RibbonInverse.comul_eq hS hv, hP, hP]
  simp only [FormalHom.comp_assoc]
  rw [← FormalHom.comp_assoc (P N.obj M.obj R), ← hR, ← FormalHom.comp_assoc (σ N.obj M.obj),
    ← FormalHom.comp_assoc (σ N.obj M.obj), hσ, FormalHom.const_id_comp]

/-- The modules of finite rank over a topological ribbon Hopf algebra form a ribbon category: the
twist of a dual module is the dual of the twist. -/
theorem isRibbon_twist : TensorCat.IsRibbon (twist hS hv) := by
  refine ⟨isTwist_twist hS hv, fun M => ?_⟩
  refine (eq_rightAdjointMate_of_whiskerRight_comp_evaluation _ _ ?_).symm
  have : Module.Finite k M.obj.V := M.property
  refine ObjectProperty.hom_ext _ (Subtype.ext ?_)
  change FormalHom.comp (FormalHom.const (pairing hS M.obj))
      (FormalHom.rTensor M.obj.V (FormalHom.ofSeries (FormalSeries.toPowerSeries
        ((dual hS M.obj).ρ (Ring.inverse v))))) =
    FormalHom.comp (FormalHom.const (pairing hS M.obj))
      (FormalHom.lTensor (dual hS M.obj).V
        (FormalHom.ofSeries (FormalSeries.toPowerSeries (M.obj.ρ (Ring.inverse v)))))
  rw [FormalHom.rTensor_ofSeries, FormalHom.lTensor_ofSeries]
  refine const_comp_map_rTensor _ _ _ fun n f y => ?_
  rw [coeff_dual_ρ_apply, RibbonInverse.antipode_eq hS hv]
  exact (contractLeft_apply _ _).trans (contractLeft_apply _ _).symm

end RibbonModule

end QuantumInvariant
