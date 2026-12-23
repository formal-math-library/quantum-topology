import Canon.Other.Proofs.Category.DualClosed
import Canon.Other.Proofs.Category.Spherical
import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Semisimple
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightTrace
import Canon.Other.Proofs.QuantumGroup.TiltingCategory
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Modules of type one are spherical

At every parameter the two traces given by `K_{2ρ}` agree on finite-dimensional modules of type
one, in finite type. So a class of them closed under tensor products and duals, such as the
tilting modules, is an additive spherical category.

## Main statements

* `Canon.LusztigSpecialisation.catTrace_eq_rightCatTrace`
* `Canon.LusztigSpecialisation.isAdditiveSpherical_of_isTypeOne`
* `Canon.LusztigSpecialisation.tiltingModules_isAdditiveSpherical`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.LusztigSpecialisation

universe u v

variable {I : Type v} {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ : kˣ}

/-- On a module of type one both traces agree. -/
theorem catTrace_eq_rightCatTrace (hD : D.IsFiniteType)
    {X : FinDimModule k (LusztigSpecialisation D ζ)} (hX : IsTypeOne D ζ X) (f : X ⟶ X) :
    letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
    catTrace f = rightCatTrace f := by
  have hg := isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD
  let := FinDimModule.pivotalCategory hg
  set g := pivotalElement D ζ
  let f' : X →ₗ[LusztigSpecialisation D ζ] X :=
    ⟨f.hom.hom.hom.toAddHom, fun u x => LinearMap.congr_fun (f.comm u) x⟩
  let e : X.toFGModuleCat ≅ X.toFGModuleCat :=
    (LinearEquiv.ofBijective (X.action g)
        ((Module.End.isUnit_iff _).1 (hg.isGroupLikeElem.isUnit.map X.action))).toFGModuleCatIso
  have hinv : ∀ x, e.inv.hom.hom (g • x) = x := fun x =>
    LinearMap.congr_fun (congrArg (fun m => m.hom.hom) e.hom_inv_id) x
  refine FinDimModule.hom_ext (FGModuleCat.hom_ext (LinearMap.ext_ring ?_))
  refine (FGModuleCatPivotal.catTrace_eq_trace k X.toFGModuleCat
    (f.hom ≫ FGModuleCat.ofHom (X.action g))).trans ?_
  refine (trace_pivotalElement_comp hD hX f' (g' := e.inv.hom.hom) hinv).trans ?_
  refine (LinearMap.trace_comp_comm' (R := k) (f := f'.restrictScalars k)
    (g := e.inv.hom.hom)).trans ?_
  exact (FGModuleCatPivotal.rightCatTrace_eq_trace k X.toFGModuleCat (e.inv ≫ f.hom)).symm

variable (P : ObjectProperty (FinDimModule k (LusztigSpecialisation D ζ))) [P.IsMonoidal]
  [IsClosedUnderRightDuals P]

/-- Modules of type one closed under tensor products and duals form an additive spherical
category. -/
theorem isAdditiveSpherical_of_isTypeOne (hD : D.IsFiniteType)
    (hP : ∀ X, P X → IsTypeOne D ζ X) :
    letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
    letI := DualClosed.rightRigidCategory P
    letI := DualClosed.pivotalCategory P
    IsAdditiveSpherical k P.FullSubcategory := by
  let := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
  let := DualClosed.rightRigidCategory P
  let := DualClosed.pivotalCategory P
  refine
    { trace_eq := fun {X} f =>
        ObjectProperty.hom_ext _ (catTrace_eq_rightCatTrace hD (hP _ X.property) f.hom)
      finiteDimensional := fun X Y => ?_
      unit_bijective := ⟨fun c d h => ?_, fun f => ?_⟩ }
  · exact FiniteDimensional.of_injective ((P.ι).mapLinearMap k (X := X) (Y := Y))
      fun _ _ h => ObjectProperty.hom_ext _ h
  · have h' := congrArg (fun m : 𝟙_ P.FullSubcategory ⟶ 𝟙_ P.FullSubcategory =>
      (m.hom.hom.hom.hom (1 : k) : k)) h
    have h'' : c * 1 = d * (1 : k) := h'
    simpa using h''
  · refine ⟨(f.hom.hom.hom.hom (1 : k) : k), ?_⟩
    refine ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext
      (LinearMap.ext_ring ?_)))
    show (f.hom.hom.hom.hom (1 : k) : k) * 1 = f.hom.hom.hom.hom (1 : k)
    exact mul_one _

/-- In finite type the tilting modules form an additive spherical category at every parameter,
once they are closed under tensor products and duals. -/
theorem tiltingModules_isAdditiveSpherical (hD : D.IsFiniteType)
    [(tiltingModules D ζ).IsMonoidal] [IsClosedUnderRightDuals (tiltingModules D ζ)] :
    letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD)
    letI := DualClosed.rightRigidCategory (tiltingModules D ζ)
    letI := DualClosed.pivotalCategory (tiltingModules D ζ)
    IsAdditiveSpherical k (tiltingModules D ζ).FullSubcategory :=
  isAdditiveSpherical_of_isTypeOne _ hD fun _ h => h.1

end Canon.LusztigSpecialisation

end
