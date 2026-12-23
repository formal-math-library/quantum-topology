/-
The modules induced by equivariant objects are free.
-/
import Canon.Lemmas.Published5.FreeEquivariantMonoidal
import Canon.Lemmas.Published5.InducedFreeTensor
import Canon.Published5.InducedModuleTensor

/-!
# Induced modules of equivariant objects are free

Let a finite group `G` act on a linear monoidal category `C`, let `D` be the category of equivariant
objects and let `A` be the algebra of functions on `G` in `D`. The module over `A` that an
equivariant object `Y` induces is the free module `A ⊗ Y`. So the tensor functor that forgets the
action of `G` on an object of `D`, followed by the tensor functor of induced modules from `C` to the
de-equivariantization of `D`, is the tensor functor `Y ↦ A ⊗ Y`.

## Main definitions

* `Published5.IsRepCentralFunctor.inducedFreeIso`: the isomorphism of tensor functors.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory Limits TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

universe w v u

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

/-- The tensor functor from a monoidal category `D` over the representations of a finite group `G`
to its de-equivariantization that sends `X` to the free module `A ⊗ X` over the algebra `A` of
functions on `G`. It is `freeEquivariant` without the actions of `G` on the free modules. -/
def freeTensor {k : Type w} [Field k] {G : Type w} [Group G] [Finite G] {D : Type u}
    [Category.{v} D] [MonoidalCategory D] [IsIdempotentComplete D]
    (Φ : CentralFunctor (Rep.FinDim k G) D) :
    MonoidalFunctor D (Mod D Φ.regularAlgebra.X) where
  toFunctor := (freeEquivariant Φ).toFunctor ⋙ Equivariant.forget Φ.deEquivAction

namespace IsRepCentralFunctor

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] {T : GroupAction G C} [Finite G]
  {Φ : CentralFunctor (Rep.FinDim k G) (Equivariant T)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((Φ.toFunctor ⋙ Center.forget (Equivariant T)).obj V).obj)}
  (h : IsRepCentralFunctor Φ e) [HasFiniteBiproducts C] [MonoidalPreadditive C]
  [∀ g, (T.F g).Additive]

/-- The free module `A ⊗ Y` on an equivariant object `Y` is the module that the object `Y` of `C`
induces. -/
def freeModuleIso (Y : Equivariant T) : (freeOver Φ).obj Y ≅ h.inducedModule.obj Y.obj :=
  modIsoMk (M := (freeOver Φ).obj Y) (N := h.inducedModule.obj Y.obj)
    (Equivariant.isoMk (X := Φ.regularAlgebra.X ⊗ Y) (Y := inductionObj T Y.obj) (h.freeObjIso Y)
      (h.isHom_freeObjIso Y)) (Equivariant.hom_ext (biproduct.hom_ext _ _ fun g => by
    change (((α_ _ _ _).inv ≫ (MonObj.mul (X := Φ.regularAlgebra.X)).1 ▷ Y.obj) ≫
      (h.freeObjIso Y).hom) ≫ _ = (_ ◁ (h.freeObjIso Y).hom ≫ h.smul _) ≫ _
    rw [Category.assoc, Category.assoc, Category.assoc, freeObjIso_π, smul_π,
      whiskerRight_comp_tensorHom_assoc, mul_eval, whiskerLeft_comp_tensorHom_assoc, freeObjIso_π,
      ← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc,
      ← associator_inv_naturality_assoc, leftUnitor_naturality, leftUnitor_tensor_hom_assoc]))

variable [IsIdempotentComplete (Equivariant T)]

/-- The tensor functor that forgets the action of `G` on an equivariant object, followed by the
tensor functor of induced modules. -/
def forgetInduced : MonoidalFunctor (Equivariant T) (Mod (Equivariant T) Φ.regularAlgebra.X) where
  toFunctor := Equivariant.forget T ⋙ h.inducedTensorFunctor.toFunctor

/-- The free modules on equivariant objects are the modules that the objects induce. -/
def freeNatIso : (freeTensor Φ).toFunctor ≅ h.forgetInduced.toFunctor :=
  NatIso.ofComponents h.freeModuleIso fun {X Y} f => Mod.hom_ext _ _ (Equivariant.hom_ext
    (biproduct.hom_ext _ _ fun g => by
    change (_ ◁ f.1 ≫ (h.freeObjIso Y).hom) ≫ biproduct.π (fun g => (T.F g).obj Y.obj) g =
      ((h.freeObjIso X).hom ≫ biproduct.map fun g => (T.F g).map f.1) ≫ biproduct.π _ g
    have h1 : f.1 ≫ (Y.u g).inv = (X.u g).inv ≫ (T.F g).map f.1 := by
      rw [Iso.comp_inv_eq, Category.assoc, f.2 g, Iso.inv_hom_id_assoc]
    rw [Category.assoc, Category.assoc, biproduct.map_π, freeObjIso_π, freeObjIso_π_assoc,
      whiskerLeft_comp_tensorHom_assoc, h1, ← tensorHom_comp_whiskerLeft_assoc,
      leftUnitor_naturality]))

/-- The isomorphism from the free modules to the induced modules respects the tensor structures. -/
theorem isMonoidal_freeNatIso : NatTrans.IsMonoidal h.freeNatIso.hom := by
  refine ⟨?_, fun X Y => ?_⟩
  · refine modUnit_hom_ext ?_
    have h1 := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (h.freeModuleIso (𝟙_ _)).hom.hom)
      (ε_freeEquivariant Φ))
    have h2 := h.ε_inducedMonoidal
    have h3 : ((λ_ (𝟙_ (Equivariant T))).inv ≫ MonObj.one (X := Φ.regularAlgebra.X) ▷
        𝟙_ (Equivariant T)) ≫ (h.freeModuleIso (𝟙_ _)).hom.hom = inductionUnit T :=
      Equivariant.hom_ext (one_freeObjIso h)
    have h4 := congrArg (fun a => ε (Mod.forget (D := Equivariant T) Φ.regularAlgebra.X) ≫ a.hom)
      (congrArg (· ≫ (h.freeModuleIso (𝟙_ _)).hom)
        (Category.id_comp (ε (freeEquivariant Φ).toFunctor).1))
    have h5 := congrArg (fun a => ε (Mod.forget (D := Equivariant T) Φ.regularAlgebra.X) ≫ a.hom)
      ((congrArg (ε h.inducedTensorFunctor.toFunctor ≫ ·) (h.inducedModule.map_id (𝟙_ C))).trans
        (Category.comp_id _))
    exact h4.trans ((h1.trans h3).trans (h2.symm.trans h5.symm))
  · obtain ⟨w, ⟨c⟩⟩ := Φ.tensorCategory_spec.1.2.2 ((freeOver Φ).obj X) ((freeOver Φ).obj Y)
    have h1 := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (h.freeModuleIso (X ⊗ Y)).hom.hom)
      (μ_freeEquivariant Φ X Y))
    have h2 := μ_natural (Mod.forget Φ.regularAlgebra.X) (h.freeModuleIso X).hom
      (h.freeModuleIso Y).hom
    have h3 := (Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ (μ h.inducedTensorFunctor.toFunctor X.obj Y.obj).hom) h2.symm).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (h.existsUnique_inducedMonoidal.choose_spec.1 X.obj Y.obj))))
    have h4 : (μ (freeEquivariant Φ).toFunctor X Y).1 ≫ (h.freeModuleIso (X ⊗ Y)).hom =
        ((h.freeModuleIso X).hom ⊗ₘ (h.freeModuleIso Y).hom) ≫
          μ h.inducedTensorFunctor.toFunctor X.obj Y.obj :=
      Mod.hom_ext _ _ (Cofork.IsColimit.hom_ext c (h1.trans
        ((Equivariant.hom_ext ((freeProduct_freeObjIso h X Y).trans (congrArg (· ≫ _)
          (Equivariant.tensorHom_val (h.freeModuleIso X).hom.hom
            (h.freeModuleIso Y).hom.hom).symm))).trans h3.symm)))
    exact (congrArg (· ≫ _) (Category.id_comp _)).trans (h4.trans (congrArg (_ ≫ ·)
      ((congrArg (_ ≫ ·) (h.inducedModule.map_id _)).trans (Category.comp_id _)).symm))

/-- There is exactly one isomorphism of the two tensor functors whose inverse takes `f ⊗ y` to the
family of the `f g • u_g⁻¹ y`, for the structure `u_g : T_g Y ≅ Y` of the equivariant object `Y`. -/
theorem existsUnique_inducedFreeIso :
    ∃! i : h.forgetInduced ≅ freeTensor Φ, ∀ (Y : Equivariant T) (g : G),
      (i.inv.hom.app Y).hom.1 ≫ biproduct.π (fun g => (T.F g).obj Y.obj) g =
        (h.eval g ⊗ₘ (Y.u g).inv) ≫ (λ_ ((T.F g).obj Y.obj)).hom := by
  have := h.isMonoidal_freeNatIso
  let i : freeTensor Φ ≅ h.forgetInduced :=
    { hom := { hom := h.freeNatIso.hom }
      inv := { hom := h.freeNatIso.inv }
      hom_inv_id := MonoidalFunctor.Hom.ext h.freeNatIso.hom_inv_id
      inv_hom_id := MonoidalFunctor.Hom.ext h.freeNatIso.inv_hom_id }
  exact ⟨i.symm, h.freeObjIso_π, fun j hj => Iso.ext_inv (MonoidalFunctor.Hom.ext (NatTrans.ext
    (funext fun Y => Mod.hom_ext _ _ (Equivariant.hom_ext (biproduct.hom_ext _ _ fun g =>
      (hj Y g).trans (h.freeObjIso_π Y g).symm)))))⟩

/-- The tensor functor that forgets the action of a finite group `G` on an equivariant object,
followed by the tensor functor of induced modules, is isomorphic to the tensor functor that sends an
equivariant object `Y` to the free module `A ⊗ Y` over the algebra `A` of functions on `G`.

The isomorphism identifies the direct sum of the translates of `Y` with `A ⊗ Y`. The component at
`g` of its inverse takes `f ⊗ y` to `f g • u_g⁻¹ y`, for the structure `u_g : T_g Y ≅ Y` of `Y`.

See more: dgno-braided-fusion-i p.42
See more: dgno-braided-fusion-i p.37 -/
def inducedFreeIso : h.forgetInduced ≅ freeTensor Φ :=
  h.existsUnique_inducedFreeIso.choose

end IsRepCentralFunctor

end Published5

end
