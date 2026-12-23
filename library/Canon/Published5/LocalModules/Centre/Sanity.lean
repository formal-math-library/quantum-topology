/-
Tests of the functor from local modules to the Drinfeld centre of the category of modules.
-/
import Canon.Lemmas.Published5.BraidedCentre
import Canon.Lemmas.Published5.CentreColimit
import Canon.Lemmas.Published5.FluxBimodule
import Canon.Lemmas.Published5.Schauenburg
import Canon.Published5.LocalModules.Centre
import Canon.TensorCat.LocalModule.Braided.Sanity

/-!
# Local modules in the Drinfeld centre of the category of modules: tests

* `centre_obj`, `centre_map`: forgetting the half-braidings gives the functor that sends a local
  module of the centre to its underlying right module.
* `tensorπ_halfBraiding`, `eq_halfBraiding`: the half-braiding over `A` is the one that the
  half-braiding of the module induces, and no other is.
* `isLocal_iff_exists_halfBraiding`: a right module of the centre has a half-braiding that its own
  half-braiding induces exactly if it is local.
* `isEquivalence_centre`: every object of the centre comes from a unique local module, by
  Schauenburg's theorem.
* `halfBraiding_localToCentre`: for an algebra of a braided category the half-braidings are induced
  by the braiding.
* `toric_no_halfBraiding`, `toric_halfBraiding_e_m`: in the toric code, a module without such a
  half-braiding, and the half-braiding of the electric line with the magnetic line.
-/

namespace Published5.LocalModules

open CategoryTheory MonoidalCategory MonObj Limits TensorCat
open DrinfeldCenter (halfBraiding)
open CentralMod (val tensorπ)
open scoped CategoryTheory.Obj

universe v u

section General

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [HasCoequalizers D]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable {A : DrinfeldCenter D} [MonObj A] [IsCommMonObj A]

/-! ### Only local modules have a half-braiding -/

/-- The right module of `D` underlying a right module of the centre. -/
noncomputable def ofCentre (M : RightMod A) : CentralMod A :=
  CentralMod.ofRightMod
    { X := (DrinfeldCenter.forget D).obj M.X
      act := (DrinfeldCenter.forget D).map M.act
      act_one := by
        rw [CentralMod.one_forget]
        exact congrArg (DrinfeldCenter.forget D).map M.act_one
      act_mul := by
        rw [CentralMod.mul_forget, Iso.eq_inv_comp]
        exact congrArg (DrinfeldCenter.forget D).map ((Iso.eq_inv_comp _).1 M.act_mul) }

/-- The half-braiding of a right module of the centre, on its underlying right module. -/
noncomputable def centreβ (M : RightMod A) (V : D) :
    (ofCentre M).X ⊗ V ≅ V ⊗ (ofCentre M).X :=
  halfBraiding M.X V

/-- **Exactly the local modules** of the centre have a half-braiding over `A` that their
half-braiding induces. -/
theorem isLocal_iff_exists_halfBraiding (M : RightMod A) :
    RightMod.isLocal A M ↔ ∃ b : HalfBraiding (ofCentre M), ∀ V : CentralMod A,
      tensorπ (ofCentre M) V ≫ val (b.β V).hom =
        (centreβ M V.X).hom ≫ tensorπ V (ofCentre M) := by
  refine ⟨fun h => ⟨CentralMod.localHalfBraiding (LocalMod.ofRightMod M h),
    CentralMod.tensorπ_halfBraidingIso (LocalMod.ofRightMod M h)⟩, ?_⟩
  rintro ⟨b, hb⟩
  have h : tensorπ (ofCentre M) (𝟙_ (CentralMod A)) ≫ val (b.β (𝟙_ (CentralMod A))).hom ≫
      val (λ_ (ofCentre M)).hom = (ofCentre M).act := by
    rw [← CentralMod.comp_val, b.β_tensorUnit_hom_eq, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, CentralMod.tensorπ_rightUnitor]
  have h' : tensorπ (ofCentre M) (𝟙_ (CentralMod A)) ≫ val (b.β (𝟙_ (CentralMod A))).hom ≫
      val (λ_ (ofCentre M)).hom = (centreβ M (𝟙_ (CentralMod A)).X).hom ≫
        (halfBraiding A (ofCentre M).X).hom ≫ (ofCentre M).act := by
    rw [reassoc_of% hb, CentralMod.tensorπ_leftUnitor]
    rfl
  exact DrinfeldCenter.hom_ext (h'.symm.trans h)

variable [∀ X : DrinfeldCenter D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : DrinfeldCenter D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The module underlying the image of a local module has the same underlying object. -/
theorem nonempty_X_iso (M : LocalMod A) :
    Nonempty (((centre A).toCenter.obj M).1.X ≅ (DrinfeldCenter.forget D).obj M.X) :=
  ⟨Iso.refl _⟩

/-- The module underlying the image of a local module has the same action. -/
theorem centre_obj (M : LocalMod A) :
    ((centre A).toCenter.obj M).1.act = (DrinfeldCenter.forget D).map M.act :=
  rfl

/-- On morphisms the functor forgets that they commute with the half-braidings of `D`. -/
theorem centre_map {M N : LocalMod A} (f : M ⟶ N) :
    val ((centre A).toCenter.map f).f = (DrinfeldCenter.forget D).map f.1 :=
  rfl

/-- The half-braiding over `A` is induced by the half-braiding of the local module. -/
theorem tensorπ_halfBraiding (M : LocalMod A) (V : CentralMod A) :
    tensorπ ((centre A).toCenter.obj M).1 V ≫ val (((centre A).toCenter.obj M).2.β V).hom =
      (halfBraiding M.X V.X).hom ≫ tensorπ V ((centre A).toCenter.obj M).1 :=
  CentralMod.tensorπ_halfBraidingIso M V

/-- No other half-braiding is induced by the half-braiding of the local module. -/
theorem eq_halfBraiding (M : LocalMod A) (b : HalfBraiding ((centre A).toCenter.obj M).1)
    (hb : ∀ V : CentralMod A, tensorπ ((centre A).toCenter.obj M).1 V ≫ val (b.β V).hom =
      (halfBraiding M.X V.X).hom ≫ tensorπ V ((centre A).toCenter.obj M).1) (V : CentralMod A) :
    b.β V = ((centre A).toCenter.obj M).2.β V :=
  Iso.ext (CentralMod.hom_ext ((cancel_epi (tensorπ _ V)).1
    ((hb V).trans (tensorπ_halfBraiding M V).symm)))

/-- **Schauenburg's theorem**: the functor from local modules to the centre is an equivalence. -/
theorem isEquivalence_centre : (centre A).toCenter.IsEquivalence :=
  CentralMod.isEquivalence_localCentre

end General

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
variable [∀ X : DrinfeldCenter C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : DrinfeldCenter C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- On the local modules over a commutative algebra of a braided category, the half-braidings are
those that the braiding induces. -/
theorem halfBraiding_localToCentre {A : C} [MonObj A] [IsCommMonObj A] (M : LocalMod A)
    (V : RightMod A) :
    val (((centre (toCentre A)).toCenter.obj (localToCentre M)).2.β (ofRight V)).hom =
      (((RightMod.localCentre A).obj M).2.β V).hom.1 :=
  rfl

end Braided

/-! ### The toric code -/

section Toric

open ToricRep

attribute [local instance] preservesColimits_tensorLeft_center preservesColimits_tensorRight_center

/-- In the centre of the toric code, the module `fluxMod` over the algebra `𝟙 ⊕ e` is not local, and
its half-braiding induces none over the algebra. -/
theorem toric_no_halfBraiding :
    ¬ ∃ b : HalfBraiding (ofCentre (rightToCentre fluxRight)),
      ∀ V : CentralMod (toCentre chargeAlg),
        tensorπ (ofCentre (rightToCentre fluxRight)) V ≫ val (b.β V).hom =
          (centreβ (rightToCentre fluxRight) V.X).hom ≫
            tensorπ V (ofCentre (rightToCentre fluxRight)) := by
  rw [← isLocal_iff_exists_halfBraiding]
  exact fun h => fluxAct_not_local (congrArg (DrinfeldCenter.forget ToricRep).map h)

/-- The image of an object of the toric code, as a local module over the unit object. -/
noncomputable def toricImage (X : ToricRep) : Center (CentralMod (𝟙_ (DrinfeldCenter ToricRep))) :=
  (centre (𝟙_ (DrinfeldCenter ToricRep))).toCenter.obj (LocalMod.unitMod (toCentre X))

/-- In the toric code, over the unit object, the half-braiding of the electric line `e` with the
magnetic line `m` is minus the exchange of the two factors, as `c_{e,m}` is. -/
theorem toric_halfBraiding_e_m :
    tensorπ (toricImage e).1 (toricImage m).1 ≫ val ((toricImage e).2.β (toricImage m).1).hom =
      -((swap e m).hom ≫ tensorπ (toricImage m).1 (toricImage e).1) :=
  (tensorπ_halfBraiding (LocalMod.unitMod (toCentre e)) (toricImage m).1).trans
    ((congrArg (· ≫ tensorπ (toricImage m).1 (toricImage e).1) braiding_e_m).trans
      (Preadditive.neg_comp _ _))

end Toric

end Published5.LocalModules
