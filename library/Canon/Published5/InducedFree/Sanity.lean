/-
Tests of the isomorphism of induced modules of equivariant objects with free modules.
-/
import Canon.Lemmas.Published5.EquivariantMapEquivalence
import Canon.Lemmas.Published5.InducedFreeEquivariant
import Canon.Lemmas.TensorCat.EquivariantFusion.Split
import Canon.Published5.InducedFree
import Canon.Published5.InducedModule.Sanity

/-!
# Tests of the isomorphism of induced modules with free modules

* The two functors send an equivariant object `Y` to the module that `Y` induces and to the free
  module on `Y`.
* The inverse isomorphism takes `f ⊗ y` to the family of the `f g • u_g⁻¹ y`. It commutes with the
  actions of the group.
* The canonical functor from the category `D` of equivariant objects to the equivariantization of
  its de-equivariantization is an equivalence.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory Limits TensorCat

universe w v u

attribute [local instance] CentralFunctor.tensorCategory

/-- The second functor is the free module functor. -/
theorem freeTensor_toFunctor {k : Type w} [Field k] {G : Type w} [Group G] [Finite G] {D : Type u}
    [Category.{v} D] [MonoidalCategory D] [IsIdempotentComplete D]
    (Φ : CentralFunctor (Rep.FinDim k G) D) : (freeTensor Φ).toFunctor = Φ.free :=
  rfl

section General

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] {T : GroupAction G C} [Finite G]
  {Φ : CentralFunctor (Rep.FinDim k G) (Equivariant T)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((Φ.toFunctor ⋙ Center.forget (Equivariant T)).obj V).obj)}
  (h : IsRepCentralFunctor Φ e) [HasFiniteBiproducts C] [MonoidalPreadditive C]
  [∀ g, (T.F g).Additive] [IsIdempotentComplete (Equivariant T)]

/-- The first functor sends an equivariant object to the module that the object of `C` induces. -/
theorem forgetInduced_toFunctor :
    h.forgetInduced.toFunctor = Equivariant.forget T ⋙ h.inducedModule :=
  rfl

/-- The inverse isomorphism has the component `f ⊗ y ↦ f g • u_g⁻¹ y` at `g`, and it is the only
isomorphism of the two tensor functors with these components. -/
theorem eq_inducedFreeIso_iff (i : h.forgetInduced ≅ freeTensor Φ) :
    i = h.inducedFreeIso ↔ ∀ (Y : Equivariant T) (g : G),
      (i.inv.hom.app Y).hom.1 ≫ biproduct.π (fun g => (T.F g).obj Y.obj) g =
        (h.eval g ⊗ₘ (Y.u g).inv) ≫ (λ_ ((T.F g).obj Y.obj)).hom :=
  ⟨fun hi => hi ▸ h.existsUnique_inducedFreeIso.choose_spec.1,
    h.existsUnique_inducedFreeIso.choose_spec.2 i⟩

variable [MonoidalLinear k C]

/-- The inverse isomorphism takes `f ⊗ y` to the family of the `f g • u_g⁻¹ y`. -/
theorem point_inducedFreeIso_π (Y : Equivariant T) (f : G → k) (g : G) :
    (λ_ Y.obj).inv ≫ IsRepCentralFunctor.point (Φ := Φ) e f ▷ Y.obj ≫
      (h.inducedFreeIso.inv.hom.app Y).hom.1 ≫ biproduct.π (fun g => (T.F g).obj Y.obj) g =
        f g • (Y.u g).inv := by
  rw [h.inducedFreeIso_inv_app]
  exact h.point_freeObjIso Y f g

/-- The isomorphism from the free module on `Y` to the module that `Y` induces commutes with the
actions of `G` on the two modules. -/
theorem isHom_inducedFreeIso (Y : Equivariant T) :
    Equivariant.IsHom ((freeEquivariant Φ).obj Y)
      (Equivariant.mapObj h.compatibleWithγ_inducedTranslateIso Y)
      (h.inducedFreeIso.inv.hom.app Y) :=
  h.inducedFreeIso_inv_app Y ▸ h.isHom_freeModuleIso Y

include h in
/-- The category of equivariant objects is the equivariantization of its de-equivariantization: the
functor `Y ↦ A ⊗ Y` to the equivariant modules is an equivalence, for every order of the group. -/
theorem IsRepCentralFunctor.isEquivalence_freeEquivariant [IsIdempotentComplete C]
    [∀ g, Functor.Linear k (T.F g)] : (freeEquivariant Φ).toFunctor.IsEquivalence :=
  haveI := h.isEquivalence_inducedModule
  haveI := isEquivalence_mapFunctor h.compatibleWithγ_inducedTranslateIso
  Functor.isEquivalence_of_iso h.mapInducedFreeIso

end General

/-- For the trivial action of the group with two elements on vector spaces, `f ⊗ y` goes to the pair
of the `f g • g⁻¹ y`. -/
theorem point_inducedFreeIso_trivial {Φ : CentralFunctor (Rep.FinDim ℚ ℤˣ)
      (Equivariant (GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ)))}
    {e : ∀ V : Rep.FinDim ℚ ℤˣ, V.obj.V →ₗ[ℚ] (𝟙_ (ModuleCat.{0} ℚ) ⟶
      ((Φ.toFunctor ⋙ Center.forget (Equivariant (GroupAction.trivial ℤˣ _))).obj V).obj)}
    (h : IsRepCentralFunctor Φ e) (Y : Equivariant (GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ)))
    (f : ℤˣ → ℚ) (g : ℤˣ) :
    haveI := Equivariant.isIdempotentComplete (T := GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))
    (λ_ Y.obj).inv ≫ IsRepCentralFunctor.point (Φ := Φ) e f ▷ Y.obj ≫
      (h.inducedFreeIso.inv.hom.app Y).hom.1 ≫ biproduct.π (fun _ : ℤˣ => Y.obj) g =
        f g • (Y.u g).inv :=
  haveI := Equivariant.isIdempotentComplete (T := GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))
  point_inducedFreeIso_π h Y f g

/-- For the trivial action of the group with two elements on vector spaces there are such functors.
The group acts on a vector space of dimension one by signs, and there `f ⊗ y` goes to the pair of
`f 1 • y` and `-f (-1) • y`. -/
theorem exists_point_inducedFreeIso_sign :
    haveI := Equivariant.isIdempotentComplete (T := GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))
    ∃ (Φ : CentralFunctor (Rep.FinDim ℚ ℤˣ)
        (Equivariant (GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))))
      (e : ∀ V : Rep.FinDim ℚ ℤˣ, V.obj.V →ₗ[ℚ] (𝟙_ (ModuleCat.{0} ℚ) ⟶
        ((Φ.toFunctor ⋙ Center.forget (Equivariant (GroupAction.trivial ℤˣ _))).obj V).obj))
      (h : IsRepCentralFunctor Φ e) (Y : Equivariant (GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))),
      Module.finrank ℚ Y.obj = 1 ∧ ∀ (f : ℤˣ → ℚ) (g : ℤˣ),
        (λ_ Y.obj).inv ≫ IsRepCentralFunctor.point (Φ := Φ) e f ▷ Y.obj ≫
          (h.inducedFreeIso.inv.hom.app Y).hom.1 ≫ biproduct.π (fun _ : ℤˣ => Y.obj) g =
            (f g * (g : ℤ)) • 𝟙 Y.obj := by
  obtain ⟨Φ, e, h⟩ :=
    exists_isRepCentralFunctor (k := ℚ) (GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))
  have hs (g : ℤˣ) : (((g : ℤ) : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) ≫
      (((g : ℤ) : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) = 𝟙 _ := by
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp
  let Y : Equivariant (GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ)) :=
    { obj := 𝟙_ _
      u := fun g => ⟨((g : ℤ) : ℚ) • 𝟙 (𝟙_ _), ((g : ℤ) : ℚ) • 𝟙 (𝟙_ _), hs g, hs g⟩
      comm := fun g h => by
        change (((h : ℤ) : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) ≫ (((g : ℤ) : ℚ) • 𝟙 _) =
          𝟙 _ ≫ ((((g * h : ℤˣ) : ℤ) : ℚ) • 𝟙 _)
        simp [mul_smul] }
  exact ⟨Φ, e, h, Y, Module.finrank_self ℚ, fun f g =>
    (point_inducedFreeIso_trivial h Y f g).trans (smul_smul _ _ _)⟩

end Published5

end
