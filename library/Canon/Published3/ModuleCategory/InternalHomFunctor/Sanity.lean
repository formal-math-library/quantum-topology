/-
Tests of the internal Hom functor as a module functor.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom.Rigid
import Canon.Lemmas.Links3.ModuleCategory.DualHom
import Canon.Published3.ModuleCategory.InternalHomFunctor

/-!
# Tests for the internal Hom functor as a module functor

* For finite-dimensional vector spaces the values have the dimensions `dim W * dim V`.
* The module functor is the one of the library if the objects of `C` have right duals, and the right
  modules are those of the library.
* The algebra `Hom(g, g)` acts so that the evaluation at a product is the evaluation in two steps.
* If `g` generates `L`, different morphisms of module functors give different morphisms of modules.
-/

namespace Published3.InternalHomFunctorSanity

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe v u

section Example

variable {k : Type u} [Field k]

/-- Example: finite-dimensional vector spaces have duals, and so `W ↦ Hom(V, W)` is a module functor
for them. -/
theorem isIso_internalHomComparison_dualHom (V c W : FGModuleCat.{u} k) :
    IsIso (internalHomComparison (dualHom V (FGModuleCat.FGModuleCatDual k V)) c W) :=
  Ostrik.isIso_tau _ c (FGModuleCat.FGModuleCatDual k c) W

/-- Example: for finite-dimensional vector spaces the values of the module functor `Hom(V, -)` have
the dimensions `dim W * dim V`. -/
theorem finrank_internalHomModuleFunctor (V W : FGModuleCat.{u} k)
    (h : ∀ c W : FGModuleCat.{u} k,
      IsIso (internalHomComparison (dualHom V (FGModuleCat.FGModuleCatDual k V)) c W)) :
    Module.finrank k ((internalHomModuleFunctor _ h).toFunctor.obj W) =
      Module.finrank k W * Module.finrank k V :=
  finrank_dualHom k V W

/-- Example: for finite-dimensional vector spaces the identity functor goes to a module functor
whose values have the dimensions `dim W * dim V`. -/
theorem finrank_internalHomAlgebraFunctor (V W : FGModuleCat.{u} k)
    (h : ∀ c W : FGModuleCat.{u} k,
      IsIso (internalHomComparison (dualHom V (FGModuleCat.FGModuleCatDual k V)) c W)) :
    Module.finrank k
        (((internalHomAlgebraFunctor _ h).obj ⟨𝟭 (FGModuleCat k)⟩).A.toFunctor.obj W) =
      Module.finrank k W * Module.finrank k V :=
  finrank_dualHom k V W

end Example

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L : Type u} [Category.{v} L]
  [MonoidalLeftAction C L] {g : L} (ih : ∀ l : L, InternalHom C g l)
  (h : ∀ (c : C) (l : L), IsIso (internalHomComparison ih c l))

/-- Property: the values are the internal Homs, and the structure isomorphisms are the comparison
maps. -/
theorem internalHomModuleFunctor_lineator (c : C) (l : L) :
    (μₗ (internalHomModuleFunctor ih h).toFunctor c l : c ⊗ (ih l).obj ⟶ (ih (c ⊙ₗ l)).obj) =
      internalHomComparison ih c l :=
  rfl

/-- Property: a morphism `f` goes to the morphism of internal Homs that is composition with `f`. -/
theorem internalHomModuleFunctor_map {l l' : L} (f : l ⟶ l') :
    (show (ih l).obj ⟶ (ih l').obj from (internalHomModuleFunctor ih h).toFunctor.map f) ⊵ₗ g ≫
      (ih l').ev = (ih l).ev ≫ f :=
  Ostrik.ihomMap_ev ih f

section Link

attribute [local instance] internalHomFunctorLeftLinear

/-- Property: if the objects of `C` have right duals, the module functor `Hom(g, -)` is the one of
the library, for the internal Homs that are right adjoints of the action. -/
theorem nonempty_iso_internalHomFunctor [RightRigidCategory C] [HasInternalHom C L] (g : L) :
    let ih (l : L) : InternalHom C g l :=
      ⟨(internalHomFunctor C g).obj l, fun Z => (internalHomAdjunction C g).homEquiv Z l,
        fun f h => (internalHomAdjunction C g).homEquiv_naturality_left f h⟩
    ∀ h : ∀ (c : C) (l : L), IsIso (internalHomComparison ih c l),
      Nonempty (internalHomModuleFunctor ih h ≅ ⟨internalHomFunctor C g⟩) := by
  intro ih h
  have hev (l : L) : (ih l).ev = (internalHomAdjunction C g).counit.app l :=
    ((internalHomAdjunction C g).homEquiv_counit _ _ _).trans (by simp)
  refine ⟨ModuleFunctor.isoMk (NatIso.ofComponents (fun l => Iso.refl _) fun {l l'} f => ?_)
    fun c l => ?_⟩
  · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change (internalHomAdjunction C g).homEquiv _ _ ((ih l).ev ≫ f) = _
    rw [hev, Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit, Category.assoc]
    exact (internalHomAdjunction C g).right_triangle_components_assoc l _
  · have := h c l
    have hc : internalHomComparison ih c l = μₗ (internalHomFunctor C g) c l := by
      refine congrArg ((internalHomAdjunction C g).homEquiv _ _) ?_
      exact congrArg (fun t => (αₗ c ((internalHomFunctor C g).obj l) g).hom ≫ c ⊴ₗ t) (hev l)
    change 𝟙 _ ≫ δₗ (internalHomFunctor C g) c l = inv (internalHomComparison ih c l) ≫ c ◁ 𝟙 _
    rw [Category.id_comp, IsIso.eq_inv_comp, hc, Functor.LeftLinear.μₗ_comp_δₗ]
    exact (MonoidalCategory.whiskerLeft_id _ _).symm

/-- Property: for the internal Homs of the library `Hom(g, F m)` is its right module over
`Hom(g, g)`. -/
theorem internalHomAlgebraFunctor_action_eq {M : Type u} [Category.{v} M] [MonoidalLeftAction C M]
    [HasInternalHom C L] (g : L) (F : ModuleFunctor C M L) (m : M) :
    let ih (l : L) : InternalHom C g l :=
      ⟨(internalHomFunctor C g).obj l, fun Z => (internalHomAdjunction C g).homEquiv Z l,
        fun f h => (internalHomAdjunction C g).homEquiv_naturality_left f h⟩
    ∀ h : ∀ (c : C) (l : L), IsIso (internalHomComparison ih c l),
      ((internalHomAlgebraFunctor ih h).obj F).a.natTrans.app m =
        ((internalHomModFunctor C g).obj (F.toFunctor.obj m)).act := by
  intro ih h
  have hev (l : L) : (ih l).ev = (internalHomAdjunction C g).counit.app l :=
    ((internalHomAdjunction C g).homEquiv_counit _ _ _).trans (by simp)
  change (internalHomAdjunction C g).homEquiv _ _ ((αₗ _ _ g).hom ≫ _ ⊴ₗ (ih g).ev ≫
    (ih (F.toFunctor.obj m)).ev) = _
  rw [hev, hev]
  rfl

end Link

section Algebra

variable {M : Type u} [Category.{v} M] [MonoidalLeftAction C M] {F G : ModuleFunctor C M L}

/-- Property: the algebra `Hom(g, g)` acts on `Hom(g, F m)` by composition, that is, the evaluation
at a product is the evaluation in two steps. -/
theorem internalHomAlgebraFunctor_action_ev (m : M) :
    (show (ih (F.toFunctor.obj m)).obj ⊗ (ih g).obj ⟶ (ih (F.toFunctor.obj m)).obj from
        ((internalHomAlgebraFunctor ih h).obj F).a.natTrans.app m) ⊵ₗ g ≫
          (ih (F.toFunctor.obj m)).ev =
      (αₗ _ _ g).hom ≫ (ih (F.toFunctor.obj m)).obj ⊴ₗ (ih g).ev ≫ (ih (F.toFunctor.obj m)).ev :=
  InternalHom.comp_ev _ _ _

/-- Property: if `g` generates `L`, so that the evaluations `Hom(g, l) ⊙ₗ g ⟶ l` are epimorphisms,
a morphism of module functors is determined by the morphism of right modules that it gives. -/
theorem internalHomAlgebraFunctor_map_injective (hg : ∀ l, Epi (ih l).ev) {η θ : F ⟶ G}
    (e : (internalHomAlgebraFunctor ih h).map η = (internalHomAlgebraFunctor ih h).map θ) :
    η = θ := by
  refine ModuleFunctor.hom_ext (NatTrans.ext (funext fun m => ?_))
  have h1 : Ostrik.ihomMap ih (η.natTrans.app m) = Ostrik.ihomMap ih (θ.natTrans.app m) :=
    congrArg (fun t => t.f.natTrans.app m) e
  have := hg (F.toFunctor.obj m)
  rw [← cancel_epi (ih (F.toFunctor.obj m)).ev, ← Ostrik.ihomMap_ev, ← Ostrik.ihomMap_ev, h1]

end Algebra

end Published3.InternalHomFunctorSanity
