/-
Tests for equivariant functors.
-/
import Canon.Lemmas.TensorCat.CategoryGroupAction
import Canon.Published2.EquivariantFunctor.Examples
import Canon.Published2.EquivariantFunctor.Structure
import Canon.TensorCat.Gauging.CrossedFunctor
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Tests for `Published2.EquivariantFunctor`

* Neighbours: an action is a shift in the sense of Mathlib, and equivariant functors are the
  functors that commute with the shifts; functors of braided `G`-crossed categories are
  equivariant.
* Equivariant functors between discrete categories are equivariant maps; for trivial actions on a
  category with one object, characters give the structures of an equivariant functor on the
  identity functor.
* The isomorphism for the unit element.
-/

namespace Published2.EquivariantFunctorSanity

open CategoryTheory TensorCat MulOpposite EquivariantFunctor

universe w v v' u u'

section Neighbours

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {T : CategoryGroupAction G C} {T' : CategoryGroupAction G D}

/-- The isomorphism of an equivariant functor for the unit element is given by the isomorphisms
from the functors by which the unit element acts to the identity functors. -/
theorem iso_one_comp_unitIso (F : EquivariantFunctor T T') (X : C) :
    (F.iso 1).hom.app X ≫ T'.unitIso.hom.app (F.functor.obj X) =
      F.functor.map (T.unitIso.hom.app X) := by
  apply (T'.F 1).map_injective
  rw [← cancel_epi ((F.iso 1).hom.app ((T.F 1).obj X))]
  have h₁ := (F.iso 1).hom.naturality (T.unitIso.hom.app X)
  have h₂ := F.isEquivariant 1 1 X
  have h₃ (g : G) (h : g = 1) : (F.iso g).hom.app X =
      eqToHom (by rw [h]) ≫ (F.iso 1).hom.app X ≫ eqToHom (by rw [h]) := by
    subst h
    simp
  simp only [Functor.comp_map, Functor.id_obj, Functor.comp_obj] at h₁
  rw [← h₁, Functor.map_comp, T'.map_unitIso_hom_app, T.map_unitIso_hom_app, NatTrans.comp_app,
    NatTrans.comp_app, T.congrIso_hom_app, T'.congrIso_hom_app, ← reassoc_of% h₂,
    h₃ _ (one_mul 1)]
  simp [eqToHom_map]

/-- An action of `G` is a shift in the sense of Mathlib, by the opposite group of `G` written
additively. A functor with isomorphisms `s g` is equivariant exactly when these are the
isomorphisms of a functor that commutes with the shifts in the sense of Mathlib. -/
theorem exists_commShift_iff (F : C ⥤ D) (s : ∀ g, T.F g ⋙ F ≅ F ⋙ T'.F g) :
    letI := hasShiftMk C (Additive Gᵐᵒᵖ) T.shiftMkCore
    letI := hasShiftMk D (Additive Gᵐᵒᵖ) T'.shiftMkCore
    (∃ c : F.CommShift (Additive Gᵐᵒᵖ), ∀ g, c.commShiftIso (Additive.ofMul (op g)) = s g) ↔
      IsEquivariant T T' F s := by
  let := hasShiftMk C (Additive Gᵐᵒᵖ) T.shiftMkCore
  let := hasShiftMk D (Additive Gᵐᵒᵖ) T'.shiftMkCore
  have hγ (g h : G) (X : C) :
      (shiftFunctorAdd C (Additive.ofMul (op h)) (Additive.ofMul (op g))).hom.app X =
        (T.γ g h).inv.app X := by
    rw [T.shiftMkCore.shiftFunctorAdd_eq]
    rfl
  have hγ' (g h : G) (Y : D) :
      (shiftFunctorAdd D (Additive.ofMul (op h)) (Additive.ofMul (op g))).inv.app Y =
        (T'.γ g h).hom.app Y := by
    rw [T'.shiftMkCore.shiftFunctorAdd_eq]
    rfl
  have hadd (g h : G) (X : C) : (Functor.CommShift.isoAdd (a := Additive.ofMul (op h))
      (b := Additive.ofMul (op g)) (s h) (s g)).hom.app X =
        F.map ((T.γ g h).inv.app X) ≫ (s g).hom.app ((T.F h).obj X) ≫
          (T'.F g).map ((s h).hom.app X) ≫ (T'.γ g h).hom.app (F.obj X) := by
    refine (Functor.CommShift.isoAdd_hom_app _ _ X).trans ?_
    rw [hγ, hγ']
    rfl
  constructor
  · rintro ⟨c, hc⟩ g h X
    have h₁ := congrArg (fun e => e.hom.app X)
      (F.commShiftIso_add (Additive.ofMul (op h)) (Additive.ofMul (op g)))
    rw [hc, hc] at h₁
    have h₂ := ((congrArg (fun e => e.hom.app X) (hc (g * h))).symm.trans h₁).trans (hadd g h X)
    rw [← cancel_epi (F.map ((T.γ g h).inv.app X)), ← h₂, ← Functor.map_comp_assoc]
    simp
  · intro hs
    refine ⟨⟨fun a => s a.toMul.unop, ?_, fun a b => ?_⟩, fun g => rfl⟩
    · refine Iso.ext (NatTrans.ext (funext fun X => ?_))
      refine Eq.trans ?_ (Functor.CommShift.isoZero_hom_app F (Additive Gᵐᵒᵖ) X).symm
      have h₀ := iso_one_comp_unitIso ⟨F, s, hs⟩ X
      have h₁ := congrArg (fun e => e.hom.app X) T.shiftMkCore.shiftFunctorZero_eq
      have h₂ := congrArg (fun e => e.inv.app (F.obj X)) T'.shiftMkCore.shiftFunctorZero_eq
      change (s 1).hom.app X ≫ _ = F.map _ at h₀
      rw [h₁, h₂]
      refine Eq.trans ?_ (congrArg (· ≫ T'.unitIso.inv.app (F.obj X)) h₀)
      simp
    · refine Iso.ext (NatTrans.ext (funext fun X => ?_))
      refine Eq.trans ?_ (hadd b.toMul.unop a.toMul.unop X).symm
      rw [← hs, ← Functor.map_comp_assoc]
      simp

/-- The isomorphisms of a functor of braided `G`-crossed categories make it equivariant. -/
theorem isEquivariant_crossed {k : Type*} [Field k] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [Preadditive D] [Linear k D] [MonoidalCategory D]
    {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D} (F : BraidedGCrossed.Hom S S') :
    IsEquivariant S.action.toCategoryGroupAction S'.action.toCategoryGroupAction F.functor F.η :=
  fun g h X => (F.η_γ g h X).symm

end Neighbours

section Discrete

variable {G : Type w} [Group G] {X : Type u} {Y : Type u'} [MulAction G X] [MulAction G Y]

/-- A map between two sets with actions of `G` underlies an equivariant functor of the discrete
categories exactly when it is equivariant. -/
theorem exists_discrete_iff (f : X → Y) :
    (∃ F : EquivariantFunctor (CategoryGroupAction.ofMulAction G X)
      (CategoryGroupAction.ofMulAction G Y), ∀ x, F.functor.obj ⟨x⟩ = ⟨f x⟩) ↔
      ∀ (g : G) (x : X), f (g • x) = g • f x := by
  constructor
  · rintro ⟨F, hF⟩ g x
    have h := Discrete.eq_of_hom ((F.iso g).hom.app ⟨x⟩)
    change (F.functor.obj ⟨g • x⟩).as = g • (F.functor.obj ⟨x⟩).as at h
    rwa [hF, hF] at h
  · exact fun hf => ⟨ofMap f hf, fun _ => rfl⟩

end Discrete

section Character

variable {G : Type w} [Group G] {A : Type u} [CommGroup A]

/-- For the trivial actions on the category with one object and the elements of `A` as morphisms,
the multiplications by `c g` make the identity functor equivariant exactly when `c` is
multiplicative. -/
theorem isEquivariant_mulIso_iff (c : G → A) :
    IsEquivariant (CategoryGroupAction.trivial G (SingleObj A))
      (CategoryGroupAction.trivial G (SingleObj A)) (𝟭 _) (fun g => mulIso (c g)) ↔
        ∀ g h, c (g * h) = c g * c h := by
  refine forall₂_congr fun g h => ⟨fun e => ?_, fun e _ => ?_⟩
  · have e' : c (g * h) * 1 = 1 * c h * c g := e (SingleObj.star A)
    rwa [mul_one, one_mul, mul_comm (c h)] at e'
  · change c (g * h) * 1 = 1 * c h * c g
    rw [mul_one, one_mul, mul_comm (c h), e]

/-- A family of isomorphisms that is not compatible with the composition isomorphisms: the
multiplication by the same element other than one for every `g`. -/
theorem not_isEquivariant_const {a : A} (ha : a ≠ 1) :
    ¬ IsEquivariant (CategoryGroupAction.trivial G (SingleObj A))
      (CategoryGroupAction.trivial G (SingleObj A)) (𝟭 _) (fun _ => mulIso a) := fun h =>
  ha (left_eq_mul.1 ((isEquivariant_mulIso_iff fun _ : G => a).1 h 1 1))

end Character

end Published2.EquivariantFunctorSanity
