import Canon.TensorCat.FullCentre
import Canon.Lemmas.DrinfeldCenter.Dual
import Canon.TensorCat.DrinfeldCenter.Sanity
import Canon.Lemmas.TensorCat.FullCentre.FreeActSet
import Canon.CategoryTheory.Monoidal.Action.Indecomposable.Sanity
import Canon.Lemmas.TensorCat.FullCentre.Existence
import Canon.Lemmas.TensorCat.FullCentre.UniversalProperty
import Canon.Lemmas.TensorCat.ModuleCategoryInstances
import Canon.Lemmas.TensorCat.VecFusion

/-!
# Tests for the full centre

* The universal property: morphisms into a full centre are the morphisms of module endofunctors
  to the identity (`exists_bijective`); over a linear category it is the value at the identity of
  any right adjoint of the central action (`nonempty_iso_rightAdjoint`).
* For a category over itself it is `I(1)` (`isFullCentre_self_iff`), as in the source's Remark;
  every fusion category has such an algebra, connected étale of the dimension of the category
  (`exists_isFullCentre_regular`), and so does the category of vector spaces.
* It is unique up to a unique isomorphism of algebras and is commutative.
* Values: the unit is the full centre of the lines graded by a group over `𝔽₂`, and these have
  none over a domain with a nontrivial character; a commutative monoid `N` is the full centre of
  the free `N`-sets, and no other monoid is.
-/

namespace TensorCat

universe v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj
open DrinfeldCenter (forget halfBraiding)

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

namespace FullCentreSanity

/-- A trace on the category acting on itself is determined by its value at the unit. -/
theorem trace_self_eq {Z : DrinfeldCenter C} {φ : ∀ m : C, (forget C).obj Z ⊙ₗ m ⟶ m}
    (hφ : IsModuleTrace Z φ) (m : C) :
    φ m = (halfBraiding Z m).hom ≫ m ◁ ((ρ_ ((forget C).obj Z)).inv ≫ φ (𝟙_ C)) ≫ (ρ_ m).hom := by
  have h1 := hφ.1 _ _ (ρ_ m).inv
  have h2 := hφ.2 m (𝟙_ C)
  rw [← cancel_mono (ρ_ m).inv, ← h1]
  simp only [selfLeftAction_actionHomRight, selfLeftAction_actionObj] at h2 ⊢
  rw [h2]
  simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionAssocIso,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [whiskerLeft_rightUnitor_inv_assoc, Iso.hom_inv_id_assoc,
    ← rightUnitor_inv_naturality_assoc, whiskerLeft_rightUnitor_inv_assoc]

/-- Moving past an object and evaluating is a trace on the category acting on itself. -/
theorem isModuleTrace_self {Z : DrinfeldCenter C} (u : (forget C).obj Z ⟶ 𝟙_ C) :
    IsModuleTrace Z fun m : C => (halfBraiding Z m).hom ≫ m ◁ u ≫ (ρ_ m).hom := by
  refine ⟨fun m m' f => ?_, fun c m => ?_⟩
  · simp only [selfLeftAction_actionHomRight, Category.assoc]
    rw [DrinfeldCenter.halfBraiding_naturality_assoc, ← whisker_exchange_assoc]
    simp
  · simp only [selfLeftAction_actionObj, selfLeftAction_actionHomRight,
      selfLeftAction_actionHomLeft, selfLeftAction_actionAssocIso]
    rw [DrinfeldCenter.halfBraiding_tensor]
    simp

/-- Moving past the unit and evaluating is evaluating. -/
theorem halfBraiding_unit_comp {Z : DrinfeldCenter C} (f : (forget C).obj Z ⟶ 𝟙_ C) :
    (halfBraiding Z (𝟙_ C)).hom ≫ 𝟙_ C ◁ f ≫ (ρ_ (𝟙_ C)).hom =
      (ρ_ ((forget C).obj Z)).hom ≫ f := by
  rw [show (halfBraiding Z (𝟙_ C)).hom = (ρ_ ((forget C).obj Z)).hom ≫
      (λ_ ((forget C).obj Z)).inv from HalfBraiding.β_tensorUnit_hom_eq (show Center C from Z).2,
    Category.assoc, ← leftUnitor_inv_naturality_assoc, ← unitors_equal, Iso.inv_hom_id,
    Category.comp_id]

/-- Restricting along a morphism of the centre restricts the evaluation. -/
theorem restrict_self {Z Z' : DrinfeldCenter C} (g : Z' ⟶ Z) (u : (forget C).obj Z ⟶ 𝟙_ C)
    (m : C) :
    (forget C).map g ▷ m ≫ (halfBraiding Z m).hom ≫ m ◁ u ≫ (ρ_ m).hom =
      (halfBraiding Z' m).hom ≫ m ◁ ((forget C).map g ≫ u) ≫ (ρ_ m).hom := by
  rw [DrinfeldCenter.halfBraiding_comm_assoc, MonoidalCategory.whiskerLeft_comp_assoc]

section Module

variable {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]

/-- Evaluating twice is a morphism of module endofunctors from the action of the product. -/
theorem isModuleTrace_twice {Z Z' : DrinfeldCenter C}
    {φ : ∀ m : M, (forget C).obj Z ⊙ₗ m ⟶ m} {φ' : ∀ m : M, (forget C).obj Z' ⊙ₗ m ⟶ m}
    (hφ : IsModuleTrace Z φ) (hφ' : IsModuleTrace Z' φ') :
    IsModuleTrace (Z ⊗ Z') fun m =>
      (αₗ ((forget C).obj Z) ((forget C).obj Z') m).hom ≫ (forget C).obj Z ⊴ₗ φ' m ≫ φ m := by
  refine ⟨fun m m' f => ?_, fun c m => ?_⟩
  · show ((forget C).obj Z ⊗ (forget C).obj Z') ⊴ₗ f ≫
        ((αₗ ((forget C).obj Z) ((forget C).obj Z') m').hom ≫
          (forget C).obj Z ⊴ₗ φ' m' ≫ φ m') =
      ((αₗ ((forget C).obj Z) ((forget C).obj Z') m).hom ≫
          (forget C).obj Z ⊴ₗ φ' m ≫ φ m) ≫ f
    rw [tensor_actionHomRight_assoc, Iso.inv_hom_id_assoc, ← actionHomRight_comp_assoc, hφ'.1,
      actionHomRight_comp_assoc, Category.assoc, Category.assoc, hφ.1]
  · show (αₗ ((forget C).obj Z) ((forget C).obj Z') (c ⊙ₗ m)).hom ≫
          (forget C).obj Z ⊴ₗ φ' (c ⊙ₗ m) ≫ φ (c ⊙ₗ m) =
        (αₗ ((forget C).obj Z ⊗ (forget C).obj Z') c m).inv ≫
          (halfBraiding (Z ⊗ Z') c).hom ⊵ₗ m ≫
            (αₗ c ((forget C).obj Z ⊗ (forget C).obj Z') m).hom ≫
              c ⊴ₗ ((αₗ ((forget C).obj Z) ((forget C).obj Z') m).hom ≫
                (forget C).obj Z ⊴ₗ φ' m ≫ φ m)
    have hex : (forget C).obj Z ⊴ₗ c ⊴ₗ φ' m ≫ (αₗ ((forget C).obj Z) c m).inv ≫
        (halfBraiding Z c).hom ⊵ₗ m ≫ (αₗ c ((forget C).obj Z) m).hom =
      (αₗ ((forget C).obj Z) c _).inv ≫ (halfBraiding Z c).hom ⊵ₗ _ ≫
        (αₗ c ((forget C).obj Z) _).hom ≫ c ⊴ₗ (forget C).obj Z ⊴ₗ φ' m := by
      have h1 : (forget C).obj Z ⊴ₗ c ⊴ₗ φ' m ≫ (αₗ ((forget C).obj Z) c m).inv =
          (αₗ ((forget C).obj Z) c _).inv ≫ ((forget C).obj Z ⊗ c) ⊴ₗ φ' m := by simp
      rw [reassoc_of% h1, action_exchange_assoc]
      simp
    rw [hφ'.2, hφ.2, DrinfeldCenter.halfBraiding_tensorObj]
    simp only [actionHomRight_comp, Category.assoc]
    rw [reassoc_of% hex]
    have hc : (αₗ ((forget C).obj Z) ((forget C).obj Z') (c ⊙ₗ m)).hom ≫
        (forget C).obj Z ⊴ₗ (αₗ ((forget C).obj Z') c m).inv =
        (αₗ ((forget C).obj Z ⊗ (forget C).obj Z') c m).inv ≫
          (α_ ((forget C).obj Z) ((forget C).obj Z') c).hom ⊵ₗ m ≫
            (αₗ ((forget C).obj Z) ((forget C).obj Z' ⊗ c) m).hom := by
      rw [← cancel_epi (αₗ ((forget C).obj Z ⊗ (forget C).obj Z') c m).hom,
        ← associator_actionHom_assoc]
      simp
    have hc' : (forget C).obj Z ⊴ₗ (αₗ c ((forget C).obj Z') m).hom ≫
        (αₗ ((forget C).obj Z) c ((forget C).obj Z' ⊙ₗ m)).inv ≫
          (αₗ ((forget C).obj Z ⊗ c) ((forget C).obj Z') m).inv =
        (αₗ ((forget C).obj Z) (c ⊗ (forget C).obj Z') m).inv ≫
          (α_ ((forget C).obj Z) c ((forget C).obj Z')).inv ⊵ₗ m := by
      rw [← cancel_epi (αₗ ((forget C).obj Z) (c ⊗ (forget C).obj Z') m).hom,
        ← cancel_epi ((α_ ((forget C).obj Z) c ((forget C).obj Z')).hom ⊵ₗ m),
        associator_actionHom_assoc]
      simp
    rw [reassoc_of% hc]
    simp [reassoc_of% hc']

variable {L L' : DrinfeldCenter C} [MonObj L] [MonObj L']

/-- **A full centre is `R (id)`**: morphisms of the centre into it correspond one to one to the
morphisms of module endofunctors from the action of their source to the identity, by restriction
of one of them. -/
theorem exists_bijective (h : IsFullCentre C M L) :
    ∃ (ev : ∀ m : M, (forget C).obj L ⊙ₗ m ⟶ m) (hev : IsModuleTrace L ev),
      ∀ Z : DrinfeldCenter C, Function.Bijective fun g : Z ⟶ L =>
        (⟨fun m => (forget C).map g ⊵ₗ m ≫ ev m, IsModuleTrace.comp hev g⟩ :
          {φ : ∀ m : M, (forget C).obj Z ⊙ₗ m ⟶ m // IsModuleTrace Z φ}) := by
  obtain ⟨ev, hev, huniv, -, -⟩ := h
  refine ⟨ev, hev, fun Z => ⟨fun g g' e => ?_, fun φ => ?_⟩⟩
  · have e' := congrArg Subtype.val e
    exact (huniv Z _ (IsModuleTrace.comp hev g)).unique (fun _ => rfl)
      fun m => (congrFun e' m).symm
  · obtain ⟨g, hg, -⟩ := huniv Z φ.1 φ.2
    exact ⟨g, Subtype.ext (funext hg)⟩

end Module

/-- **The full centre of a category over itself is `I(1)`**, as in the source's Remark: an algebra
of the centre with a multiplicative unital morphism of the underlying category to the unit
through which every such morphism from an object of the centre factors by exactly one morphism
of the centre. -/
theorem isFullCentre_self_iff (L : DrinfeldCenter C) [MonObj L] :
    IsFullCentre C C L ↔ ∃ u : (forget C).obj L ⟶ 𝟙_ C,
      (∀ (Z : DrinfeldCenter C) (f : (forget C).obj Z ⟶ 𝟙_ C),
        ∃! g : Z ⟶ L, (forget C).map g ≫ u = f) ∧
      (Functor.LaxMonoidal.μ (forget C) L L ≫ (forget C).map μ[L]) ≫ u =
        (u ⊗ₘ u) ≫ (λ_ (𝟙_ C)).hom ∧
      (Functor.LaxMonoidal.ε (forget C) ≫ (forget C).map η[L]) ≫ u = 𝟙 _ := by
  have htwice : ∀ u : (forget C).obj L ⟶ 𝟙_ C,
      (ρ_ ((forget C).obj L ⊗ (forget C).obj L)).inv ≫ (α_ _ _ (𝟙_ C)).hom ≫
        (forget C).obj L ◁ ((ρ_ ((forget C).obj L)).hom ≫ u) ≫ (ρ_ _).hom ≫ u =
      (u ⊗ₘ u) ≫ (λ_ (𝟙_ C)).hom := fun u => by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, ← whiskerLeft_rightUnitor_inv_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, unitors_equal, tensorHom_def', Category.assoc, rightUnitor_naturality]
  constructor
  · rintro ⟨ev, hev, huniv, hmul, hone⟩
    obtain ⟨u, hu⟩ : ∃ u, u = (ρ_ ((forget C).obj L)).inv ≫ ev (𝟙_ C) := ⟨_, rfl⟩
    have he : ev (𝟙_ C) = (ρ_ ((forget C).obj L)).hom ≫ u := by
      rw [hu]; exact (Iso.hom_inv_id_assoc _ _).symm
    refine ⟨u, fun Z f => ?_, ?_, ?_⟩
    · obtain ⟨g, hg, huni⟩ := huniv Z _ (isModuleTrace_self f)
      refine ⟨g, ?_, fun g' hg' => huni g' fun m => ?_⟩
      · have h1 := hg (𝟙_ C)
        beta_reduce at h1
        rw [selfLeftAction_actionHomLeft, he, rightUnitor_naturality_assoc,
          halfBraiding_unit_comp] at h1
        exact (cancel_epi _).1 h1
      · rw [selfLeftAction_actionHomLeft, trace_self_eq hev m, ← hu, restrict_self, hg']
    · have h := hmul (𝟙_ C)
      simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
        selfLeftAction_actionAssocIso, he] at h
      rw [rightUnitor_naturality_assoc] at h
      rw [← cancel_epi (ρ_ ((forget C).obj L ⊗ (forget C).obj L)).hom, h,
        ← htwice u, Iso.hom_inv_id_assoc]
    · have h := hone (𝟙_ C)
      simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso, he] at h
      rw [rightUnitor_naturality_assoc, unitors_equal] at h
      exact (cancel_epi (ρ_ (𝟙_ C)).hom).1 (h.trans (Category.comp_id _).symm)
  · rintro ⟨u, huniv, hmul, hone⟩
    refine ⟨_, isModuleTrace_self u, fun Z φ hφ => ?_, fun m => ?_, fun m => ?_⟩
    · obtain ⟨g, hg, huni⟩ := huniv Z ((ρ_ ((forget C).obj Z)).inv ≫ φ (𝟙_ C))
      refine ⟨g, fun m => ?_, fun g' hg' => huni g' ?_⟩
      · rw [selfLeftAction_actionHomLeft, restrict_self, hg, ← trace_self_eq hφ]
      · have h1 := hg' (𝟙_ C)
        beta_reduce at h1
        rw [selfLeftAction_actionHomLeft, restrict_self, halfBraiding_unit_comp] at h1
        rw [← h1, Iso.inv_hom_id_assoc]
    · have hu := isModuleTrace_self (Z := L) u
      refine Eq.trans ?_ (trace_self_eq (isModuleTrace_twice hu hu) m).symm
      refine Eq.trans (trace_self_eq
        (IsModuleTrace.comp hu (Z' := L ⊗ L) (μ[L] : L ⊗ L ⟶ L)) m |> fun e =>
          (congrArg (· ⊵ₗ m ≫ _) (Category.id_comp _)).trans e) ?_
      refine congrArg (fun x => _ ≫ m ◁ x ≫ _) ?_
      simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
        selfLeftAction_actionAssocIso, halfBraiding_unit_comp]
      refine Eq.trans ?_ ((hmul).trans (htwice u).symm)
      rw [rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
      exact congrArg (· ≫ u) (Category.id_comp ((forget C).map μ[L])).symm
    · have hu := isModuleTrace_self (Z := L) u
      refine Eq.trans (trace_self_eq (IsModuleTrace.comp hu (Z' := 𝟙_ (DrinfeldCenter C)) η[L]) m
        |> fun e => (congrArg (· ⊵ₗ m ≫ _) (Category.id_comp _)).trans e) ?_
      simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso,
        halfBraiding_unit_comp]
      rw [rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
      rw [show (forget C).map η[L] ≫ u = 𝟙 _ from (congrArg (· ≫ u) (Category.id_comp ((forget C).map η[L]))).symm.trans hone]
      simp [DrinfeldCenter.halfBraiding_unit]

section Unique

variable {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M] {L L' : DrinfeldCenter C}
  [MonObj L] [MonObj L']

/-- **Two full centres are isomorphic algebras**, by the only isomorphism that respects the
evaluations. -/
theorem exists_iso (h : IsFullCentre C M L) (h' : IsFullCentre C M L') :
    ∃ f : L ≅ L', IsMonHom f.hom := by
  obtain ⟨ev, hev, hu, hmul, hone⟩ := h
  obtain ⟨ev', hev', hu', hmul', hone'⟩ := h'
  obtain ⟨f, hf, -⟩ := hu' L ev hev
  obtain ⟨g, hg, -⟩ := hu L' ev' hev'
  have h₁ : f ≫ g = 𝟙 L := (hu L ev hev).unique
    (fun m => by rw [Functor.map_comp, comp_actionHomLeft_assoc, hg, hf]) (fun m => by simp)
  have h₂ : g ≫ f = 𝟙 L' := (hu' L' ev' hev').unique
    (fun m => by rw [Functor.map_comp, comp_actionHomLeft_assoc, hf, hg]) (fun m => by simp)
  refine ⟨⟨f, g, h₁, h₂⟩, ⟨(hu' _ _ (IsModuleTrace.comp hev η[L])).unique (fun m => ?_)
    (fun m => ?_), (hu' _ _ (IsModuleTrace.comp hev μ[L])).unique (fun m => ?_) (fun m => ?_)⟩⟩
  · rw [Functor.map_comp, comp_actionHomLeft_assoc, hf]
  · exact ((congrArg (· ⊵ₗ m ≫ ev' m) (Category.id_comp ((forget C).map η[L'])).symm).trans
      (hone' m)).trans ((hone m).symm.trans
        (congrArg (· ⊵ₗ m ≫ ev m) (Category.id_comp ((forget C).map η[L]))))
  · rw [Functor.map_comp, comp_actionHomLeft_assoc, hf]
  · have e : ((forget C).map f ⊗ₘ (forget C).map f) ⊵ₗ m ≫
        (αₗ ((forget C).obj L') ((forget C).obj L') m).hom ≫
          (forget C).obj L' ⊴ₗ ev' m ≫ ev' m =
        (αₗ ((forget C).obj L) ((forget C).obj L) m).hom ≫ (forget C).obj L ⊴ₗ ev m ≫ ev m := by
      rw [← hf, tensorHom_def', comp_actionHomLeft_assoc]
      simp [action_exchange_assoc]
    rw [Functor.map_comp, comp_actionHomLeft_assoc]
    exact ((congrArg (_ ≫ ·) ((congrArg (· ⊵ₗ m ≫ ev' m) (Category.id_comp _).symm).trans
      (hmul' m))).trans e).trans
        ((hmul m).symm.trans (congrArg (· ⊵ₗ m ≫ ev m) (Category.id_comp _)))

/-- **A full centre is commutative.** -/
theorem isCommMonObj (h : IsFullCentre C M L) : IsCommMonObj L := by
  obtain ⟨ev, hev, hu, hmul, -⟩ := h
  refine ⟨(hu _ _ (IsModuleTrace.comp hev μ[L])).unique (fun m => ?_) (fun m => rfl)⟩
  have e : (halfBraiding L ((forget C).obj L)).hom ⊵ₗ m ≫
      (αₗ ((forget C).obj L) ((forget C).obj L) m).hom ≫ (forget C).obj L ⊴ₗ ev m ≫ ev m =
      (αₗ ((forget C).obj L) ((forget C).obj L) m).hom ≫ (forget C).obj L ⊴ₗ ev m ≫ ev m := by
    conv_rhs => rw [hev.1, hev.2]
    simp
  rw [Functor.map_comp, comp_actionHomLeft_assoc]
  exact ((congrArg (_ ≫ ·) ((congrArg (· ⊵ₗ m ≫ ev m) (Category.id_comp _).symm).trans
    (hmul m))).trans e).trans
      ((hmul m).symm.trans (congrArg (· ⊵ₗ m ≫ ev m) (Category.id_comp _)))

end Unique

end FullCentreSanity

namespace FullCentreSanity

open FullCentreWitness
attribute [local instance] FreeActSet.action

/-- A monoid `N`, with the swap, is a full centre of the free `N`-sets under the action of the
category of sets: a full centre that is not the unit. -/
theorem isFullCentre_freeActSet (N : Type) [CommMonoid N] :
    letI := setAlgebra N
    IsFullCentre (Type) (FreeActSet N) (setCentre N) := by
  let _ := setAlgebra N
  refine ⟨fun m p => (p.1, p.2), ⟨fun m m' f => ?_, fun c m => ?_⟩, fun Z φ hφ => ?_, fun m => ?_,
    fun m => ?_⟩
  · funext p
    exact Prod.ext (_root_.mul_comm _ _) rfl
  · funext p
    obtain ⟨z, u, x⟩ := p
    exact (Prod.ext ((_root_.one_mul (M := N) _).trans
      ((_root_.one_mul (M := N) _).trans (_root_.one_mul (M := N) _))).symm rfl)
  · let pt : FreeActSet N := ⟨PUnit⟩
    refine ⟨DrinfeldCenter.homMk (↾fun z => (φ pt (z, PUnit.unit)).1) (comm_of_sets _),
      fun m => ?_, fun g hg => (DrinfeldCenter.forget (Type)).map_injective
        (ConcreteCategory.hom_ext _ _ fun z => ?_)⟩
    · funext ⟨z, x⟩
      have h := congrFun (hφ.1 pt m fun _ => (1, x)) (z, PUnit.unit)
      change (1 * (φ m (z, x)).1, (φ m (z, x)).2) =
        ((φ pt (z, PUnit.unit)).1 * 1, x) at h
      rw [_root_.one_mul, _root_.mul_one] at h
      exact (congrArg (fun w => (w, x)) (_root_.one_mul _)).trans h.symm
    · have h := congrArg Prod.fst (congrFun (hg pt) (z, PUnit.unit))
      exact (_root_.one_mul (M := N) _).symm.trans h
  · funext p
    obtain ⟨⟨a, b⟩, x⟩ := p
    exact Prod.ext (congrArg (1 * ·) (_root_.mul_comm (G := N) a b)) rfl
  · funext p
    exact Prod.ext (_root_.one_mul (M := N) _) rfl

/-- A monoid is a full centre of the free sets over `N` only if it is `N`: the product of a full
centre is evaluating twice and every value is taken exactly once. -/
theorem nonempty_mulEquiv_of_isFullCentre (N : Type) [CommMonoid N] (X : Type) [Monoid X]
    (h : letI := setAlgebra X; IsFullCentre (Type) (FreeActSet N) (setCentre X)) :
    Nonempty (X ≃* N) := by
  let _ := setAlgebra X
  obtain ⟨ev, htr, huniv, hmul, -⟩ := h
  let pt : FreeActSet N := ⟨PUnit⟩
  let σ : X → N := fun x => (ev pt (x, PUnit.unit)).1
  have hev : ∀ (m : FreeActSet N) (z : X) (x : m.basis), ev m (z, x) = (σ z, x) := fun m z x => by
    have h := congrFun (htr.1 pt m fun _ => (1, x)) (z, PUnit.unit)
    exact Prod.ext (((_root_.one_mul (M := N) _).symm.trans (congrArg Prod.fst h)).trans
      (_root_.mul_one (M := N) _)) ((congrArg Prod.snd h :))
  have key : ∀ v : N, ∃! g : setCentre PUnit ⟶ setCentre X,
      σ ((DrinfeldCenter.forget (Type)).map g PUnit.unit) = v := fun v => by
    obtain ⟨g, hg, hu⟩ := huniv (setCentre PUnit) (fun m p => (v, p.2)) ⟨fun m m' f => funext
      fun p => Prod.ext (_root_.mul_comm _ _) rfl, fun c m => funext fun p => Prod.ext
        ((_root_.one_mul (M := N) _).trans ((_root_.one_mul (M := N) _).trans
          (_root_.one_mul (M := N) _))).symm rfl⟩
    refine ⟨g, (_root_.one_mul (M := N) _).symm.trans
      (congrArg Prod.fst (congrFun (hg pt) (PUnit.unit, PUnit.unit))), fun g' hg' => hu g'
        fun m => funext fun p => ?_⟩
    exact Prod.ext ((_root_.one_mul (M := N) _).trans
      ((congrArg Prod.fst (hev m _ p.2)).trans hg')) (congrArg Prod.snd (hev m _ p.2) :)
  refine ⟨MulEquiv.ofBijective (⟨σ, fun a b => ?_⟩ : X →ₙ* N) ⟨fun a b h => ?_, fun v => ?_⟩⟩
  · exact (((_root_.one_mul (M := N) _).symm.trans
      (congrArg Prod.fst (congrFun (hmul pt) ((a, b), PUnit.unit)))).trans
        (_root_.one_mul (M := N) (σ b * σ a))).trans (_root_.mul_comm _ _)
  · obtain ⟨g₀, -, hu⟩ := key (σ a)
    let c : X → (setCentre PUnit ⟶ setCentre X) := fun z =>
      DrinfeldCenter.homMk (↾fun _ : PUnit => z) (comm_of_sets _)
    exact congrArg (fun g : setCentre PUnit ⟶ setCentre X => (DrinfeldCenter.forget (Type)).map g PUnit.unit)
      ((hu (c a) rfl).trans (hu (c b) h.symm).symm)
  · obtain ⟨g, hg, -⟩ := key v
    exact ⟨_, hg⟩

/-- A point is no full centre of the free `ℤ/3`-sets, though all maps into it are unique. -/
theorem not_isFullCentre_point :
    letI := setAlgebra PUnit
    ¬ IsFullCentre (Type) (FreeActSet (Multiplicative (ZMod 3))) (setCentre PUnit) := fun h =>
  absurd (Fintype.card_congr (nonempty_mulEquiv_of_isFullCentre _ _ h).some.toEquiv) (by decide)

section PointedLines

variable {G : Type} {R : Type} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- **The unit is the full centre of graded lines when `1` is the only unit**, as over `𝔽₂`,
whatever the group: morphisms to the unit commute with all half-braidings. -/
theorem isFullCentre_pointed_unit [Subsingleton Rˣ] :
    IsFullCentre (Pointed b) (Pointed b) (𝟙_ (DrinfeldCenter (Pointed b))) := by
  have hone : ∀ (Z : DrinfeldCenter (Pointed b)) (v : Pointed b),
      Pointed.scalar (halfBraiding Z v).hom = 1 := fun Z v =>
    congrArg Units.val (Subsingleton.elim
      (⟨Pointed.scalar (halfBraiding Z v).hom, Pointed.scalar (halfBraiding Z v).inv,
        (Pointed.scalar_comp _ _).symm.trans (congrArg Pointed.scalar (halfBraiding Z v).hom_inv_id),
        (Pointed.scalar_comp _ _).symm.trans
          (congrArg Pointed.scalar (halfBraiding Z v).inv_hom_id)⟩ : Rˣ) 1)
  refine (isFullCentre_self_iff _).2 ⟨𝟙 _, fun Z f => ?_, ?_, ?_⟩
  · exact ⟨DrinfeldCenter.homMk f fun v => Pointed.hom_ext (by
      show Pointed.scalar f * Pointed.scalar (halfBraiding _ v).hom =
        Pointed.scalar (halfBraiding Z v).hom * Pointed.scalar f
      rw [hone, hone, _root_.mul_one, _root_.one_mul]), Category.comp_id f,
      fun g hg => (DrinfeldCenter.forget (Pointed b)).map_injective
        ((Category.comp_id _).symm.trans hg)⟩
  · apply Pointed.hom_ext
    show (1 : R) * 1 * 1 = 1 * 1 * 1
    simp
  · apply Pointed.hom_ext
    show (1 : R) * 1 * 1 = 1
    simp

/-- Over a domain, graded lines with a nontrivial character have no full centre over themselves:
two half-braidings of the unit line would both map onto it. -/
theorem not_isFullCentre_pointed [IsDomain R] (χ : G → Rˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v)
    (g : G) (hg : χ g ≠ 1) (L : DrinfeldCenter (Pointed b)) [MonObj L] :
    ¬ IsFullCentre (Pointed b) (Pointed b) L := fun h => by
  obtain ⟨u, hu, -, -⟩ := (isFullCentre_self_iff L).1 h
  have key : ∀ ψ : G → Rˣ, (∀ u v, ψ (u + v) = ψ u * ψ v) →
      Pointed.scalar (halfBraiding L ⟨g⟩).hom = ψ g := fun ψ hψ => by
    obtain ⟨Z, hZ, hβ⟩ :=
      DrinfeldCenterSanity.exists_forget_obj_eq_and_scalar_halfBraiding (b := b) 0 ψ hψ
    obtain ⟨f, hf, -⟩ := hu Z (Pointed.ofScalar 1 (congrArg Pointed.deg hZ))
    by_contra hne
    have h0 := DrinfeldCenterSanity.scalar_forget_map_eq_zero f ⟨g⟩
      (by rw [hβ]; exact Ne.symm hne)
    have h1 := congrArg Pointed.scalar hf
    rw [Pointed.scalar_comp, h0, zero_mul, Pointed.scalar_ofScalar] at h1
    exact zero_ne_one h1
  exact hg (Units.ext ((key χ hχ).symm.trans (key (fun _ => 1) fun _ _ => (_root_.one_mul (1 : Rˣ)).symm)))

end PointedLines

section Linear

open ModFunctor (toCenter)

universe w

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] {M : Type u₂} [Category.{v₂} M]
  [Preadditive M] [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M]
  [∀ X : C, Limits.PreservesFiniteColimits (actionLeft M X)]

/-- **A full centre is the value at the identity of the right adjoint of the central action**:
any right adjoint of the functor from the centre to the module endofunctors sends the identity to
an object isomorphic to the full centre. -/
theorem nonempty_iso_rightAdjoint {L : DrinfeldCenter C} [MonObj L] (h : IsFullCentre C M L)
    {R : (ModuleEnd k C M)ᴹᵒᵖ ⥤ DrinfeldCenter C} (adj : KongZheng.centreAct k C M ⊣ R) :
    Nonempty (L ≅ R.obj (𝟙_ (ModuleEnd k C M)ᴹᵒᵖ)) := by
  obtain ⟨e, he⟩ := (isFullCentre_iff_exists_isCounit k L).1 h
  let e' : (KongZheng.centreAct k C M).obj L ⟶ 𝟙_ (ModuleEnd k C M)ᴹᵒᵖ := e.mop
  have hb : ∀ Z : DrinfeldCenter C,
      Function.Bijective fun g : Z ⟶ L => (KongZheng.centreAct k C M).map g ≫ e' := fun Z =>
    (Function.bijective_iff_has_inverse.2
      ⟨Quiver.Hom.unmop, fun _ => rfl, fun _ => rfl⟩).comp (he.bijective Z)
  obtain ⟨g, hg⟩ := (hb (R.obj (𝟙_ (ModuleEnd k C M)ᴹᵒᵖ))).2 (adj.counit.app _)
  have hh : (KongZheng.centreAct k C M).map (adj.homEquiv _ _ e') ≫ adj.counit.app _ = e' := by
    exact (adj.homEquiv_counit _ _ _).symm.trans ((adj.homEquiv _ _).symm_apply_apply e')
  refine ⟨⟨adj.homEquiv _ _ e', g, (hb L).1 ?_, (adj.homEquiv _ _).symm.injective ?_⟩⟩
  · beta_reduce at hg ⊢
    rw [Functor.map_comp, Category.assoc, hg, hh, CategoryTheory.Functor.map_id, Category.id_comp]
  · beta_reduce at hg
    rw [adj.homEquiv_counit, adj.homEquiv_counit, Functor.map_comp, Category.assoc, hh, hg, CategoryTheory.Functor.map_id,
      Category.id_comp]

end Linear

section Fusion

universe w

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]

/-- **Every fusion category has a full centre over itself**, connected étale of the dimension
of the category. -/
theorem exists_isFullCentre_regular (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] :
    ∃ (L : DrinfeldCenter C) (_ : MonObj L),
      IsFullCentre C C L ∧ IsCondensable k L ∧ FPdim L = FPdimCat k C := by
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have := preservesFiniteColimits_actionLeft (C := C) (M := C)
  obtain ⟨L, hL, e, he, h1, h2⟩ := FullCentre.exists_isCounit_condensable k C C
    (CategoryTheory.isIndecomposableModuleCategory_regular k)
  exact ⟨L, hL, (isFullCentre_iff_exists_isCounit k L).2 ⟨e, he⟩, h1, h2⟩

/-- Vector spaces have a full centre over themselves, of dimension that of the category. -/
theorem exists_isFullCentre_vec (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    haveI : IsFusion k (FGModuleCat.{0} k) := fgModuleCat_isFusion
    ∃ (L : DrinfeldCenter (FGModuleCat.{0} k)) (_ : MonObj L),
      IsFullCentre (FGModuleCat.{0} k) (FGModuleCat.{0} k) L ∧ IsCondensable k L ∧
        FPdim L = FPdimCat k (FGModuleCat.{0} k) :=
  haveI : IsFusion k (FGModuleCat.{0} k) := fgModuleCat_isFusion
  exists_isFullCentre_regular k (FGModuleCat.{0} k)

end Fusion

end FullCentreSanity

end TensorCat
