import Canon.Other.Proofs.Category.RestrictedAction
import Canon.Other.Proofs.Lemmas.Category.Linear.LeftLinearOfIso
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Functors linear along compatible restrictions of right actions

Let a monoidal category `A` map to the two monoidal categories of a square that commutes up to a
monoidal isomorphism. A functor linear over the other side of the square, between modules of its
two ends, is linear over `A` for the restricted actions, in either direction, and so are
comparisons of two such functors.

## Main definitions

* `BraidedDualizability.BrTensModel.rightLinearAlong`,
  `BraidedDualizability.BrTensModel.rightLinearBack`: the two directions.

## Main results

* `BraidedDualizability.BrTensModel.rightLinearAlong_unit`,
  `BraidedDualizability.BrTensModel.rightLinearAlong_counit`: comparisons stay linear.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open MonoidalRightAction MonoidalRightActionStruct
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxRightLinear Functor.OplaxRightLinear
open Canon

namespace BraidedDualizability.BrTensModel

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {C' : Type u₂} [Category.{v₂} C'] [MonoidalCategory C']
  {C : Type u₃} [Category.{v₃} C] [MonoidalCategory C]
  {M' : Type u₄} [Category.{v₄} M'] [MonoidalRightAction C' M']
  {M : Type u₅} [Category.{v₅} M] [MonoidalRightAction C M]
  {J : A ⥤ C'} [J.Monoidal] {K : C' ⥤ C} [K.Monoidal] {L : A ⥤ C} [L.Monoidal]
  (θ : J ⋙ K ≅ L) [NatTrans.IsMonoidal θ.hom]

/-- A monoidal isomorphism respects the inverted tensor constraints. -/
theorem hom_app_δ (a b : A) :
    θ.hom.app (a ⊗ b) ≫ δ L a b =
      K.map (δ J a b) ≫ δ K _ _ ≫ (θ.hom.app a ⊗ₘ θ.hom.app b) := by
  have h : δ (J ⋙ K) a b ≫ (θ.hom.app a ⊗ₘ θ.hom.app b) = θ.hom.app (a ⊗ b) ≫ δ L a b := by
    rw [← cancel_epi (μ (J ⋙ K) a b), Functor.Monoidal.μ_δ_assoc, ← Category.assoc (μ _ a b),
      NatTrans.IsMonoidal.tensor, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  rw [← h, Functor.OplaxMonoidal.comp_δ, Category.assoc]

/-- A monoidal isomorphism respects the inverted unit constraints. -/
theorem hom_app_η : θ.hom.app (𝟙_ A) ≫ η L = K.map (η J) ≫ η K := by
  have h : η (J ⋙ K) = θ.hom.app (𝟙_ A) ≫ η L := by
    rw [← cancel_epi (ε (J ⋙ K)), Functor.Monoidal.ε_η, ← Category.assoc,
      NatTrans.IsMonoidal.unit, Functor.Monoidal.ε_η]
  rw [← h, Functor.OplaxMonoidal.comp_η]

/-- The inverse respects the inverted tensor constraints. -/
theorem inv_app_δ (a b : A) :
    θ.inv.app (a ⊗ b) ≫ K.map (δ J a b) ≫ δ K _ _ = δ L a b ≫ (θ.inv.app a ⊗ₘ θ.inv.app b) := by
  rw [← cancel_epi (θ.hom.app (a ⊗ b)), reassoc_of% (hom_app_δ θ a b), Iso.hom_inv_id_app_assoc,
    tensorHom_comp_tensorHom, Iso.hom_inv_id_app, Iso.hom_inv_id_app]
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (id_tensorHom_id _ _)).trans (Category.comp_id _)).symm

/-- The inverse respects the inverted unit constraints. -/
theorem inv_app_η : θ.inv.app (𝟙_ A) ≫ K.map (η J) ≫ η K = η L := by
  rw [← hom_app_η θ, Iso.inv_hom_id_app_assoc]

/-- An equality of composites, followed by a morphism. -/
theorem comp_eq_comp {W : Type*} [Category W] {a b b' c d : W} {f : a ⟶ b} {g : b ⟶ c}
    {f' : a ⟶ b'} {g' : b' ⟶ c} (e : f ≫ g = f' ≫ g') (t : c ⟶ d) :
    f ≫ g ≫ t = f' ≫ g' ≫ t := by
  rw [reassoc_of% e]

/-- An equality with a composite of three, followed by a morphism. -/
theorem three_comp {W : Type*} [Category W] {a b c d e : W} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    {f' : a ⟶ d} (w : f ≫ g ≫ h = f') (t : d ⟶ e) : f ≫ g ≫ h ≫ t = f' ≫ t := by
  rw [← w, Category.assoc, Category.assoc]

/-- An equality with three composites, followed by a morphism. -/
theorem comp_eq_three {W : Type*} [Category W] {a b b' c' c d : W} {f : a ⟶ b} {g : b ⟶ c}
    {f' : a ⟶ b'} {g' : b' ⟶ c'} {h' : c' ⟶ c} (e : f ≫ g = f' ≫ g' ≫ h') (t : c ⟶ d) :
    f ≫ g ≫ t = f' ≫ g' ≫ h' ≫ t := by
  rw [reassoc_of% e]

omit [MonoidalRightAction C' M'] in
/-- Acting by a tensor product of morphisms is acting by one and then by the other. -/
theorem actionHomRight_tensor (x : M) {c c' d d' : C} (f : c ⟶ c') (g : d ⟶ d') :
    x ⊴ᵣ (f ⊗ₘ g) ≫ (αᵣ x c' d').hom =
      (αᵣ x c d).hom ≫ (x ⊴ᵣ f) ⊵ᵣ d ≫ (x ⊙ᵣ c') ⊴ᵣ g := by
  rw [← MonoidalRightAction.id_actionHom, MonoidalRightAction.actionAssocIso_hom_naturality,
    MonoidalRightAction.id_actionHom, MonoidalRightAction.actionHom_def]

section Along

variable (F : M' ⥤ M)

/-- A functor linear over `C'` for the action restricted along `K` is linear over `A`. -/
@[instance_reducible]
def rightLinearAlong (hF : letI := restrictRightAction K M; F.RightLinear C') :
    letI := restrictRightAction J M'
    letI := restrictRightAction L M
    F.RightLinear A :=
  letI := restrictRightAction K M
  letI := hF
  letI := restrictRightAction J M'
  letI := restrictRightAction L M
  rightLinearOfIso
    (fun m a ↦ ((MonoidalRightAction.actionLeft C (F.obj m)).mapIso (θ.app a)).symm ≪≫
      Functor.RightLinear.μᵣIso F m (J.obj a))
    (fun m {a a'} f ↦ by
      change F.obj m ⊴ᵣ L.map f ≫ F.obj m ⊴ᵣ θ.inv.app a' ≫ μᵣ F m (J.obj a') =
        (F.obj m ⊴ᵣ θ.inv.app a ≫ μᵣ F m (J.obj a)) ≫ F.map (m ⊴ᵣ J.map f)
      rw [← MonoidalRightAction.actionHomRight_comp_assoc, θ.inv.naturality,
        MonoidalRightAction.actionHomRight_comp_assoc, Category.assoc,
        ← μᵣ_naturality_right F m (J.map f)]
      rfl)
    (fun {m m'} f a ↦ by
      change F.map f ⊵ᵣ L.obj a ≫ F.obj m' ⊴ᵣ θ.inv.app a ≫ μᵣ F m' (J.obj a) =
        (F.obj m ⊴ᵣ θ.inv.app a ≫ μᵣ F m (J.obj a)) ≫ F.map (f ⊵ᵣ J.obj a)
      rw [Category.assoc, ← μᵣ_naturality_left F f (J.obj a)]
      exact (MonoidalRightAction.action_exchange_assoc _ _ _).symm.trans rfl)
    (fun m a b ↦ by
      change (F.obj m ⊴ᵣ θ.inv.app (a ⊗ b) ≫ μᵣ F m (J.obj (a ⊗ b))) ≫
          F.map (m ⊴ᵣ δ J a b ≫ (αᵣ m (J.obj a) (J.obj b)).hom) =
        (F.obj m ⊴ᵣ δ L a b ≫ (αᵣ (F.obj m) (L.obj a) (L.obj b)).hom) ≫
          (F.obj m ⊴ᵣ θ.inv.app a ≫ μᵣ F m (J.obj a)) ⊵ᵣ L.obj b ≫
            F.obj (m ⊙ᵣ J.obj a) ⊴ᵣ θ.inv.app b ≫ μᵣ F (m ⊙ᵣ J.obj a) (J.obj b)
      rw [F.map_comp, Category.assoc, ← reassoc_of% (μᵣ_naturality_right F m (δ J a b)),
        μᵣ_associativity]
      change F.obj m ⊴ᵣ θ.inv.app (a ⊗ b) ≫ F.obj m ⊴ᵣ K.map (δ J a b) ≫
          (F.obj m ⊴ᵣ δ K (J.obj a) (J.obj b) ≫
              (αᵣ (F.obj m) (K.obj (J.obj a)) (K.obj (J.obj b))).hom) ≫
            μᵣ F m (J.obj a) ⊵ᵣ K.obj (J.obj b) ≫ μᵣ F (m ⊙ᵣ J.obj a) (J.obj b) = _
      simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft]
      rw [← MonoidalRightAction.actionHomRight_comp_assoc,
        ← MonoidalRightAction.actionHomRight_comp_assoc, Category.assoc, inv_app_δ,
        MonoidalRightAction.actionHomRight_comp_assoc]
      refine congrArg (_ ≫ ·) ?_
      rw [reassoc_of% (actionHomRight_tensor (F.obj m) (θ.inv.app a) (θ.inv.app b))]
      refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
      exact (MonoidalRightAction.action_exchange_assoc _ _ _))
    (fun m ↦ by
      change F.obj m ⊴ᵣ η L ≫ (ρᵣ (F.obj m)).hom =
        (F.obj m ⊴ᵣ θ.inv.app (𝟙_ A) ≫ μᵣ F m (J.obj (𝟙_ A))) ≫
          F.map (m ⊴ᵣ η J ≫ (ρᵣ m).hom)
      rw [F.map_comp, Category.assoc, ← reassoc_of% (μᵣ_naturality_right F m (η J)),
        ← μᵣ_unitality]
      change _ = F.obj m ⊴ᵣ θ.inv.app (𝟙_ A) ≫ F.obj m ⊴ᵣ K.map (η J) ≫
        F.obj m ⊴ᵣ η K ≫ (ρᵣ (F.obj m)).hom
      rw [← MonoidalRightAction.actionHomRight_comp_assoc,
        ← MonoidalRightAction.actionHomRight_comp_assoc, Category.assoc, inv_app_η])

variable (G : M ⥤ M')

/-- A functor back, linear over `C'` from the action restricted along `K`, is linear over
`A`. -/
@[instance_reducible]
def rightLinearBack (hG : letI := restrictRightAction K M; G.RightLinear C') :
    letI := restrictRightAction L M
    letI := restrictRightAction J M'
    G.RightLinear A :=
  letI := restrictRightAction K M
  letI := hG
  letI := restrictRightAction J M'
  letI := restrictRightAction L M
  rightLinearOfIso
    (fun x a ↦ Functor.RightLinear.μᵣIso G x (J.obj a) ≪≫
      G.mapIso ((MonoidalRightAction.actionLeft C x).mapIso (θ.app a)))
    (fun x {a a'} f ↦ by
      change G.obj x ⊴ᵣ J.map f ≫ μᵣ G x (J.obj a') ≫
          G.map (actionHomRight (C := C) x (θ.hom.app a')) =
        (μᵣ G x (J.obj a) ≫ G.map (actionHomRight (C := C) x (θ.hom.app a))) ≫
          G.map (actionHomRight (C := C) x (L.map f))
      rw [μᵣ_naturality_right_assoc, Category.assoc, ← G.map_comp, ← G.map_comp]
      change μᵣ G x (J.obj a) ≫ G.map (actionHomRight (C := C) x (K.map (J.map f)) ≫
        actionHomRight (C := C) x (θ.hom.app a')) = _
      rw [← MonoidalRightAction.actionHomRight_comp, ← MonoidalRightAction.actionHomRight_comp]
      exact congrArg (fun t ↦ μᵣ G x (J.obj a) ≫ G.map (actionHomRight (C := C) x t))
        (θ.hom.naturality f))
    (fun {x x'} f a ↦ by
      change G.map f ⊵ᵣ J.obj a ≫ μᵣ G x' (J.obj a) ≫
          G.map (actionHomRight (C := C) x' (θ.hom.app a)) =
        (μᵣ G x (J.obj a) ≫ G.map (actionHomRight (C := C) x (θ.hom.app a))) ≫
          G.map (actionHomLeft (C := C) f (L.obj a))
      rw [μᵣ_naturality_left_assoc, Category.assoc, ← G.map_comp, ← G.map_comp]
      exact congrArg (fun t ↦ _ ≫ G.map t)
        (MonoidalRightAction.action_exchange (C := C) f (θ.hom.app a)).symm)
    (fun x a b ↦ by
      change (μᵣ G x (J.obj (a ⊗ b)) ≫ G.map (actionHomRight (C := C) x (θ.hom.app (a ⊗ b)))) ≫
          G.map (actionHomRight (C := C) x (δ L a b) ≫
            (actionAssocIso (C := C) x (L.obj a) (L.obj b)).hom) =
        (G.obj x ⊴ᵣ δ J a b ≫ (αᵣ (G.obj x) (J.obj a) (J.obj b)).hom) ≫
          (μᵣ G x (J.obj a) ≫ G.map (actionHomRight (C := C) x (θ.hom.app a))) ⊵ᵣ J.obj b ≫
            μᵣ G (actionObj (C := C) x (L.obj a)) (J.obj b) ≫ G.map (actionHomRight (C := C)
                (actionObj (C := C) x (L.obj a)) (θ.hom.app b))
      simp only [Category.assoc, ← G.map_comp, MonoidalRightAction.comp_actionHomLeft,
        μᵣ_naturality_left_assoc]
      rw [← MonoidalRightAction.actionHomRight_comp_assoc, hom_app_δ,
        MonoidalRightAction.actionHomRight_comp_assoc, G.map_comp,
        MonoidalRightAction.actionHomRight_comp_assoc]
      refine (comp_eq_comp (μᵣ_naturality_right G x (δ J a b)) _).symm.trans
        (congrArg (_ ≫ ·) ?_)
      rw [actionHomRight_tensor, ← Category.assoc (x ⊴ᵣ δ K _ _), G.map_comp]
      exact comp_eq_three (μᵣ_associativity G x (J.obj a) (J.obj b)) _)
    (fun x ↦ by
      change G.obj x ⊴ᵣ η J ≫ (ρᵣ (G.obj x)).hom =
        (μᵣ G x (J.obj (𝟙_ A)) ≫ G.map (actionHomRight (C := C) x (θ.hom.app (𝟙_ A)))) ≫
          G.map (actionHomRight (C := C) x (η L) ≫ (ρᵣ[C] x).hom)
      rw [Category.assoc, ← G.map_comp, ← MonoidalRightAction.actionHomRight_comp_assoc,
        hom_app_η, MonoidalRightAction.actionHomRight_comp_assoc, G.map_comp, μᵣ_unitality]
      exact comp_eq_comp (μᵣ_naturality_right G x (η J)) _)

variable (hF : letI := restrictRightAction K M; F.RightLinear C')
  (hG : letI := restrictRightAction K M; G.RightLinear C')

/-- A linear comparison of a composite with the identity stays linear. -/
theorem rightLinearAlong_unit (τ : F ⋙ G ≅ 𝟭 M')
    (hτ : letI := restrictRightAction K M; letI := hF; letI := hG
      ∀ m (c : C'), μᵣ G (F.obj m) c ≫ G.map (μᵣ F m c) ≫ τ.hom.app (m ⊙ᵣ c) =
        τ.hom.app m ⊵ᵣ c) :
    letI := restrictRightAction J M'
    letI := restrictRightAction L M
    letI := rightLinearAlong θ F hF
    letI := rightLinearBack θ G hG
    ∀ m (a : A), μᵣ G (F.obj m) a ≫ G.map (μᵣ F m a) ≫ τ.hom.app (m ⊙ᵣ a) =
      τ.hom.app m ⊵ᵣ a := by
  let _ := restrictRightAction K M
  let _ := hF
  let _ := hG
  intro m a
  change (μᵣ G (F.obj m) (J.obj a) ≫ G.map (actionHomRight (C := C) (F.obj m) (θ.hom.app a))) ≫
      G.map (actionHomRight (C := C) (F.obj m) (θ.inv.app a) ≫ μᵣ F m (J.obj a)) ≫
        τ.hom.app (m ⊙ᵣ J.obj a) =
    τ.hom.app m ⊵ᵣ J.obj a
  rw [← hτ m (J.obj a), Category.assoc, ← G.map_comp_assoc,
    ← MonoidalRightAction.actionHomRight_comp_assoc, Iso.hom_inv_id_app,
    show actionHomRight (C := C) (F.obj m) (𝟙 ((J ⋙ K).obj a)) = 𝟙 _
      from MonoidalRightAction.actionHomRight_id _ _]
  exact congrArg (fun t ↦ μᵣ G (F.obj m) (J.obj a) ≫ G.map t ≫ _) (Category.id_comp _)

/-- A linear comparison of the other composite with the identity stays linear. -/
theorem rightLinearAlong_counit (τ : G ⋙ F ≅ 𝟭 M)
    (hτ : letI := restrictRightAction K M; letI := hF; letI := hG
      ∀ x (c : C'), μᵣ F (G.obj x) c ≫ F.map (μᵣ G x c) ≫ τ.hom.app (x ⊙ᵣ c) =
        τ.hom.app x ⊵ᵣ c) :
    letI := restrictRightAction J M'
    letI := restrictRightAction L M
    letI := rightLinearAlong θ F hF
    letI := rightLinearBack θ G hG
    ∀ x (a : A), μᵣ F (G.obj x) a ≫ F.map (μᵣ G x a) ≫ τ.hom.app (x ⊙ᵣ a) =
      τ.hom.app x ⊵ᵣ a := by
  let _ := restrictRightAction K M
  let _ := hF
  let _ := hG
  intro x a
  change (actionHomRight (C := C) (F.obj (G.obj x)) (θ.inv.app a) ≫ μᵣ F (G.obj x) (J.obj a)) ≫
      F.map (μᵣ G x (J.obj a) ≫ G.map (actionHomRight (C := C) x (θ.hom.app a))) ≫
        τ.hom.app (actionObj (C := C) x (L.obj a)) =
    actionHomLeft (C := C) (τ.hom.app x) (L.obj a)
  have n := τ.hom.naturality (actionHomRight (C := C) x (θ.hom.app a))
  simp only [Functor.comp_map, Functor.id_map, Functor.id_obj] at n
  rw [F.map_comp, Category.assoc, Category.assoc, n]
  refine (congrArg (_ ≫ ·) (three_comp (hτ x (J.obj a)) _)).trans ?_
  change actionHomRight (C := C) (F.obj (G.obj x)) (θ.inv.app a) ≫
    actionHomLeft (C := C) (τ.hom.app x) (K.obj (J.obj a)) ≫
      actionHomRight (C := C) x (θ.hom.app a) = _
  rw [show actionHomLeft (C := C) (τ.hom.app x) (K.obj (J.obj a)) ≫
      actionHomRight (C := C) x (θ.hom.app a) =
      actionHomRight (C := C) (F.obj (G.obj x)) (θ.hom.app a) ≫
        actionHomLeft (C := C) (τ.hom.app x) (L.obj a) from
      (MonoidalRightAction.action_exchange (C := C) (τ.hom.app x) (θ.hom.app a)).symm,
    ← MonoidalRightAction.actionHomRight_comp_assoc,
    Iso.inv_hom_id_app, MonoidalRightAction.actionHomRight_id, Category.id_comp]

end Along

end BraidedDualizability.BrTensModel

end
