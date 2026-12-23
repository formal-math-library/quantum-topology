import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.CentreTranslation

/-!
# Translations along an invertible bimodule and their morphisms

Let `M` from `C` to `D` and `N` from `D` to `C` compose in both orders to the regular bimodules.
A natural family of morphisms between two right translations of `M`, linear for the left action,
is the action of exactly one morphism of `D`. So morphisms of the centre of `C` determine morphisms
of translating objects. Translations of a tensor product and of the unit are given by the tensor
product and the unit, and each translation passes every right translation.

* `BraidedDualizability.BrTensModel.Duals.exists_actionHom`, `actionHom_ext`, `isIso_of_action`:
  morphisms of `D` through their actions on `M`.
* `BraidedDualizability.BrTensModel.Duals.exists_carries`: morphisms of translating objects.
* `BraidedDualizability.BrTensModel.Duals.tensorTranslation`, `unitTranslation`, `crossFamily`.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.BrTensModel.Duals

open Canon BraidedDualizability.Objects

universe w v u

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  Canon.BimoduleCategory.regular

variable {k : Type w} [CommRing k] {C D : Canon.TensorCat.{w, v, u} k}
  {M : TensorCatBimodule C D} {N : TensorCatBimodule D C}
  {T₁ : BimoduleBalancedFunctor k C.carrier D.carrier C.carrier M.carrier N.carrier C.carrier}
  {T₂ : BimoduleBalancedFunctor k D.carrier C.carrier D.carrier N.carrier M.carrier D.carrier}
  (hT₁ : T₁.toBalancedFunctor.IsBalancedDeligneKellyProduct)
  (hT₂ : T₂.toBalancedFunctor.IsBalancedDeligneKellyProduct)

include hT₂ in
/-- Morphisms of `D` with the same action on `M` are equal. -/
theorem actionHom_ext {d d' : D.carrier} {g g' : d ⟶ d'}
    (h : ∀ m : M.carrier, m ⊴ᵣ g = m ⊴ᵣ g') : g = g' := by
  refine (BimoduleBalancedFunctor.Represents.actionHomRight (T := T₂) g).unique hT₂ ?_
  rw [show (fun m : M.carrier => m ⊴ᵣ g) = fun m => m ⊴ᵣ g' from funext h]
  exact .actionHomRight g'

include hT₁ hT₂

/-- A natural family of morphisms of translations that respects the left action is the action of a
morphism. -/
theorem exists_actionHom {d d' : D.carrier} (θ : ∀ m : M.carrier, m ⊙ᵣ d ⟶ m ⊙ᵣ d')
    (hn : ∀ {m m' : M.carrier} (f : m ⟶ m'), f ⊵ᵣ d ≫ θ m' = θ m ≫ f ⊵ᵣ d')
    (hl : ∀ (c : C.carrier) (m : M.carrier),
      θ (c ⊙ₗ m) ≫ (BimoduleCategory.middle k c m d').hom =
        (BimoduleCategory.middle k c m d).hom ≫ c ⊴ₗ θ m) :
    ∃ g : d ⟶ d', ∀ m, θ m = m ⊴ᵣ g := by
  obtain ⟨g, hg⟩ := BimoduleBalancedFunctor.exists_represents hT₂ θ hn hl
  exact ⟨g, fun m => eq_of_whisker hT₁ hT₂ fun n => (cancel_epi (T₂.rightIso n m d).hom).1
    ((hg n m).symm.trans (BimoduleBalancedFunctor.Represents.actionHomRight g n m))⟩

/-- A natural family of isomorphisms of translations that respects the left action is the action
of an isomorphism. -/
theorem exists_actionIso {d d' : D.carrier} (θ : ∀ m : M.carrier, m ⊙ᵣ d ≅ m ⊙ᵣ d')
    (hn : ∀ {m m' : M.carrier} (f : m ⟶ m'), f ⊵ᵣ d ≫ (θ m').hom = (θ m).hom ≫ f ⊵ᵣ d')
    (hl : ∀ (c : C.carrier) (m : M.carrier),
      (θ (c ⊙ₗ m)).hom ≫ (BimoduleCategory.middle k c m d').hom =
        (BimoduleCategory.middle k c m d).hom ≫ c ⊴ₗ (θ m).hom) :
    ∃ g : d ≅ d', ∀ m, (θ m).hom = m ⊴ᵣ g.hom := by
  obtain ⟨g, hg⟩ := exists_actionHom hT₁ hT₂ (fun m => (θ m).hom) hn hl
  obtain ⟨g', hg'⟩ := exists_actionHom hT₁ hT₂ (fun m => (θ m).inv)
    (fun {m m'} f => by rw [← cancel_epi (θ m).hom, ← reassoc_of% hn f]; simp)
    (fun c m => by
      rw [← cancel_epi (θ (c ⊙ₗ m)).hom, Iso.hom_inv_id_assoc, reassoc_of% hl c m,
        ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
        MonoidalLeftAction.actionHomRight_id, Category.comp_id])
  refine ⟨⟨g, g', actionHom_ext hT₂ (M := M) fun m => ?_,
    actionHom_ext hT₂ (M := M) fun m => ?_⟩, hg⟩ <;>
  simp [← hg, ← hg']

/-- A morphism of `D` whose action on `M` is invertible is an isomorphism. -/
theorem isIso_of_action {d d' : D.carrier} (g : d ⟶ d')
    (h : ∀ m : M.carrier, IsIso (m ⊴ᵣ g)) : IsIso g := by
  obtain ⟨e, he⟩ := exists_actionIso hT₁ hT₂ (fun m => @asIso _ _ _ _ (m ⊴ᵣ g) (h m))
    (fun {m m'} f => (MonoidalRightAction.action_exchange f g).symm)
    (fun c m => BimoduleCategory.middle_naturality_right c m g)
  rw [show g = e.hom from actionHom_ext hT₂ (M := M) fun m => he m]
  infer_instance

/-- A morphism of translating objects matching a morphism of the centre. -/
def Carries {W W' : DrinfeldCenter C.carrier} (t : Translation M W) (t' : Translation M W')
    (f : W.1 ⟶ W'.1) (g : t.obj ⟶ t'.obj) : Prop :=
  ∀ m : M.carrier, (t.iso m).hom ≫ m ⊴ᵣ g = f ⊵ₗ m ≫ (t'.iso m).hom

section Translations

omit hT₁ hT₂

variable {W W' W'' : DrinfeldCenter C.carrier} {t : Translation M W} {t' : Translation M W'}
  {t'' : Translation M W''}

/-- An identity carries an identity. -/
theorem Carries.id (t : Translation M W) : Carries t t (𝟙 W.1) (𝟙 t.obj) := fun m => by simp

/-- Carried morphisms compose. -/
theorem Carries.comp {f : W.1 ⟶ W'.1} {g : t.obj ⟶ t'.obj} (h : Carries t t' f g)
    {f' : W'.1 ⟶ W''.1} {g' : t'.obj ⟶ t''.obj} (h' : Carries t' t'' f' g') :
    Carries t t'' (f ≫ f') (g ≫ g') := fun m => by
  simp [reassoc_of% h m, h' m]

/-- The inverse comparison of a translation is natural. -/
theorem Translation.inv_naturality (t : Translation M W) {m m' : M.carrier} (f : m ⟶ m') :
    f ⊵ᵣ t.obj ≫ (t.iso m').inv = (t.iso m).inv ≫ W.1 ⊴ₗ f := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (t.naturality f).symm

/-- The comparison at an acted-on object, through the half-braiding. -/
theorem Translation.iso_smul (t : Translation M W) (c : C.carrier) (m : M.carrier) :
    (t.iso (c ⊙ₗ m)).hom =
      (αₗ W.1 c m).inv ≫ (W.2.β c).hom ⊵ₗ m ≫ (αₗ c W.1 m).hom ≫ c ⊴ₗ (t.iso m).hom ≫
        (BimoduleCategory.middle k c m t.obj).inv := by
  rw [t.iso_left_action c m, centreCross_hom]
  simp

/-- The inverse comparison at an acted-on object. -/
theorem Translation.iso_smul_inv (t : Translation M W) (c : C.carrier) (m : M.carrier) :
    (t.iso (c ⊙ₗ m)).inv = (BimoduleCategory.middle k c m t.obj).hom ≫ c ⊴ₗ (t.iso m).inv ≫
      (αₗ c W.1 m).inv ≫ (W.2.β c).inv ⊵ₗ m ≫ (αₗ W.1 c m).hom := by
  rw [← cancel_epi (t.iso (c ⊙ₗ m)).hom, Iso.hom_inv_id, Translation.iso_smul]
  simp

/-- The translation of a tensor product by the tensor product of the translating objects. -/
noncomputable def tensorTranslation (t : Translation M W) (s : Translation M W') :
    Translation M (W ⊗ W') where
  obj := t.obj ⊗ s.obj
  iso m := αₗ W.1 W'.1 m ≪≫ (MonoidalLeftAction.actionLeft M.carrier W.1).mapIso (s.iso m) ≪≫
    (BimoduleCategory.middle k W.1 m s.obj).symm ≪≫
      (MonoidalRightAction.actionRight M.carrier s.obj).mapIso (t.iso m) ≪≫
        (αᵣ m t.obj s.obj).symm
  naturality {m m'} f := by
    change (W.1 ⊗ W'.1) ⊴ₗ f ≫ (αₗ _ _ m').hom ≫ W.1 ⊴ₗ (s.iso m').hom ≫
        (BimoduleCategory.middle k W.1 m' s.obj).inv ≫ (t.iso m').hom ⊵ᵣ s.obj ≫
          (αᵣ m' t.obj s.obj).inv =
      ((αₗ _ _ m).hom ≫ W.1 ⊴ₗ (s.iso m).hom ≫ (BimoduleCategory.middle k W.1 m s.obj).inv ≫
        (t.iso m).hom ⊵ᵣ s.obj ≫ (αᵣ m t.obj s.obj).inv) ≫ f ⊵ᵣ (t.obj ⊗ s.obj)
    have e : W.1 ⊴ₗ (f ⊵ᵣ s.obj) ≫ (BimoduleCategory.middle k W.1 m' s.obj).inv =
        (BimoduleCategory.middle k W.1 m s.obj).inv ≫ (W.1 ⊴ₗ f) ⊵ᵣ s.obj := by
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      exact (BimoduleCategory.middle_naturality W.1 f s.obj).symm
    simp only [MonoidalLeftAction.tensor_actionHomRight, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalLeftAction.actionHomRight_comp_assoc, s.naturality f,
      MonoidalLeftAction.actionHomRight_comp_assoc, reassoc_of% e,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, t.naturality f]
    simp
  iso_left_action c m := by
    change c ⊴ₗ ((αₗ W.1 W'.1 m).hom ≫ W.1 ⊴ₗ (s.iso m).hom ≫
        (BimoduleCategory.middle k W.1 m s.obj).inv ≫ (t.iso m).hom ⊵ᵣ s.obj ≫
          (αᵣ m t.obj s.obj).inv) ≫ (BimoduleCategory.middle k c m (t.obj ⊗ s.obj)).inv =
      (centreCross M (W ⊗ W') c m).hom ≫ (αₗ W.1 W'.1 (c ⊙ₗ m)).hom ≫
        W.1 ⊴ₗ (s.iso (c ⊙ₗ m)).hom ≫ (BimoduleCategory.middle k W.1 (c ⊙ₗ m) s.obj).inv ≫
          (t.iso (c ⊙ₗ m)).hom ⊵ᵣ s.obj ≫ (αᵣ (c ⊙ₗ m) t.obj s.obj).inv
    have e₂ : W.1 ⊴ₗ (BimoduleCategory.middle k c m s.obj).inv ≫
        (BimoduleCategory.middle k W.1 (c ⊙ₗ m) s.obj).inv ≫ (αₗ W.1 c m).inv ⊵ᵣ s.obj =
          (αₗ W.1 c (m ⊙ᵣ s.obj)).inv ≫ (BimoduleCategory.middle k (W.1 ⊗ c) m s.obj).inv := by
      rw [← cancel_mono ((BimoduleCategory.middle k (W.1 ⊗ c) m s.obj).hom ≫
        (αₗ W.1 c (m ⊙ᵣ s.obj)).hom)]
      nth_rw 1 [BimoduleCategory.pentagon_left (k := k) W.1 c m s.obj]
      simp
    have e₃ : (BimoduleCategory.middle k (W.1 ⊗ c) m s.obj).inv ≫
        ((W.2.β c).hom ⊵ₗ m) ⊵ᵣ s.obj = (W.2.β c).hom ⊵ₗ (m ⊙ᵣ s.obj) ≫
          (BimoduleCategory.middle k (c ⊗ W.1) m s.obj).inv := by
      rw [Iso.eq_comp_inv, Category.assoc, Iso.inv_comp_eq]
      exact BimoduleCategory.middle_naturality_left _ m _
    have e₄ : (BimoduleCategory.middle k (c ⊗ W.1) m s.obj).inv ≫ (αₗ c W.1 m).hom ⊵ᵣ s.obj =
        (αₗ c W.1 (m ⊙ᵣ s.obj)).hom ≫ c ⊴ₗ (BimoduleCategory.middle k W.1 m s.obj).inv ≫
          (BimoduleCategory.middle k c (W.1 ⊙ₗ m) s.obj).inv := by
      rw [Iso.inv_comp_eq, reassoc_of% BimoduleCategory.pentagon_left (k := k) c W.1 m s.obj]
      simp
    have e₅ : (BimoduleCategory.middle k c (W.1 ⊙ₗ m) s.obj).inv ≫
        (c ⊴ₗ (t.iso m).hom) ⊵ᵣ s.obj = c ⊴ₗ ((t.iso m).hom ⊵ᵣ s.obj) ≫
          (BimoduleCategory.middle k c (m ⊙ᵣ t.obj) s.obj).inv := by
      rw [Iso.eq_comp_inv, Category.assoc, Iso.inv_comp_eq]
      exact BimoduleCategory.middle_naturality c _ _
    have e₆ : (BimoduleCategory.middle k c (m ⊙ᵣ t.obj) s.obj).inv ≫
        (BimoduleCategory.middle k c m t.obj).inv ⊵ᵣ s.obj ≫ (αᵣ (c ⊙ₗ m) t.obj s.obj).inv =
          c ⊴ₗ (αᵣ m t.obj s.obj).inv ≫
            (BimoduleCategory.middle k c m (t.obj ⊗ s.obj)).inv := by
      rw [← cancel_mono ((BimoduleCategory.middle k c m (t.obj ⊗ s.obj)).hom ≫
        c ⊴ₗ (αᵣ m t.obj s.obj).hom)]
      nth_rw 1 [BimoduleCategory.pentagon_right (k := k) c m t.obj s.obj]
      simp
    simp only [Translation.iso_smul, MonoidalLeftAction.actionHomRight_comp,
      MonoidalRightAction.comp_actionHomLeft, Category.assoc, reassoc_of% e₂, reassoc_of% e₃,
      reassoc_of% e₄, reassoc_of% e₅, e₆, centreCross_hom]
    have hβ : ((W ⊗ W').2.β c).inv = (α_ c W.1 W'.1).inv ≫ (W.2.β c).inv ▷ W'.1 ≫
        (α_ W.1 c W'.1).hom ≫ W.1 ◁ (W'.2.β c).inv ≫ (α_ W.1 W'.1 c).inv := by
      simp
    rw [hβ]
    simp
    have h₁ : (α_ W.1 W'.1 c).inv ⊵ₗ m ≫ (αₗ (W.1 ⊗ W'.1) c m).hom ≫
        (αₗ W.1 W'.1 (c ⊙ₗ m)).hom ≫ W.1 ⊴ₗ (αₗ W'.1 c m).inv =
          (αₗ W.1 (W'.1 ⊗ c) m).hom := by
      rw [← reassoc_of% MonoidalLeftAction.associator_actionHom W.1 W'.1 c m]
      simp
    have h₂ : W.1 ⊴ₗ (c ⊴ₗ (s.iso m).hom) ≫ (αₗ W.1 c (m ⊙ᵣ s.obj)).inv =
        (αₗ W.1 c (W'.1 ⊙ₗ m)).inv ≫ (W.1 ⊗ c) ⊴ₗ (s.iso m).hom := by
      simp
    rw [reassoc_of% h₁, Iso.inv_hom_id_assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc W.1,
      MonoidalLeftAction.inv_hom_actionHomLeft, MonoidalLeftAction.actionHomRight_id,
      Category.id_comp, reassoc_of% h₂, MonoidalLeftAction.action_exchange_assoc]
    have h₃ : (α_ W.1 c W'.1).hom ⊵ₗ m ≫ (αₗ W.1 (c ⊗ W'.1) m).hom ≫
        W.1 ⊴ₗ (αₗ c W'.1 m).hom ≫ (αₗ W.1 c (W'.1 ⊙ₗ m)).inv = (αₗ (W.1 ⊗ c) W'.1 m).hom := by
      rw [reassoc_of% MonoidalLeftAction.associator_actionHom W.1 c W'.1 m]
      simp
    rw [reassoc_of% h₃]
    simp
    rw [← MonoidalLeftAction.comp_actionHomLeft_assoc ((W.2.β c).inv ▷ W'.1), inv_hom_whiskerRight,
      MonoidalLeftAction.id_actionHomLeft, Category.id_comp,
      ← reassoc_of% MonoidalLeftAction.associator_actionHom c W.1 W'.1 m,
      MonoidalLeftAction.inv_hom_actionHomLeft_assoc, Iso.inv_hom_id_assoc]

/-- The translation of the unit by the unit. -/
noncomputable def unitTranslation (M : TensorCatBimodule C D) :
    Translation M (𝟙_ (DrinfeldCenter C.carrier)) where
  obj := 𝟙_ D.carrier
  iso m := λₗ m ≪≫ (ρᵣ m).symm
  naturality {m m'} f := by
    change (𝟙_ C.carrier) ⊴ₗ f ≫ (λₗ m').hom ≫ (ρᵣ m').inv =
      ((λₗ m).hom ≫ (ρᵣ m).inv) ≫ f ⊵ᵣ 𝟙_ D.carrier
    simp
  iso_left_action c m := by
    change c ⊴ₗ ((λₗ m).hom ≫ (ρᵣ m).inv) ≫ (BimoduleCategory.middle k c m (𝟙_ D.carrier)).inv =
      (centreCross M (𝟙_ (DrinfeldCenter C.carrier)) c m).hom ≫
        (λₗ (c ⊙ₗ m)).hom ≫ (ρᵣ (c ⊙ₗ m)).inv
    have e : (BimoduleCategory.middle k c m (𝟙_ D.carrier)).inv =
        c ⊴ₗ (ρᵣ m).hom ≫ (ρᵣ (c ⊙ₗ m)).inv := by
      rw [Iso.eq_comp_inv, ← BimoduleCategory.triangle_right (k := k) c m, Iso.inv_hom_id_assoc]
    rw [centreCross_hom]
    simp [e]
    rw [← reassoc_of% MonoidalLeftAction.leftUnitor_actionHom (c : C.carrier) m,
      MonoidalLeftAction.inv_hom_actionHomLeft_assoc]

/-- Passing the right action of an object past a translation. -/
noncomputable def crossFamily (t : Translation M W) (y : D.carrier) (m : M.carrier) :
    m ⊙ᵣ (t.obj ⊗ y) ≅ m ⊙ᵣ (y ⊗ t.obj) :=
  αᵣ m t.obj y ≪≫ (MonoidalRightAction.actionRight M.carrier y).mapIso (t.iso m).symm ≪≫
    BimoduleCategory.middle k W.1 m y ≪≫ t.iso (m ⊙ᵣ y) ≪≫ (αᵣ m y t.obj).symm

/-- The crossing of actions, written out. -/
theorem crossFamily_hom (t : Translation M W) (y : D.carrier) (m : M.carrier) :
    (crossFamily t y m).hom = (αᵣ m t.obj y).hom ≫ (t.iso m).inv ⊵ᵣ y ≫
      (BimoduleCategory.middle k W.1 m y).hom ≫ (t.iso (m ⊙ᵣ y)).hom ≫ (αᵣ m y t.obj).inv :=
  rfl

/-- The crossing of actions is natural. -/
theorem crossFamily_naturality (t : Translation M W) (y : D.carrier) {m m' : M.carrier}
    (f : m ⟶ m') : f ⊵ᵣ (t.obj ⊗ y) ≫ (crossFamily t y m').hom =
      (crossFamily t y m).hom ≫ f ⊵ᵣ (y ⊗ t.obj) := by
  simp only [crossFamily_hom, Category.assoc]
  simp only [MonoidalRightAction.actionHomLeft_tensor, Category.assoc, Iso.inv_hom_id_assoc,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, Translation.inv_naturality]
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    reassoc_of% BimoduleCategory.middle_naturality (k := k) W.1 f y,
    reassoc_of% t.naturality (f ⊵ᵣ y)]

/-- The crossing of actions respects the left action. -/
theorem crossFamily_linear (t : Translation M W) (y : D.carrier) (c : C.carrier) (m : M.carrier) :
    (crossFamily t y (c ⊙ₗ m)).hom ≫ (BimoduleCategory.middle k c m (y ⊗ t.obj)).hom =
      (BimoduleCategory.middle k c m (t.obj ⊗ y)).hom ≫ c ⊴ₗ (crossFamily t y m).hom := by
  have p₁ := BimoduleCategory.pentagon_right (k := k) c m t.obj y
  have p₂ := BimoduleCategory.pentagon_right (k := k) c m y t.obj
  have e₁ : (t.iso ((c ⊙ₗ m) ⊙ᵣ y)).hom ≫
        (BimoduleCategory.middle k c m y).hom ⊵ᵣ t.obj =
      W.1 ⊴ₗ (BimoduleCategory.middle k c m y).hom ≫ (t.iso (c ⊙ₗ (m ⊙ᵣ y))).hom :=
    (t.naturality _).symm
  rw [← cancel_mono (c ⊴ₗ (αᵣ m y t.obj).hom)]
  simp only [crossFamily_hom, Category.assoc, MonoidalLeftAction.actionHomRight_comp,
    MonoidalLeftAction.actionHomRight_inv_hom, Category.comp_id, p₂, Iso.inv_hom_id_assoc,
    reassoc_of% e₁, Translation.iso_smul]
  have l₁ := BimoduleCategory.pentagon_left (k := k) W.1 c m y
  have e₂ : (BimoduleCategory.middle k W.1 (c ⊙ₗ m) y).hom ≫
      W.1 ⊴ₗ (BimoduleCategory.middle k c m y).hom ≫ (αₗ W.1 c (m ⊙ᵣ y)).inv =
        (αₗ W.1 c m).inv ⊵ᵣ y ≫ (BimoduleCategory.middle k (W.1 ⊗ c) m y).hom := by
    rw [← cancel_mono (αₗ W.1 c (m ⊙ᵣ y)).hom]
    simp [l₁]
  rw [reassoc_of% e₂,
    ← reassoc_of% BimoduleCategory.middle_naturality_left (k := k) (W.2.β c).hom m y,
    reassoc_of% BimoduleCategory.pentagon_left (k := k) c W.1 m y]
  simp only [Iso.inv_hom_id, Category.comp_id]
  have k₁ : (BimoduleCategory.middle k c m t.obj).hom ≫ c ⊴ₗ (t.iso m).inv =
      (((t.iso (c ⊙ₗ m)).inv ≫ (αₗ W.1 c m).inv) ≫ (W.2.β c).hom ⊵ₗ m) ≫ (αₗ c W.1 m).hom := by
    simp [Translation.iso_smul_inv]
  rw [reassoc_of% p₁, ← MonoidalRightAction.comp_actionHomLeft_assoc,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
    ← k₁, MonoidalRightAction.comp_actionHomLeft_assoc,
    reassoc_of% BimoduleCategory.middle_naturality (k := k) c (t.iso m).inv y]

end Translations

/-- A morphism of the centre is carried by a unique morphism of translating objects. -/
theorem exists_carries {W W' : DrinfeldCenter C.carrier} (t : Translation M W)
    (t' : Translation M W') (f : W ⟶ W') : ∃ g : t.obj ⟶ t'.obj, Carries t t' f.f g := by
  obtain ⟨g, hg⟩ := exists_actionHom hT₁ hT₂
    (fun m => (t.iso m).inv ≫ f.f ⊵ₗ m ≫ (t'.iso m).hom)
    (fun {m m'} u => by
      rw [reassoc_of% Translation.inv_naturality t u,
        MonoidalLeftAction.action_exchange_assoc]
      simp [t'.naturality u])
    (fun c m => by
      have h : (W.2.β c).inv ≫ f.f ▷ c ≫ (W'.2.β c).hom = c ◁ f.f := by
        rw [f.comm c, Iso.inv_hom_id_assoc]
      simp only [Translation.iso_smul_inv, Translation.iso_smul, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, MonoidalLeftAction.actionHomRight_comp]
      simp only [MonoidalLeftAction.actionHomLeft_action, Category.assoc, Iso.hom_inv_id_assoc]
      rw [← MonoidalLeftAction.comp_actionHomLeft_assoc,
        ← MonoidalLeftAction.comp_actionHomLeft_assoc, Category.assoc, h]
      simp [MonoidalLeftAction.whiskerLeft_actionHomLeft])
  exact ⟨g, fun m => by rw [← hg m]; simp⟩

omit hT₁ in
/-- At most one morphism of translating objects carries a morphism of the centre. -/
theorem Carries.eq {W W' : DrinfeldCenter C.carrier} {t : Translation M W} {t' : Translation M W'}
    {f : W.1 ⟶ W'.1} {g g' : t.obj ⟶ t'.obj} (h : Carries t t' f g) (h' : Carries t t' f g') :
    g = g' :=
  actionHom_ext hT₂ fun m => (cancel_epi (t.iso m).hom).1 ((h m).trans (h' m).symm)

end BraidedDualizability.BrTensModel.Duals
