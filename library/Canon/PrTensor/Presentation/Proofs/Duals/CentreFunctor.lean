import Canon.PrTensor.Presentation.Proofs.Duals.CentreTransfer

/-!
# An invertible bimodule carries the centre

Let `M` from `C` to `D` be invertible. Sending an object of the centre of `C` to its translating
object, with the half-braiding by which the translation passes the right actions, is a braided
monoidal functor to the centre of `D`, and `M` is centred for it.

* `BraidedDualizability.BrTensModel.Duals.exists_centreFunctor`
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

section Crossings

/-- The pentagon of a right action, as a composite of the inverse associator. -/
theorem actionHom_associator_inv (m : M.carrier) (a b c : D.carrier) :
    m ⊴ᵣ (α_ a b c).inv ≫ (αᵣ m (a ⊗ b) c).hom ≫ (αᵣ m a b).hom ⊵ᵣ c =
      (αᵣ m a (b ⊗ c)).hom ≫ (αᵣ (m ⊙ᵣ a) b c).hom := by
  rw [← MonoidalRightAction.actionHom_associator a b c m,
    MonoidalRightAction.actionHomRight_inv_hom_assoc]

variable {W W' : DrinfeldCenter C.carrier} {t : Translation M W} {t' : Translation M W'}

/-- A morphism by which a translating object passes `y`, acting on `M` as the translation. -/
def Crosses (t : Translation M W) (y : D.carrier) (σ : t.obj ⊗ y ⟶ y ⊗ t.obj) : Prop :=
  ∀ m : M.carrier, m ⊴ᵣ σ = (crossFamily t y m).hom

include hT₂ in
/-- Morphisms carrying morphisms of the centre commute with the crossings. -/
theorem Carries.crosses {f : W ⟶ W'} {g : t.obj ⟶ t'.obj} (h : Carries t t' f.f g)
    {y : D.carrier} {σ : t.obj ⊗ y ⟶ y ⊗ t.obj} {σ' : t'.obj ⊗ y ⟶ y ⊗ t'.obj}
    (hσ : Crosses t y σ) (hσ' : Crosses t' y σ') : g ▷ y ≫ σ' = σ ≫ y ◁ g := by
  refine actionHom_ext hT₂ (M := M) fun m => ?_
  have e₁ : m ⊴ᵣ g ≫ (t'.iso m).inv = (t.iso m).inv ≫ f.f ⊵ₗ m := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact h m
  rw [MonoidalRightAction.actionHomRight_comp, MonoidalRightAction.actionHomRight_comp, hσ m,
    hσ' m, crossFamily_hom, crossFamily_hom]
  simp only [MonoidalRightAction.actionHomRight_whiskerRight,
    MonoidalRightAction.whiskerRight_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalRightAction.comp_actionHomLeft_assoc, e₁,
    MonoidalRightAction.comp_actionHomLeft_assoc,
    reassoc_of% BimoduleCategory.middle_naturality_left (k := k) f.f m y,
    ← reassoc_of% h (m ⊙ᵣ y)]

/-- Crossings past a tensor product are composites of crossings. -/
theorem Crosses.tensor {y y' : D.carrier} {σ : t.obj ⊗ y ⟶ y ⊗ t.obj}
    {σ' : t.obj ⊗ y' ⟶ y' ⊗ t.obj} (hσ : Crosses t y σ) (hσ' : Crosses t y' σ') :
    Crosses t (y ⊗ y')
      ((α_ _ _ _).inv ≫ σ ▷ y' ≫ (α_ _ _ _).hom ≫ y ◁ σ' ≫ (α_ _ _ _).inv) := fun m => by
  have e₁ : W.1 ⊴ₗ (αᵣ m y y').hom ≫ (t.iso ((m ⊙ᵣ y) ⊙ᵣ y')).hom =
      (t.iso (m ⊙ᵣ (y ⊗ y'))).hom ≫ (αᵣ m y y').hom ⊵ᵣ t.obj :=
    t.naturality _
  have e₂ : (t.iso (m ⊙ᵣ (y ⊗ y'))).hom = W.1 ⊴ₗ (αᵣ m y y').hom ≫
      (t.iso ((m ⊙ᵣ y) ⊙ᵣ y')).hom ≫ (αᵣ m y y').inv ⊵ᵣ t.obj := by
    rw [reassoc_of% e₁]
    simp
  have e₃ := BimoduleCategory.pentagon_right (k := k) W.1 m y y'
  simp only [MonoidalRightAction.actionHomRight_comp,
    MonoidalRightAction.actionHomRight_whiskerRight, MonoidalRightAction.whiskerRight_actionHomLeft,
    Category.assoc, hσ m, hσ' (m ⊙ᵣ y), crossFamily_hom, e₂, reassoc_of% e₃]
  simp only [MonoidalRightAction.comp_actionHomLeft, MonoidalRightAction.actionHomLeft_tensor,
    Category.assoc, Iso.inv_hom_id_assoc]
  have a₂ : (αᵣ m y t.obj).inv ⊵ᵣ y' ≫ (αᵣ m (y ⊗ t.obj) y').inv ≫ m ⊴ᵣ (α_ y t.obj y').hom ≫
      (αᵣ m y (t.obj ⊗ y')).hom ≫ (αᵣ (m ⊙ᵣ y) t.obj y').hom = 𝟙 _ := by
    rw [MonoidalRightAction.actionHom_associator y t.obj y' m]
    simp
  have a₃ : (αᵣ (m ⊙ᵣ y) y' t.obj).inv ≫ (αᵣ m y (y' ⊗ t.obj)).inv ≫
      m ⊴ᵣ (α_ y y' t.obj).inv = (αᵣ m y y').inv ⊵ᵣ t.obj ≫ (αᵣ m (y ⊗ y') t.obj).inv := by
    rw [← cancel_mono ((αᵣ m (y ⊗ y') t.obj).hom ≫ (αᵣ m y y').hom ⊵ᵣ t.obj), Category.assoc,
      Category.assoc, actionHom_associator_inv]
    simp
  rw [reassoc_of% actionHom_associator_inv m t.obj y y', reassoc_of% a₂, a₃,
    MonoidalRightAction.hom_inv_actionHomLeft_assoc]

/-- The tensor product of crossings is a crossing. -/
theorem Crosses.mul {y : D.carrier} {σ : t.obj ⊗ y ⟶ y ⊗ t.obj}
    {σ' : t'.obj ⊗ y ⟶ y ⊗ t'.obj} (hσ : Crosses t y σ) (hσ' : Crosses t' y σ') :
    Crosses (tensorTranslation t t') y
      ((α_ _ _ _).hom ≫ t.obj ◁ σ' ≫ (α_ _ _ _).inv ≫ σ ▷ t'.obj ≫ (α_ _ _ _).hom) := fun m => by
  let g : (m ⊙ᵣ t.obj) ⊙ᵣ y ⟶ W.1 ⊙ₗ (m ⊙ᵣ y) :=
    (t.iso m).inv ⊵ᵣ y ≫ (BimoduleCategory.middle k W.1 m y).hom
  have e₁ : (t'.iso ((m ⊙ᵣ t.obj) ⊙ᵣ y)).hom ≫ g ⊵ᵣ t'.obj =
      W'.1 ⊴ₗ g ≫ (t'.iso (W.1 ⊙ₗ (m ⊙ᵣ y))).hom :=
    (t'.naturality _).symm
  have e₂ : (t'.iso (m ⊙ᵣ t.obj)).inv =
      (t.iso m).inv ⊵ᵣ t'.obj ≫ (t'.iso (W.1 ⊙ₗ m)).inv ≫ W'.1 ⊴ₗ (t.iso m).hom := by
    rw [reassoc_of% Translation.inv_naturality t' (t.iso m).inv]
    simp
  have e₃ : (W'.1 ⊴ₗ (t.iso m).hom) ⊵ᵣ y ≫
      (BimoduleCategory.middle k W'.1 (m ⊙ᵣ t.obj) y).hom ≫ W'.1 ⊴ₗ g =
        (BimoduleCategory.middle k W'.1 (W.1 ⊙ₗ m) y).hom ≫
          W'.1 ⊴ₗ (BimoduleCategory.middle k W.1 m y).hom := by
    rw [reassoc_of% BimoduleCategory.middle_naturality (k := k) W'.1 (t.iso m).hom y,
      ← MonoidalLeftAction.actionHomRight_comp]
    simp [g]
  have e₄ := BimoduleCategory.pentagon_left (k := k) W'.1 W.1 m y
  have e₆ := BimoduleCategory.middle_naturality_left (k := k) (W'.2.β W.1).inv m y
  have e₇ : (crossFamily (tensorTranslation t t') y m).hom =
      (αᵣ m (t.obj ⊗ t'.obj) y).hom ≫ (((((αᵣ m t.obj t'.obj).hom ≫ (t.iso m).inv ⊵ᵣ t'.obj) ≫
          (BimoduleCategory.middle k W.1 m t'.obj).hom) ≫ W.1 ⊴ₗ (t'.iso m).inv) ≫
            (αₗ W.1 W'.1 m).inv) ⊵ᵣ y ≫ (BimoduleCategory.middle k (W.1 ⊗ W'.1) m y).hom ≫
        ((αₗ W.1 W'.1 (m ⊙ᵣ y)).hom ≫ W.1 ⊴ₗ (t'.iso (m ⊙ᵣ y)).hom ≫
          (BimoduleCategory.middle k W.1 (m ⊙ᵣ y) t'.obj).inv ≫ (t.iso (m ⊙ᵣ y)).hom ⊵ᵣ t'.obj ≫
            (αᵣ (m ⊙ᵣ y) t.obj t'.obj).inv) ≫ (αᵣ m y (t.obj ⊗ t'.obj)).inv := by
    have h₀ : ((tensorTranslation t t').iso m).inv =
        ((((αᵣ m t.obj t'.obj).hom ≫ (t.iso m).inv ⊵ᵣ t'.obj) ≫
          (BimoduleCategory.middle k W.1 m t'.obj).hom) ≫ W.1 ⊴ₗ (t'.iso m).inv) ≫
            (αₗ W.1 W'.1 m).inv := rfl
    have h₁ : ((tensorTranslation t t').iso (m ⊙ᵣ y)).hom = (αₗ W.1 W'.1 (m ⊙ᵣ y)).hom ≫
        W.1 ⊴ₗ (t'.iso (m ⊙ᵣ y)).hom ≫ (BimoduleCategory.middle k W.1 (m ⊙ᵣ y) t'.obj).inv ≫
          (t.iso (m ⊙ᵣ y)).hom ⊵ᵣ t'.obj ≫ (αᵣ (m ⊙ᵣ y) t.obj t'.obj).inv := rfl
    rw [crossFamily_hom, h₀, h₁]
    rfl
  refine Eq.trans ?_ e₇.symm
  change m ⊴ᵣ ((α_ t.obj t'.obj y).hom ≫ t.obj ◁ σ' ≫ (α_ t.obj y t'.obj).inv ≫ σ ▷ t'.obj ≫
    (α_ y t.obj t'.obj).hom) = _
  simp only [MonoidalRightAction.actionHomRight_comp,
    MonoidalRightAction.actionHomRight_whiskerRight, MonoidalRightAction.whiskerRight_actionHomLeft,
    Category.assoc, hσ m, hσ' (m ⊙ᵣ t.obj), crossFamily_hom, e₂]
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  have a₂ : (αᵣ (m ⊙ᵣ t.obj) y t'.obj).inv ≫ (αᵣ m t.obj (y ⊗ t'.obj)).inv ≫
      m ⊴ᵣ (α_ t.obj y t'.obj).inv ≫ (αᵣ m (t.obj ⊗ y) t'.obj).hom ≫
        (αᵣ m t.obj y).hom ⊵ᵣ t'.obj = 𝟙 _ := by
    rw [actionHom_associator_inv]
    simp
  have a₃ : (αᵣ m y t.obj).inv ⊵ᵣ t'.obj ≫ (αᵣ m (y ⊗ t.obj) t'.obj).inv ≫
      m ⊴ᵣ (α_ y t.obj t'.obj).hom =
        (αᵣ (m ⊙ᵣ y) t.obj t'.obj).inv ≫ (αᵣ m y (t.obj ⊗ t'.obj)).inv := by
    rw [← cancel_mono ((αᵣ m y (t.obj ⊗ t'.obj)).hom ≫ (αᵣ (m ⊙ᵣ y) t.obj t'.obj).hom),
      Category.assoc, Category.assoc, MonoidalRightAction.actionHom_associator y t.obj t'.obj m]
    simp
  rw [reassoc_of% MonoidalRightAction.actionHom_associator t.obj t'.obj y m, reassoc_of% a₂, a₃,
    ← MonoidalRightAction.comp_actionHomLeft_assoc ((t.iso m).inv ⊵ᵣ y), reassoc_of% e₁,
    reassoc_of% e₃, Translation.iso_smul, Translation.iso_smul_inv]
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  rw [← reassoc_of% e₄, Iso.hom_inv_id_assoc, reassoc_of% e₆,
    MonoidalLeftAction.inv_hom_actionHomLeft_assoc]

/-- The unit passes by the unitors. -/
theorem crosses_unit (y : D.carrier) :
    Crosses (unitTranslation M) y ((λ_ y).hom ≫ (ρ_ y).inv) := fun m => by
  have e : (crossFamily (unitTranslation M) y m).hom = (αᵣ m (𝟙_ D.carrier) y).hom ≫
      ((ρᵣ m).hom ≫ (λₗ m).inv) ⊵ᵣ y ≫ (BimoduleCategory.middle k (𝟙_ C.carrier) m y).hom ≫
        ((λₗ (m ⊙ᵣ y)).hom ≫ (ρᵣ (m ⊙ᵣ y)).inv) ≫ (αᵣ m y (𝟙_ D.carrier)).inv := rfl
  refine Eq.trans ?_ e.symm
  have e' : m ⊴ᵣ (ρ_ y).inv = (ρᵣ (m ⊙ᵣ y)).inv ≫ (αᵣ m y (𝟙_ D.carrier)).inv := by
    rw [← cancel_mono (m ⊴ᵣ (ρ_ y).hom), MonoidalRightAction.actionHomRight_inv_hom,
      MonoidalRightAction.actionHom_rightUnitor]
    simp
  change m ⊴ᵣ ((λ_ y).hom ≫ (ρ_ y).inv) = _
  simp only [MonoidalRightAction.actionHomRight_comp, MonoidalRightAction.actionHom_leftUnitor,
    MonoidalRightAction.comp_actionHomLeft, Category.assoc, e',
    reassoc_of% BimoduleCategory.triangle_left (k := k) (C := C.carrier) m y,
    MonoidalRightAction.inv_hom_actionHomLeft_assoc]

include hT₁ hT₂ in
/-- Every translation passes every object by an isomorphism. -/
theorem exists_crosses (t : Translation M W) (y : D.carrier) :
    ∃ σ : t.obj ⊗ y ≅ y ⊗ t.obj, Crosses t y σ.hom := by
  obtain ⟨g, hg⟩ := exists_actionIso hT₁ hT₂ (crossFamily t y)
    (fun f => crossFamily_naturality t y f) (fun c m => crossFamily_linear t y c m)
  exact ⟨g, fun m => (hg m).symm⟩

include hT₂ in
/-- A translation passes an object in one way only. -/
theorem Crosses.eq {y : D.carrier} {σ σ' : t.obj ⊗ y ⟶ y ⊗ t.obj} (h : Crosses t y σ)
    (h' : Crosses t y σ') : σ = σ' :=
  actionHom_ext hT₂ (M := M) fun m => (h m).trans (h' m).symm

include hT₂ in
/-- Crossings are natural in the object passed. -/
theorem Crosses.naturality {y y' : D.carrier} (f : y ⟶ y') {σ : t.obj ⊗ y ⟶ y ⊗ t.obj}
    {σ' : t.obj ⊗ y' ⟶ y' ⊗ t.obj} (h : Crosses t y σ) (h' : Crosses t y' σ') :
    t.obj ◁ f ≫ σ' = σ ≫ f ▷ t.obj := by
  refine actionHom_ext hT₂ (M := M) fun m => ?_
  have e₁ : (BimoduleCategory.middle k W.1 m y).hom ≫ W.1 ⊴ₗ (m ⊴ᵣ f) ≫
      (t.iso (m ⊙ᵣ y')).hom = (BimoduleCategory.middle k W.1 m y).hom ≫ (t.iso (m ⊙ᵣ y)).hom ≫
        (m ⊴ᵣ f) ⊵ᵣ t.obj := by
    rw [t.naturality (m ⊴ᵣ f)]
  simp only [MonoidalRightAction.actionHomRight_comp, h m, h' m, crossFamily_hom,
    MonoidalRightAction.whiskerRight_actionHomLeft,
    MonoidalRightAction.actionHomRight_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc]
  rw [MonoidalRightAction.action_exchange_assoc,
    reassoc_of% BimoduleCategory.middle_naturality_right (k := k) W.1 m f, reassoc_of% e₁]

end Crossings

section Whiskers

variable {W W' W'' : DrinfeldCenter C.carrier} {t : Translation M W} {t' : Translation M W'}

/-- Carried morphisms may be tensored on the right. -/
theorem Carries.whiskerRight {f : W.1 ⟶ W'.1} {g : t.obj ⟶ t'.obj} (h : Carries t t' f g)
    (s : Translation M W'') :
    Carries (tensorTranslation t s) (tensorTranslation t' s) (f ▷ W''.1) (g ▷ s.obj) := fun m => by
  change ((αₗ W.1 W''.1 m).hom ≫ W.1 ⊴ₗ (s.iso m).hom ≫
      (BimoduleCategory.middle k W.1 m s.obj).inv ≫ (t.iso m).hom ⊵ᵣ s.obj ≫
        (αᵣ m t.obj s.obj).inv) ≫ m ⊴ᵣ (g ▷ s.obj) =
    (f ▷ W''.1) ⊵ₗ m ≫ ((αₗ W'.1 W''.1 m).hom ≫ W'.1 ⊴ₗ (s.iso m).hom ≫
      (BimoduleCategory.middle k W'.1 m s.obj).inv ≫ (t'.iso m).hom ⊵ᵣ s.obj ≫
        (αᵣ m t'.obj s.obj).inv)
  have e₁ : f ⊵ₗ (m ⊙ᵣ s.obj) ≫ (BimoduleCategory.middle k W'.1 m s.obj).inv =
      (BimoduleCategory.middle k W.1 m s.obj).inv ≫ (f ⊵ₗ m) ⊵ᵣ s.obj := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (BimoduleCategory.middle_naturality_left f m s.obj).symm
  simp only [MonoidalRightAction.actionHomRight_whiskerRight,
    MonoidalLeftAction.whiskerRight_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalRightAction.comp_actionHomLeft_assoc, h m,
    MonoidalRightAction.comp_actionHomLeft_assoc, ← reassoc_of% e₁,
    MonoidalLeftAction.action_exchange_assoc]

/-- Carried morphisms may be tensored on the left. -/
theorem Carries.whiskerLeft {f : W.1 ⟶ W'.1} {g : t.obj ⟶ t'.obj} (h : Carries t t' f g)
    (s : Translation M W'') :
    Carries (tensorTranslation s t) (tensorTranslation s t') (W''.1 ◁ f) (s.obj ◁ g) := fun m => by
  change ((αₗ W''.1 W.1 m).hom ≫ W''.1 ⊴ₗ (t.iso m).hom ≫
      (BimoduleCategory.middle k W''.1 m t.obj).inv ≫ (s.iso m).hom ⊵ᵣ t.obj ≫
        (αᵣ m s.obj t.obj).inv) ≫ m ⊴ᵣ (s.obj ◁ g) =
    (W''.1 ◁ f) ⊵ₗ m ≫ ((αₗ W''.1 W'.1 m).hom ≫ W''.1 ⊴ₗ (t'.iso m).hom ≫
      (BimoduleCategory.middle k W''.1 m t'.obj).inv ≫ (s.iso m).hom ⊵ᵣ t'.obj ≫
        (αᵣ m s.obj t'.obj).inv)
  have e₁ : W''.1 ⊴ₗ (m ⊴ᵣ g) ≫ (BimoduleCategory.middle k W''.1 m t'.obj).inv =
      (BimoduleCategory.middle k W''.1 m t.obj).inv ≫ (W''.1 ⊙ₗ m) ⊴ᵣ g := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (BimoduleCategory.middle_naturality_right W''.1 m g).symm
  simp only [MonoidalRightAction.whiskerRight_actionHomLeft,
    MonoidalLeftAction.whiskerLeft_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalRightAction.action_exchange_assoc, ← reassoc_of% e₁,
    ← MonoidalLeftAction.actionHomRight_comp_assoc, h m,
    MonoidalLeftAction.actionHomRight_comp_assoc]

/-- The associator carries the associator. -/
theorem carries_associator (t : Translation M W) (s : Translation M W') (r : Translation M W'') :
    Carries (tensorTranslation (tensorTranslation t s) r)
      (tensorTranslation t (tensorTranslation s r)) (α_ W.1 W'.1 W''.1).hom
      (α_ t.obj s.obj r.obj).hom := fun m => by
  change ((αₗ (W.1 ⊗ W'.1) W''.1 m).hom ≫ (W.1 ⊗ W'.1) ⊴ₗ (r.iso m).hom ≫
      (BimoduleCategory.middle k (W.1 ⊗ W'.1) m r.obj).inv ≫
        ((αₗ W.1 W'.1 m).hom ≫ W.1 ⊴ₗ (s.iso m).hom ≫
          (BimoduleCategory.middle k W.1 m s.obj).inv ≫ (t.iso m).hom ⊵ᵣ s.obj ≫
            (αᵣ m t.obj s.obj).inv) ⊵ᵣ r.obj ≫ (αᵣ m (t.obj ⊗ s.obj) r.obj).inv) ≫
      m ⊴ᵣ (α_ t.obj s.obj r.obj).hom =
    (α_ W.1 W'.1 W''.1).hom ⊵ₗ m ≫ (αₗ W.1 (W'.1 ⊗ W''.1) m).hom ≫
      W.1 ⊴ₗ ((αₗ W'.1 W''.1 m).hom ≫ W'.1 ⊴ₗ (r.iso m).hom ≫
        (BimoduleCategory.middle k W'.1 m r.obj).inv ≫ (s.iso m).hom ⊵ᵣ r.obj ≫
          (αᵣ m s.obj r.obj).inv) ≫
      (BimoduleCategory.middle k W.1 m (s.obj ⊗ r.obj)).inv ≫ (t.iso m).hom ⊵ᵣ (s.obj ⊗ r.obj) ≫
        (αᵣ m t.obj (s.obj ⊗ r.obj)).inv
  have e₁ : (BimoduleCategory.middle k (W.1 ⊗ W'.1) m r.obj).inv ≫
      (αₗ W.1 W'.1 m).hom ⊵ᵣ r.obj = (αₗ W.1 W'.1 (m ⊙ᵣ r.obj)).hom ≫
        W.1 ⊴ₗ (BimoduleCategory.middle k W'.1 m r.obj).inv ≫
          (BimoduleCategory.middle k W.1 (W'.1 ⊙ₗ m) r.obj).inv := by
    rw [Iso.inv_comp_eq, reassoc_of% BimoduleCategory.pentagon_left (k := k) W.1 W'.1 m r.obj]
    simp
  have e₂ : (BimoduleCategory.middle k W.1 (W'.1 ⊙ₗ m) r.obj).inv ≫
      (W.1 ⊴ₗ (s.iso m).hom) ⊵ᵣ r.obj = W.1 ⊴ₗ ((s.iso m).hom ⊵ᵣ r.obj) ≫
        (BimoduleCategory.middle k W.1 (m ⊙ᵣ s.obj) r.obj).inv := by
    rw [Iso.eq_comp_inv, Category.assoc, Iso.inv_comp_eq]
    exact BimoduleCategory.middle_naturality W.1 _ _
  have e₃ : (BimoduleCategory.middle k W.1 (m ⊙ᵣ s.obj) r.obj).inv ≫
      (BimoduleCategory.middle k W.1 m s.obj).inv ⊵ᵣ r.obj = W.1 ⊴ₗ (αᵣ m s.obj r.obj).inv ≫
        (BimoduleCategory.middle k W.1 m (s.obj ⊗ r.obj)).inv ≫
          (αᵣ (W.1 ⊙ₗ m) s.obj r.obj).hom := by
    rw [← cancel_mono ((BimoduleCategory.middle k W.1 m s.obj).hom ⊵ᵣ r.obj ≫
      (BimoduleCategory.middle k W.1 (m ⊙ᵣ s.obj) r.obj).hom)]
    simp only [Category.assoc, MonoidalRightAction.inv_hom_actionHomLeft_assoc, Iso.inv_hom_id,
      ← BimoduleCategory.pentagon_right (k := k) W.1 m s.obj r.obj, Iso.inv_hom_id_assoc]
    simp
  have e₄ : (αᵣ m t.obj s.obj).inv ⊵ᵣ r.obj ≫ (αᵣ m (t.obj ⊗ s.obj) r.obj).inv ≫
      m ⊴ᵣ (α_ t.obj s.obj r.obj).hom =
        (αᵣ (m ⊙ᵣ t.obj) s.obj r.obj).inv ≫ (αᵣ m t.obj (s.obj ⊗ r.obj)).inv := by
    rw [← cancel_mono ((αᵣ m t.obj (s.obj ⊗ r.obj)).hom ≫ (αᵣ (m ⊙ᵣ t.obj) s.obj r.obj).hom),
      Category.assoc, Category.assoc, MonoidalRightAction.actionHom_associator]
    simp
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc, e₄, reassoc_of% e₁,
    reassoc_of% e₂, reassoc_of% e₃, MonoidalLeftAction.tensor_actionHomRight,
    Iso.inv_hom_id_assoc, MonoidalLeftAction.actionHomRight_comp,
    MonoidalRightAction.actionHomLeft_tensor]
  rw [reassoc_of% MonoidalLeftAction.associator_actionHom W.1 W'.1 W''.1 m]

/-- The left unitor carries the left unitor. -/
theorem carries_leftUnitor (t : Translation M W) :
    Carries (tensorTranslation (unitTranslation M) t) t (λ_ W.1).hom (λ_ t.obj).hom := fun m => by
  change ((αₗ (𝟙_ C.carrier) W.1 m).hom ≫ 𝟙_ C.carrier ⊴ₗ (t.iso m).hom ≫
      (BimoduleCategory.middle k (𝟙_ C.carrier) m t.obj).inv ≫
        ((λₗ m).hom ≫ (ρᵣ m).inv) ⊵ᵣ t.obj ≫ (αᵣ m (𝟙_ D.carrier) t.obj).inv) ≫
      m ⊴ᵣ (λ_ t.obj).hom = (λ_ W.1).hom ⊵ₗ m ≫ (t.iso m).hom
  have e : (BimoduleCategory.middle k (𝟙_ C.carrier) m t.obj).inv ≫ (λₗ m).hom ⊵ᵣ t.obj =
      (λₗ[C.carrier] (m ⊙ᵣ t.obj)).hom := by
    rw [Iso.inv_comp_eq]
    exact (BimoduleCategory.triangle_left m t.obj).symm
  simp only [MonoidalRightAction.comp_actionHomLeft, MonoidalRightAction.actionHom_leftUnitor,
    MonoidalLeftAction.leftUnitor_actionHom, Category.assoc, reassoc_of% e, Iso.inv_hom_id_assoc,
    MonoidalRightAction.inv_hom_actionHomLeft, Category.comp_id]
  simp

/-- The right unitor carries the right unitor. -/
theorem carries_rightUnitor (t : Translation M W) :
    Carries (tensorTranslation t (unitTranslation M)) t (ρ_ W.1).hom (ρ_ t.obj).hom := fun m => by
  change ((αₗ W.1 (𝟙_ C.carrier) m).hom ≫ W.1 ⊴ₗ ((λₗ m).hom ≫ (ρᵣ m).inv) ≫
      (BimoduleCategory.middle k W.1 m (𝟙_ D.carrier)).inv ≫ (t.iso m).hom ⊵ᵣ 𝟙_ D.carrier ≫
        (αᵣ m t.obj (𝟙_ D.carrier)).inv) ≫
      m ⊴ᵣ (ρ_ t.obj).hom = (ρ_ W.1).hom ⊵ₗ m ≫ (t.iso m).hom
  have e : (BimoduleCategory.middle k W.1 m (𝟙_ D.carrier)).inv =
      W.1 ⊴ₗ (ρᵣ m).hom ≫ (ρᵣ (W.1 ⊙ₗ m)).inv := by
    rw [Iso.eq_comp_inv, ← BimoduleCategory.triangle_right (k := k) W.1 m, Iso.inv_hom_id_assoc]
  simp [e, MonoidalLeftAction.rightUnitor_actionHom, MonoidalRightAction.actionHom_rightUnitor]

end Whiskers

section Functor

/-- The chosen translating object of an object of the centre. -/
noncomputable def translation (W : DrinfeldCenter C.carrier) : Translation M W :=
  (nonempty_translation hT₁ hT₂ W).some

/-- The chosen crossing of a translating object. -/
noncomputable def crossing (W : DrinfeldCenter C.carrier) (y : D.carrier) :
    (translation hT₁ hT₂ W).obj ⊗ y ≅ y ⊗ (translation hT₁ hT₂ W).obj :=
  (exists_crosses hT₁ hT₂ (translation hT₁ hT₂ W) y).choose

/-- The chosen crossing crosses the object past the translating object. -/
theorem crosses_crossing (W : DrinfeldCenter C.carrier) (y : D.carrier) :
    Crosses (translation hT₁ hT₂ W) y (crossing hT₁ hT₂ W y).hom :=
  (exists_crosses hT₁ hT₂ (translation hT₁ hT₂ W) y).choose_spec

/-- The translating object with the crossing as half-braiding. -/
noncomputable def centreObj (W : DrinfeldCenter C.carrier) : DrinfeldCenter D.carrier :=
  ⟨(translation hT₁ hT₂ W).obj,
    { β := crossing hT₁ hT₂ W
      monoidal := fun y y' => (crosses_crossing hT₁ hT₂ W (y ⊗ y')).eq hT₂
        ((crosses_crossing hT₁ hT₂ W y).tensor (crosses_crossing hT₁ hT₂ W y'))
      naturality := fun f =>
        (crosses_crossing hT₁ hT₂ W _).naturality hT₂ f (crosses_crossing hT₁ hT₂ W _) }⟩

/-- A morphism of the centre, carried to the translating objects. -/
noncomputable def centreMap {W W' : DrinfeldCenter C.carrier} (f : W ⟶ W') :
    centreObj hT₁ hT₂ W ⟶ centreObj hT₁ hT₂ W' :=
  ⟨(exists_carries hT₁ hT₂ (translation hT₁ hT₂ W) (translation hT₁ hT₂ W') f).choose,
    fun y => (exists_carries hT₁ hT₂ (translation hT₁ hT₂ W) (translation hT₁ hT₂ W') f).choose_spec
      |>.crosses hT₂ (crosses_crossing hT₁ hT₂ W y) (crosses_crossing hT₁ hT₂ W' y)⟩

/-- The map on translating objects carries the morphism of the centre. -/
theorem carries_centreMap {W W' : DrinfeldCenter C.carrier} (f : W ⟶ W') :
    Carries (translation hT₁ hT₂ W) (translation hT₁ hT₂ W') f.f (centreMap hT₁ hT₂ f).f :=
  (exists_carries hT₁ hT₂ _ _ f).choose_spec

/-- The functor between the centres. -/
noncomputable def centreFunctor : DrinfeldCenter C.carrier ⥤ DrinfeldCenter D.carrier where
  obj := centreObj hT₁ hT₂
  map := centreMap hT₁ hT₂
  map_id W := DrinfeldCenter.hom_ext
    ((carries_centreMap hT₁ hT₂ (𝟙 W)).eq hT₂ (Carries.id _))
  map_comp f g := DrinfeldCenter.hom_ext ((carries_centreMap hT₁ hT₂ (f ≫ g)).eq hT₂
    ((carries_centreMap hT₁ hT₂ f).comp (carries_centreMap hT₁ hT₂ g)))

include hT₂ in
omit hT₁ in
/-- Morphisms of translating objects carrying equal morphisms are equal. -/
theorem Carries.eq_of_eq {W W' : DrinfeldCenter C.carrier} {t : Translation M W}
    {t' : Translation M W'} {f f' : W.1 ⟶ W'.1} {g g' : t.obj ⟶ t'.obj} (h : Carries t t' f g)
    (h' : Carries t t' f' g') (hf : f = f') : g = g' :=
  h.eq hT₂ (hf ▸ h')

include hT₁ hT₂ in
/-- An isomorphism of the centre is carried by an isomorphism of translating objects. -/
theorem exists_carriesIso {W W' : DrinfeldCenter C.carrier} (t : Translation M W)
    (t' : Translation M W') (f : W ≅ W') :
    ∃ g : t.obj ≅ t'.obj, Carries t t' f.hom.f g.hom := by
  obtain ⟨g, hg⟩ := exists_carries hT₁ hT₂ t t' f.hom
  obtain ⟨g', hg'⟩ := exists_carries hT₁ hT₂ t' t f.inv
  have e : f.hom.f ≫ f.inv.f = 𝟙 _ := congrArg Center.Hom.f f.hom_inv_id
  have e' : f.inv.f ≫ f.hom.f = 𝟙 _ := congrArg Center.Hom.f f.inv_hom_id
  exact ⟨⟨g, g', (hg.comp hg').eq hT₂ (by rw [e]; exact Carries.id _),
    (hg'.comp hg).eq hT₂ (by rw [e']; exact Carries.id _)⟩, hg⟩

/-- The comparison of a tensor product of translating objects. -/
noncomputable def tensorComparison (W W' : DrinfeldCenter C.carrier) :
    (translation hT₁ hT₂ W).obj ⊗ (translation hT₁ hT₂ W').obj ≅
      (translation hT₁ hT₂ (W ⊗ W')).obj :=
  (exists_carriesIso hT₁ hT₂ (tensorTranslation (translation hT₁ hT₂ W) (translation hT₁ hT₂ W'))
    (translation hT₁ hT₂ (W ⊗ W')) (Iso.refl _)).choose

/-- The comparison of tensor products carries the identity. -/
theorem carries_tensorComparison (W W' : DrinfeldCenter C.carrier) :
    Carries (tensorTranslation (translation hT₁ hT₂ W) (translation hT₁ hT₂ W'))
      (translation hT₁ hT₂ (W ⊗ W')) (𝟙 (W.1 ⊗ W'.1)) (tensorComparison hT₁ hT₂ W W').hom :=
  (exists_carriesIso hT₁ hT₂ (tensorTranslation (translation hT₁ hT₂ W) (translation hT₁ hT₂ W'))
    (translation hT₁ hT₂ (W ⊗ W')) (Iso.refl _)).choose_spec

/-- The tensor product of the values, in the centre. -/
noncomputable def tensorIso (W W' : DrinfeldCenter C.carrier) :
    (centreFunctor hT₁ hT₂).obj W ⊗ (centreFunctor hT₁ hT₂).obj W' ≅
      (centreFunctor hT₁ hT₂).obj (W ⊗ W') :=
  @Center.isoMk D.carrier _ _ ((centreFunctor hT₁ hT₂).obj W ⊗ (centreFunctor hT₁ hT₂).obj W')
    ((centreFunctor hT₁ hT₂).obj (W ⊗ W'))
    ⟨(tensorComparison hT₁ hT₂ W W').hom, fun y =>
      Carries.crosses (f := 𝟙 (W ⊗ W')) hT₂ (carries_tensorComparison hT₁ hT₂ W W')
        ((crosses_crossing hT₁ hT₂ W y).mul (crosses_crossing hT₁ hT₂ W' y))
        (crosses_crossing hT₁ hT₂ (W ⊗ W') y)⟩
    (inferInstanceAs (IsIso (tensorComparison hT₁ hT₂ W W').hom))

/-- The comparison of the unit with its translating object. -/
noncomputable def unitComparison :
    𝟙_ D.carrier ≅ (translation hT₁ hT₂ (𝟙_ (DrinfeldCenter C.carrier))).obj :=
  (exists_carriesIso hT₁ hT₂ (unitTranslation M) (translation hT₁ hT₂ _) (Iso.refl _)).choose

/-- The comparison of units carries the identity. -/
theorem carries_unitComparison :
    Carries (unitTranslation M) (translation hT₁ hT₂ (𝟙_ (DrinfeldCenter C.carrier)))
      (𝟙 (𝟙_ C.carrier)) (unitComparison hT₁ hT₂).hom :=
  (exists_carriesIso hT₁ hT₂ (unitTranslation M) (translation hT₁ hT₂ _) (Iso.refl _)).choose_spec

/-- The unit of the values, in the centre. -/
noncomputable def unitIso :
    𝟙_ (DrinfeldCenter D.carrier) ≅
      (centreFunctor hT₁ hT₂).obj (𝟙_ (DrinfeldCenter C.carrier)) :=
  @Center.isoMk D.carrier _ _ (𝟙_ (DrinfeldCenter D.carrier))
    ((centreFunctor hT₁ hT₂).obj (𝟙_ (DrinfeldCenter C.carrier)))
    ⟨(unitComparison hT₁ hT₂).hom, fun y =>
      Carries.crosses (f := 𝟙 (𝟙_ (DrinfeldCenter C.carrier))) hT₂
        (carries_unitComparison hT₁ hT₂) (crosses_unit y) (crosses_crossing hT₁ hT₂ _ y)⟩
    (inferInstanceAs (IsIso (unitComparison hT₁ hT₂).hom))

/-- The functor between the centres is monoidal. -/
@[instance_reducible]
noncomputable def centreFunctorMonoidal : (centreFunctor hT₁ hT₂).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := unitIso hT₁ hT₂
      μIso := tensorIso hT₁ hT₂
      μIso_hom_natural_left := fun {W W'} f V => DrinfeldCenter.hom_ext (by
        have h₁ := ((carries_centreMap hT₁ hT₂ f).whiskerRight (translation hT₁ hT₂ V)).comp
          (carries_tensorComparison hT₁ hT₂ W' V)
        have h₂ := (carries_tensorComparison hT₁ hT₂ W V).comp
          (carries_centreMap hT₁ hT₂ (f ▷ V))
        exact h₁.eq_of_eq hT₂ h₂ (by simp))
      μIso_hom_natural_right := fun {W W'} V f => DrinfeldCenter.hom_ext (by
        have h₁ := ((carries_centreMap hT₁ hT₂ f).whiskerLeft (translation hT₁ hT₂ V)).comp
          (carries_tensorComparison hT₁ hT₂ V W')
        have h₂ := (carries_tensorComparison hT₁ hT₂ V W).comp
          (carries_centreMap hT₁ hT₂ (V ◁ f))
        exact h₁.eq_of_eq hT₂ h₂ (by simp))
      associativity := fun W W' W'' => DrinfeldCenter.hom_ext (by
        have h₁ := ((carries_tensorComparison hT₁ hT₂ W W').whiskerRight
          (translation hT₁ hT₂ W'')).comp ((carries_tensorComparison hT₁ hT₂ (W ⊗ W') W'').comp
            (carries_centreMap hT₁ hT₂ (α_ W W' W'').hom))
        have h₂ := (carries_associator (translation hT₁ hT₂ W) (translation hT₁ hT₂ W')
          (translation hT₁ hT₂ W'')).comp
            (((carries_tensorComparison hT₁ hT₂ W' W'').whiskerLeft (translation hT₁ hT₂ W)).comp
              (carries_tensorComparison hT₁ hT₂ W (W' ⊗ W'')))
        exact h₁.eq_of_eq hT₂ h₂ (by simp))
      left_unitality := fun W => DrinfeldCenter.hom_ext (by
        have h₁ := ((carries_unitComparison hT₁ hT₂).whiskerRight (translation hT₁ hT₂ W)).comp
          ((carries_tensorComparison hT₁ hT₂ (𝟙_ _) W).comp
            (carries_centreMap hT₁ hT₂ (λ_ W).hom))
        exact (carries_leftUnitor (translation hT₁ hT₂ W)).eq_of_eq hT₂ h₁ (by simp))
      right_unitality := fun W => DrinfeldCenter.hom_ext (by
        have h₁ := ((carries_unitComparison hT₁ hT₂).whiskerLeft (translation hT₁ hT₂ W)).comp
          ((carries_tensorComparison hT₁ hT₂ W (𝟙_ _)).comp
            (carries_centreMap hT₁ hT₂ (ρ_ W).hom))
        exact (carries_rightUnitor (translation hT₁ hT₂ W)).eq_of_eq hT₂ h₁ (by simp)) }

omit hT₁ hT₂ in
/-- The crossing by the translating object of the second factor carries the braiding. -/
theorem carries_braiding {W W' : DrinfeldCenter C.carrier} {t : Translation M W}
    {t' : Translation M W'} {σ : t.obj ⊗ t'.obj ⟶ t'.obj ⊗ t.obj} (hσ : Crosses t t'.obj σ) :
    Carries (tensorTranslation t t') (tensorTranslation t' t) (W.2.β W'.1).hom σ := fun m => by
  change ((αₗ W.1 W'.1 m).hom ≫ W.1 ⊴ₗ (t'.iso m).hom ≫
      (BimoduleCategory.middle k W.1 m t'.obj).inv ≫ (t.iso m).hom ⊵ᵣ t'.obj ≫
        (αᵣ m t.obj t'.obj).inv) ≫ m ⊴ᵣ σ =
    (W.2.β W'.1).hom ⊵ₗ m ≫ (αₗ W'.1 W.1 m).hom ≫ W'.1 ⊴ₗ (t.iso m).hom ≫
      (BimoduleCategory.middle k W'.1 m t.obj).inv ≫ (t'.iso m).hom ⊵ᵣ t.obj ≫
        (αᵣ m t'.obj t.obj).inv
  simp only [hσ m, crossFamily_hom, Category.assoc, Iso.inv_hom_id_assoc,
    MonoidalRightAction.hom_inv_actionHomLeft_assoc]
  rw [reassoc_of% t.naturality (t'.iso m).hom, Translation.iso_smul]
  simp

/-- The functor between the centres is braided. -/
@[instance_reducible]
noncomputable def centreFunctorBraided : (centreFunctor hT₁ hT₂).Braided where
  toMonoidal := centreFunctorMonoidal hT₁ hT₂
  braided W W' := DrinfeldCenter.hom_ext (by
    have h₁ := (carries_tensorComparison hT₁ hT₂ W W').comp
      (carries_centreMap hT₁ hT₂ (β_ W W').hom)
    have h₂ := (carries_braiding (crosses_crossing hT₁ hT₂ W
      (translation hT₁ hT₂ W').obj)).comp (carries_tensorComparison hT₁ hT₂ W' W)
    exact h₁.eq_of_eq hT₂ h₂ ((Category.id_comp _).trans (Category.comp_id _).symm))

include hT₁ hT₂ in
/-- An invertible bimodule is centred for a braided monoidal functor from the centre of the one
tensor category to the centre of the other. -/
theorem exists_centreFunctor :
    ∃ (Φ : DrinfeldCenter C.carrier ⥤ DrinfeldCenter D.carrier) (_ : Φ.Braided),
      Nonempty (CenteredStructure k (𝟭 (DrinfeldCenter C.carrier)) Φ M.carrier) := by
  let := centreFunctorBraided hT₁ hT₂
  refine ⟨centreFunctor hT₁ hT₂, this, ⟨?_⟩⟩
  exact
    { iso := fun W m => (translation hT₁ hT₂ W).iso m
      naturality_left := fun {W W'} f m => (carries_centreMap hT₁ hT₂ f m).symm
      naturality_right := fun W {m m'} g => (translation hT₁ hT₂ W).naturality g
      iso_left_action := fun W c m => Translation.iso_smul (translation hT₁ hT₂ W) c m
      iso_right_action := fun W m y => by
        have h := crosses_crossing hT₁ hT₂ W y m
        rw [crossFamily_hom] at h
        change ((translation hT₁ hT₂ W).iso (m ⊙ᵣ y)).hom =
          (BimoduleCategory.middle k W.1 m y).inv ≫ ((translation hT₁ hT₂ W).iso m).hom ⊵ᵣ y ≫
            (αᵣ m (translation hT₁ hT₂ W).obj y).inv ≫ m ⊴ᵣ (crossing hT₁ hT₂ W y).hom ≫
              (αᵣ m y (translation hT₁ hT₂ W).obj).hom
        rw [h]
        simp
      iso_tensor := fun W W' m => by
        have h := carries_tensorComparison hT₁ hT₂ W W' m
        change ((translation hT₁ hT₂ (W ⊗ W')).iso m).hom = 𝟙 (W.1 ⊗ W'.1) ⊵ₗ m ≫
          (αₗ W.1 W'.1 m).hom ≫ W.1 ⊴ₗ ((translation hT₁ hT₂ W').iso m).hom ≫
            (BimoduleCategory.middle k W.1 m (translation hT₁ hT₂ W').obj).inv ≫
              ((translation hT₁ hT₂ W).iso m).hom ⊵ᵣ (translation hT₁ hT₂ W').obj ≫
                (αᵣ m _ _).inv ≫ m ⊴ᵣ (tensorComparison hT₁ hT₂ W W').hom
        have h' : ((αₗ W.1 W'.1 m).hom ≫ W.1 ⊴ₗ ((translation hT₁ hT₂ W').iso m).hom ≫
            (BimoduleCategory.middle k W.1 m (translation hT₁ hT₂ W').obj).inv ≫
              ((translation hT₁ hT₂ W).iso m).hom ⊵ᵣ (translation hT₁ hT₂ W').obj ≫
                (αᵣ m _ _).inv) ≫ m ⊴ᵣ (tensorComparison hT₁ hT₂ W W').hom =
            𝟙 (W.1 ⊗ W'.1) ⊵ₗ m ≫ ((translation hT₁ hT₂ (W ⊗ W')).iso m).hom := h
        simp only [MonoidalLeftAction.id_actionHomLeft, Category.assoc] at h'
        rw [MonoidalLeftAction.id_actionHomLeft, Category.id_comp, h']
        exact (Category.id_comp _).symm }

end Functor

end BraidedDualizability.BrTensModel.Duals
