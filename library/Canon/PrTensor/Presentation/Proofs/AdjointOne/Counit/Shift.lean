/-
Moving objects of the middle category across a balanced pairing with a fixed element.
-/
import Canon.Other.Proofs.HigherCategory.TensorMorita.Composition

/-!
# Shifts along an isomorphism of translates of an element

For a balanced functor compatible with the outer actions and an element `v` of the second factor,
an isomorphism of translates `q ⊙ₗ v ≅ q' ⊙ₗ v` moves `(z ⊙ᵣ q, v)` to `(z ⊙ᵣ q', v)`.

* `BraidedDualizability.AdjointOne.shift`: the isomorphism.
* `BraidedDualizability.AdjointOne.shift_leftAct`: it commutes with the outer left action.
* `BraidedDualizability.AdjointOne.shift_translate`: shifting on a translate.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.AdjointOne

open Canon

universe w v u

variable {k : Type w} [CommRing k]
  {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear k K]
  {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] [Preadditive Q] [Linear k Q]
  {E : Type u} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {Z : Type u} [Category.{v} Z] [Preadditive Z] [Linear k Z]
  [MonoidalLeftAction K Z] [MonoidalRightAction Q Z] [BimoduleCategory k K Q Z]
  {V : Type u} [Category.{v} V] [Preadditive V] [Linear k V]
  [MonoidalLeftAction Q V] [MonoidalRightAction E V] [BimoduleCategory k Q E V]
  {R : Type u} [Category.{v} R] [Preadditive R] [Linear k R]
  [MonoidalLeftAction K R] [MonoidalRightAction E R] [BimoduleCategory k K E R]
  (B : BimoduleBalancedFunctor k K Q E Z V R) {v₀ : V}

/-- An isomorphism of translates of `v₀`, moved across the balancing. -/
def shift (z : Z) {q q' : Q} (θ : q ⊙ₗ v₀ ≅ q' ⊙ₗ v₀) :
    (B.toFunctor.obj (z ⊙ᵣ q)).obj v₀ ≅ (B.toFunctor.obj (z ⊙ᵣ q')).obj v₀ :=
  B.balance z q v₀ ≪≫ (B.toFunctor.obj z).mapIso θ ≪≫ (B.balance z q' v₀).symm

/-- A shift is the balancing conjugating the given isomorphism. -/
theorem shift_hom (z : Z) {q q' : Q} (θ : q ⊙ₗ v₀ ≅ q' ⊙ₗ v₀) :
    (shift B z θ).hom = (B.balance z q v₀).hom ≫ (B.toFunctor.obj z).map θ.hom ≫
      (B.balance z q' v₀).inv :=
  rfl

/-- Shifts are natural in the first paired object. -/
theorem shift_naturality {z z' : Z} (f : z ⟶ z') {q q' : Q} (θ : q ⊙ₗ v₀ ≅ q' ⊙ₗ v₀) :
    (B.toFunctor.map (f ⊵ᵣ q)).app v₀ ≫ (shift B z' θ).hom =
      (shift B z θ).hom ≫ (B.toFunctor.map (f ⊵ᵣ q')).app v₀ := by
  have h : (B.balance z q' v₀).inv ≫ (B.toFunctor.map (f ⊵ᵣ q')).app v₀ =
      (B.toFunctor.map f).app _ ≫ (B.balance z' q' v₀).inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% (B.balance_naturality_left f q' v₀)]
    simp
  rw [shift_hom, shift_hom, reassoc_of% (B.balance_naturality_left f q v₀)]
  simp only [Category.assoc]
  rw [h, NatTrans.naturality_assoc]

/-- Shifting along a morphism of the acting category. -/
theorem shift_eq_map (z : Z) {q q' : Q} (θ : q ⊙ₗ v₀ ≅ q' ⊙ₗ v₀) (f : q ⟶ q')
    (h : θ.hom = f ⊵ₗ v₀) : (shift B z θ).hom = (B.toFunctor.map (z ⊴ᵣ f)).app v₀ := by
  rw [shift_hom, h, ← reassoc_of% (B.balance_naturality_middle z f v₀), Iso.hom_inv_id,
    Category.comp_id]

/-- A morphism of the acting category, read through the balancing. -/
theorem map_eq_balance (z : Z) {q q' : Q} (f : q ⟶ q') :
    (B.toFunctor.map (z ⊴ᵣ f)).app v₀ =
      (B.balance z q v₀).hom ≫ (B.toFunctor.obj z).map (f ⊵ₗ v₀) ≫ (B.balance z q' v₀).inv := by
  rw [← reassoc_of% (B.balance_naturality_middle z f v₀), Iso.hom_inv_id, Category.comp_id]

/-- Shifts along commuting isomorphisms commute with morphisms of the acting category. -/
theorem shift_square (z : Z) {q q' r r' : Q} (f : q ⟶ q') (θ' : q' ⊙ₗ v₀ ≅ r' ⊙ₗ v₀)
    (θ : q ⊙ₗ v₀ ≅ r ⊙ₗ v₀) (f' : r ⟶ r')
    (h : f ⊵ₗ v₀ ≫ θ'.hom = θ.hom ≫ f' ⊵ₗ v₀) :
    (B.toFunctor.map (z ⊴ᵣ f)).app v₀ ≫ (shift B z θ').hom =
      (shift B z θ).hom ≫ (B.toFunctor.map (z ⊴ᵣ f')).app v₀ := by
  simp only [map_eq_balance, shift_hom, Category.assoc, Iso.inv_hom_id_assoc,
    ← Functor.map_comp_assoc, h]

/-- A shift followed by a morphism of the acting category that undoes it up to another one. -/
theorem shift_comp_eq_map (z : Z) {q q' q'' : Q} (θ : q ⊙ₗ v₀ ≅ q' ⊙ₗ v₀) (f : q' ⟶ q'')
    (f' : q ⟶ q'') (h : θ.hom ≫ f ⊵ₗ v₀ = f' ⊵ₗ v₀) :
    (shift B z θ).hom ≫ (B.toFunctor.map (z ⊴ᵣ f)).app v₀ =
      (B.toFunctor.map (z ⊴ᵣ f')).app v₀ := by
  simp only [map_eq_balance, shift_hom, Category.assoc, Iso.inv_hom_id_assoc,
    ← Functor.map_comp_assoc, h]

/-- The outer left action commutes with shifts. -/
theorem shift_leftAct (p : K) (z : Z) {q q' : Q} (θ : q ⊙ₗ v₀ ≅ q' ⊙ₗ v₀) :
    p ⊴ₗ (shift B z θ).hom ≫ (B.leftIso p (z ⊙ᵣ q') v₀).hom =
      (B.leftIso p (z ⊙ᵣ q) v₀).hom ≫
        (B.toFunctor.map (BimoduleCategory.middle k p z q).inv).app v₀ ≫
          (shift B (p ⊙ₗ z) θ).hom ≫
            (B.toFunctor.map (BimoduleCategory.middle k p z q').hom).app v₀ := by
  have h : p ⊴ₗ (B.balance z q' v₀).inv ≫ (B.leftIso p (z ⊙ᵣ q') v₀).hom =
      (B.leftIso p z (q' ⊙ₗ v₀)).hom ≫ (B.balance (p ⊙ₗ z) q' v₀).inv ≫
        (B.toFunctor.map (BimoduleCategory.middle k p z q').hom).app v₀ := by
    rw [← cancel_epi (p ⊴ₗ (B.balance z q' v₀).hom),
      ← MonoidalLeftAction.actionHomRight_comp_assoc, Iso.hom_inv_id,
      MonoidalLeftAction.actionHomRight_id, Category.id_comp,
      reassoc_of% (B.leftIso_balance p z q' v₀)]
    simp [← NatTrans.comp_app, ← Functor.map_comp]
  simp only [shift_hom, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  rw [h, reassoc_of% (B.leftIso_naturality_right p z θ.hom),
    reassoc_of% (B.leftIso_balance p z q v₀)]

/-- Shifting on a translate is shifting along the translated isomorphism. -/
theorem shift_translate (z : Z) (r : Q) {q q' : Q} (θ : q ⊙ₗ v₀ ≅ q' ⊙ₗ v₀)
    (θ' : (r ⊗ q) ⊙ₗ v₀ ≅ (r ⊗ q') ⊙ₗ v₀)
    (hθ : θ'.hom = (αₗ r q v₀).hom ≫ r ⊴ₗ θ.hom ≫ (αₗ r q' v₀).inv) :
    (shift B (z ⊙ᵣ r) θ).hom =
      (B.toFunctor.map (αᵣ z r q).inv).app v₀ ≫ (shift B z θ').hom ≫
            (B.toFunctor.map (αᵣ z r q').hom).app v₀ := by
  have hp : ∀ q'' : Q, (B.toFunctor.map (αᵣ z r q'').inv).app v₀ ≫
      (B.balance z (r ⊗ q'') v₀).hom ≫ (B.toFunctor.obj z).map (αₗ r q'' v₀).hom =
        (B.balance (z ⊙ᵣ r) q'' v₀).hom ≫ (B.balance z r (q'' ⊙ₗ v₀)).hom := fun q'' ↦ by
    rw [B.pentagon z r q'' v₀, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id]
    simp
  rw [shift_hom, shift_hom, ← cancel_mono ((B.toFunctor.map (αᵣ z r q').inv).app v₀),
    ← cancel_mono (B.balance z (r ⊗ q') v₀).hom,
    ← cancel_mono ((B.toFunctor.obj z).map (αₗ r q' v₀).hom)]
  simp only [Category.assoc]
  rw [hp q', Iso.inv_hom_id_assoc, B.balance_naturality_right z r θ.hom,
    ← reassoc_of% (hp q), ← hp q', hθ]
  have hc : ∀ {W : R} (t : (B.toFunctor.obj (z ⊙ᵣ (r ⊗ q'))).obj v₀ ⟶ W),
      (B.toFunctor.map (αᵣ z r q').hom).app v₀ ≫ (B.toFunctor.map (αᵣ z r q').inv).app v₀ ≫ t =
        t := fun t ↦ by
    rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.hom_inv_id]
    simp
  rw [hc, Iso.inv_hom_id_assoc, ← Functor.map_comp, ← Functor.map_comp]
  simp

end BraidedDualizability.AdjointOne

end
