import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.EdgeCompat
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.EdgeSystem

/-!
# Central systems on edges moved to given ends

A central system on an edge compared at the two points with the systems of two monoidal functors
to Drinfeld centres gives a centered crossing between these functors, carried to the crossing of
the system by the comparisons.

## Main results

* `BraidedDualizability.BrTensModel.exists_centeredCrossing_of_ends`: the centered crossing.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Simplicial
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal
open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P R : PrCode k}
  [MonoidalCategory P.Obj] [MonoidalPreadditive P.Obj]
  [MonoidalLinear k P.Obj] [∀ X : P.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : P.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory R.Obj] [MonoidalPreadditive R.Obj]
  [MonoidalLinear k R.Obj] [∀ X : R.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : R.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {M : PrCode k} [MonoidalLeftAction P.Obj M.Obj] [MonoidalRightAction R.Obj M.Obj]
  [BimoduleCategory k P.Obj R.Obj M.Obj] [IsCocontinuousBimodule P.Obj R.Obj M.Obj]
  {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a}
  {G₀ : A ⥤ Center P.Obj} [G₀.Monoidal] {G₁ : A ⥤ Center R.Obj} [G₁.Monoidal]
  {hG₀ : IsCocontinuousLinear k (G₀ ⋙ Center.forget P.Obj)}
  {hG₁ : IsCocontinuousLinear k (G₁ ⋙ Center.forget R.Obj)}
  {hbr₀ : ∀ a a' : A, μ G₀ a a' ≫ G₀.map (br a a').hom =
    (β_ (G₀.obj a) (G₀.obj a')).hom ≫ μ G₀ a' a}
  {hbr₁ : ∀ a a' : A, μ G₁ a a' ≫ G₁.map (br a a').hom =
    (β_ (G₁.obj a) (G₁.obj a')).hom ≫ μ G₁ a' a}

/-- A central system on an edge compared at the points with the systems of two functors to
Drinfeld centres gives a centered crossing between the two functors that the comparisons carry to
the crossing of the system. -/
theorem exists_centeredCrossing_of_ends (S : CentralSystem (Collage.edge P R M) A br)
    (c₀ : CentralSystem.Compat (CollageHom.id (Collage.point P)) (S.restrict sourcePoint)
      (centralSystemOfCenter P G₀ hG₀ hbr₀))
    (c₁ : CentralSystem.Compat (CollageHom.id (Collage.point R)) (S.restrict targetPoint)
      (centralSystemOfCenter R G₁ hG₁ hbr₁)) :
    ∃ (e : ∀ (a : A) (m : M.Obj), (G₀.obj a).1 ⊙ₗ m ≅ m ⊙ᵣ (G₁.obj a).1),
      IsCenteredCrossing k M.Obj G₀ G₁ e ∧
        ∀ (a : A) (m : M.Obj),
          (Collage.edge P R M).mulRight (i := 0) (j := 0) (l := 1) le_rfl (by decide)
              (c₀.iso 0 a).hom m ≫ (S.cross (p := 0) (q := 1) (by decide) a m).hom =
            (e a m).hom ≫ (Collage.edge P R M).mulLeft (i := 0) (j := 1) (l := 1) (by decide)
              le_rfl m (c₁.iso 0 a).hom := by
  have g : (0 : Fin 2) ≤ 1 := by decide
  let o₀ : A → P.Obj := fun a ↦ (S.obj 0).obj a
  let o₁ : A → R.Obj := fun a ↦ (S.obj 1).obj a
  let i : ∀ a, (G₀.obj a).1 ≅ o₀ a := fun a ↦ c₀.iso 0 a
  let j : ∀ a, (G₁.obj a).1 ≅ o₁ a := fun a ↦ c₁.iso 0 a
  let d : ∀ (a : A) (m : M.Obj), o₀ a ⊙ₗ m ≅ m ⊙ᵣ o₁ a := fun a m ↦ S.cross g a m
  let d₀ : ∀ (a : A) (x : P.Obj), o₀ a ⊗ x ≅ x ⊗ o₀ a := fun a x ↦ by exact S.cross (le_refl 0) a x
  let d₁ : ∀ (a : A) (y : R.Obj), o₁ a ⊗ y ≅ y ⊗ o₁ a := fun a y ↦ by exact S.cross (le_refl 1) a y
  have hβ₀ : ∀ a x, (i a).hom ▷ x ≫ (d₀ a x).hom =
      ((G₀.obj a).2.β x).hom ≫ x ◁ (i a).hom := fun a x ↦ by
    have h := c₀.iso_cross (p := 0) (q := 0) le_rfl a x
    refine (congrArg (_ ≫ ·) (Category.id_comp _).symm).trans (h.trans ?_)
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  have hβ₁ : ∀ a y, (j a).hom ▷ y ≫ (d₁ a y).hom =
      ((G₁.obj a).2.β y).hom ≫ y ◁ (j a).hom := fun a y ↦ by
    have h := c₁.iso_cross (p := 0) (q := 0) le_rfl a y
    refine (congrArg (_ ≫ ·) (Category.id_comp _).symm).trans (h.trans ?_)
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  have hl : ∀ (a : A) (x : P.Obj) (m : M.Obj), (d a (x ⊙ₗ m)).hom = (αₗ (o₀ a) x m).inv ≫
      (d₀ a x).hom ⊵ₗ m ≫ (αₗ x (o₀ a) m).hom ≫ x ⊴ₗ (d a m).hom ≫
        (BimoduleCategory.middle k x m (o₁ a)).inv := fun a x m ↦ by
    exact S.cross_comp (le_refl 0) g a x m
  have hr : ∀ (a : A) (m : M.Obj) (y : R.Obj), (d a (m ⊙ᵣ y)).hom =
      (BimoduleCategory.middle k (o₀ a) m y).inv ≫ (d a m).hom ⊵ᵣ y ≫ (αᵣ m (o₁ a) y).inv ≫
        m ⊴ᵣ (d₁ a y).hom ≫ (αᵣ m y (o₁ a)).hom := fun a m y ↦ by
    exact S.cross_comp g (le_refl 1) a m y
  refine ⟨fun a m ↦ (MonoidalLeftAction.actionRight P.Obj m).mapIso (i a) ≪≫ d a m ≪≫
    ((MonoidalRightAction.actionLeft R.Obj m).mapIso (j a)).symm, ?_, fun a m ↦ ?_⟩
  swap
  · change (i a).hom ⊵ₗ m ≫ (d a m).hom =
      ((i a).hom ⊵ₗ m ≫ (d a m).hom ≫ m ⊴ᵣ (j a).inv) ≫ m ⊴ᵣ (j a).hom
    simp [← MonoidalRightAction.actionHomRight_comp]
  constructor
  · intro a b f m
    change (G₀.map f).f ⊵ₗ m ≫ (i b).hom ⊵ₗ m ≫ (d b m).hom ≫ m ⊴ᵣ (j b).inv =
      ((i a).hom ⊵ₗ m ≫ (d a m).hom ≫ m ⊴ᵣ (j a).inv) ≫ m ⊴ᵣ (G₁.map f).f
    let p : o₀ a ⟶ o₀ b := (S.obj 0).map f
    let q : o₁ a ⟶ o₁ b := (S.obj 1).map f
    have hi : (G₀.map f).f ≫ (i b).hom = (i a).hom ≫ p := c₀.naturality 0 f
    have hj : (G₁.map f).f ≫ (j b).hom = (j a).hom ≫ q := c₁.naturality 0 f
    have hj' : (j a).inv ≫ (G₁.map f).f = q ≫ (j b).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hj]
    have hn : p ⊵ₗ m ≫ (d b m).hom = (d a m).hom ≫ m ⊴ᵣ q := S.cross_naturality_left g f m
    rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, hi, MonoidalLeftAction.comp_actionHomLeft]
    simp only [Category.assoc, ← MonoidalRightAction.actionHomRight_comp, hj']
    rw [MonoidalRightAction.actionHomRight_comp, reassoc_of% hn]
  · intro a m m' f
    change (G₀.obj a).1 ⊴ₗ f ≫ (i a).hom ⊵ₗ m' ≫ (d a m').hom ≫ m' ⊴ᵣ (j a).inv =
      ((i a).hom ⊵ₗ m ≫ (d a m).hom ≫ m ⊴ᵣ (j a).inv) ≫ f ⊵ᵣ (G₁.obj a).1
    have hn : o₀ a ⊴ₗ f ≫ (d a m').hom = (d a m).hom ≫ f ⊵ᵣ o₁ a :=
      S.cross_naturality_right g a f
    rw [MonoidalLeftAction.action_exchange_assoc, reassoc_of% hn, Category.assoc, Category.assoc,
      ← MonoidalRightAction.action_exchange]
  · intro a x m
    change (i a).hom ⊵ₗ (x ⊙ₗ m) ≫ (d a (x ⊙ₗ m)).hom ≫ (x ⊙ₗ m) ⊴ᵣ (j a).inv =
      (αₗ (G₀.obj a).1 x m).inv ≫ ((G₀.obj a).2.β x).hom ⊵ₗ m ≫ (αₗ x (G₀.obj a).1 m).hom ≫
        x ⊴ₗ ((i a).hom ⊵ₗ m ≫ (d a m).hom ≫ m ⊴ᵣ (j a).inv) ≫
          (BimoduleCategory.middle k x m (G₁.obj a).1).inv
    have hmid : x ⊴ₗ (m ⊴ᵣ (j a).inv) ≫ (BimoduleCategory.middle k x m (G₁.obj a).1).inv =
        (BimoduleCategory.middle k x m (o₁ a)).inv ≫ (x ⊙ₗ m) ⊴ᵣ (j a).inv := by
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq,
        BimoduleCategory.middle_naturality_right]
    have e := congrArg (· ⊵ₗ m) (hβ₀ a x)
    simp only [MonoidalLeftAction.comp_actionHomLeft] at e
    simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc, hmid]
    simp [hl, reassoc_of% e]
  · intro a m y
    change (i a).hom ⊵ₗ (m ⊙ᵣ y) ≫ (d a (m ⊙ᵣ y)).hom ≫ (m ⊙ᵣ y) ⊴ᵣ (j a).inv =
      (BimoduleCategory.middle k (G₀.obj a).1 m y).inv ≫
        ((i a).hom ⊵ₗ m ≫ (d a m).hom ≫ m ⊴ᵣ (j a).inv) ⊵ᵣ y ≫ (αᵣ m (G₁.obj a).1 y).inv ≫
          m ⊴ᵣ ((G₁.obj a).2.β y).hom ≫ (αᵣ m y (G₁.obj a).1).hom
    have hmid : (i a).hom ⊵ₗ (m ⊙ᵣ y) ≫ (BimoduleCategory.middle k (o₀ a) m y).inv =
        (BimoduleCategory.middle k (G₀.obj a).1 m y).inv ≫ ((i a).hom ⊵ₗ m) ⊵ᵣ y := by
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq,
        BimoduleCategory.middle_naturality_left]
    have e : (j a).inv ▷ y ≫ ((G₁.obj a).2.β y).hom = (d₁ a y).hom ≫ y ◁ (j a).inv := by
      rw [← cancel_epi ((j a).hom ▷ y), ← MonoidalCategory.comp_whiskerRight_assoc,
        Iso.hom_inv_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
        reassoc_of% (hβ₁ a y), ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
        MonoidalCategory.whiskerLeft_id, Category.comp_id]
    have e' := congrArg (m ⊴ᵣ ·) e
    simp only [MonoidalRightAction.actionHomRight_comp] at e'
    simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc, hr,
      reassoc_of% hmid]
    have hR : (m ⊴ᵣ (j a).inv) ⊵ᵣ y ≫ (αᵣ m (G₁.obj a).1 y).inv =
        (αᵣ m (o₁ a) y).inv ≫ m ⊴ᵣ ((j a).inv ▷ y) := by
      simp
    rw [reassoc_of% hR, reassoc_of% e']
    simp
  · intro a b m
    let μ₀ : (G₀.obj a).1 ⊗ (G₀.obj b).1 ⟶ (G₀.obj (a ⊗ b)).1 := (μ G₀ a b).f
    let μ₁ : (G₁.obj a).1 ⊗ (G₁.obj b).1 ⟶ (G₁.obj (a ⊗ b)).1 := (μ G₁ a b).f
    change μ₀ ⊵ₗ m ≫ (i (a ⊗ b)).hom ⊵ₗ m ≫ (d (a ⊗ b) m).hom ≫
        m ⊴ᵣ (j (a ⊗ b)).inv =
      (αₗ (G₀.obj a).1 (G₀.obj b).1 m).hom ≫
        (G₀.obj a).1 ⊴ₗ ((i b).hom ⊵ₗ m ≫ (d b m).hom ≫ m ⊴ᵣ (j b).inv) ≫
          (BimoduleCategory.middle k (G₀.obj a).1 m (G₁.obj b).1).inv ≫
            ((i a).hom ⊵ₗ m ≫ (d a m).hom ≫ m ⊴ᵣ (j a).inv) ⊵ᵣ (G₁.obj b).1 ≫
              (αᵣ m (G₁.obj a).1 (G₁.obj b).1).inv ≫ m ⊴ᵣ μ₁
    let p : o₀ a ⊗ o₀ b ⟶ o₀ (a ⊗ b) := (S.μ 0 a b).hom
    let q : o₁ a ⊗ o₁ b ⟶ o₁ (a ⊗ b) := (S.μ 1 a b).hom
    have hi : ((i a).hom ⊗ₘ (i b).hom) ≫ p = μ₀ ≫ (i (a ⊗ b)).hom := by
      refine Eq.trans ?_ (c₀.iso_μ 0 a b)
      rw [tensorHom_def]
      exact congrArg (fun t ↦ ((i a).hom ▷ _ ≫ _ ◁ (i b).hom) ≫ t) (Category.id_comp p).symm
    have hj : ((j a).hom ⊗ₘ (j b).hom) ≫ q = μ₁ ≫ (j (a ⊗ b)).hom := by
      refine Eq.trans ?_ (c₁.iso_μ 0 a b)
      rw [tensorHom_def]
      exact congrArg (fun t ↦ ((j a).hom ▷ _ ≫ _ ◁ (j b).hom) ≫ t) (Category.id_comp q).symm
    have hj' : q ≫ (j (a ⊗ b)).inv = ((j a).inv ⊗ₘ (j b).inv) ≫ μ₁ := by
      rw [Iso.comp_inv_eq]
      rw [Category.assoc, ← hj, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Iso.inv_hom_id,
        id_tensorHom_id, Category.id_comp]
    have ht : p ⊵ₗ m ≫ (d (a ⊗ b) m).hom = (αₗ (o₀ a) (o₀ b) m).hom ≫
        o₀ a ⊴ₗ (d b m).hom ≫ (BimoduleCategory.middle k (o₀ a) m (o₁ b)).inv ≫
          (d a m).hom ⊵ᵣ o₁ b ≫ (αᵣ m (o₁ a) (o₁ b)).inv ≫ m ⊴ᵣ q := S.cross_tensor g a b m
    have hmid : (G₀.obj a).1 ⊴ₗ (m ⊴ᵣ (j b).inv) ≫
          (BimoduleCategory.middle k (G₀.obj a).1 m (G₁.obj b).1).inv =
        (BimoduleCategory.middle k (G₀.obj a).1 m (o₁ b)).inv ≫
          ((G₀.obj a).1 ⊙ₗ m) ⊴ᵣ (j b).inv := by
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq,
        BimoduleCategory.middle_naturality_right]
    have hmid' : (i a).hom ⊵ₗ (m ⊙ᵣ o₁ b) ≫ (BimoduleCategory.middle k (o₀ a) m (o₁ b)).inv =
        (BimoduleCategory.middle k (G₀.obj a).1 m (o₁ b)).inv ≫
          ((i a).hom ⊵ₗ m) ⊵ᵣ o₁ b := by
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq,
        BimoduleCategory.middle_naturality_left]
    have hR : (αᵣ m (o₁ a) (o₁ b)).inv ≫ m ⊴ᵣ ((j a).inv ⊗ₘ (j b).inv) =
        (m ⊴ᵣ (j a).inv) ⊵ᵣ o₁ b ≫ (m ⊙ᵣ (G₁.obj a).1) ⊴ᵣ (j b).inv ≫
          (αᵣ m (G₁.obj a).1 (G₁.obj b).1).inv := by
      simp [tensorHom_def]
    have hx : ((G₀.obj a).1 ⊙ₗ m) ⊴ᵣ (j b).inv ≫
          ((i a).hom ⊵ₗ m ≫ (d a m).hom ≫ m ⊴ᵣ (j a).inv) ⊵ᵣ (G₁.obj b).1 =
        ((i a).hom ⊵ₗ m ≫ (d a m).hom ≫ m ⊴ᵣ (j a).inv) ⊵ᵣ o₁ b ≫
          (m ⊙ᵣ (G₁.obj a).1) ⊴ᵣ (j b).inv := MonoidalRightAction.action_exchange _ _
    rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, ← hi, MonoidalLeftAction.comp_actionHomLeft]
    simp only [Category.assoc]
    rw [reassoc_of% ht]
    simp only [← MonoidalRightAction.actionHomRight_comp, hj']
    simp only [MonoidalRightAction.actionHomRight_comp, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc]
    rw [reassoc_of% hR, reassoc_of% hmid, reassoc_of% hx]
    simp [tensorHom_def', MonoidalRightAction.comp_actionHomLeft]
    have hL : (αₗ (G₀.obj a).1 (o₀ b) m).inv ≫ ((i a).hom ▷ o₀ b) ⊵ₗ m ≫
        (αₗ (o₀ a) (o₀ b) m).hom = (i a).hom ⊵ₗ (o₀ b ⊙ₗ m) := by
      simp
    rw [reassoc_of% hL, ← MonoidalLeftAction.action_exchange_assoc, reassoc_of% hmid']

end BraidedDualizability.BrTensModel

end
