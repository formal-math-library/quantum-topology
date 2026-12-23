import Canon.PrTensor.Presentation.Proofs.Model.CollageIcon
import Canon.PrTensor.Presentation.Proofs.Model.Level

/-!
# Conjugating morphisms of collages

Given a morphism of collages and natural isomorphisms from its functors to other functors, the
latter carry conjugated comparisons; the isomorphisms form an icon to the new morphism.

## Main definitions

* `BraidedDualizability.TensModel.CollageHom.conj`: the conjugated morphism.
* `BraidedDualizability.TensModel.CollageHom.conjIso`: its isomorphism with the given one.
-/

noncomputable section

open CategoryTheory Limits

namespace BraidedDualizability.TensModel

open Canon

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P] {B B' : Collage k P}

instance Collage.isIso_mulHom {i j l : P} (h : i ≤ j) (h' : j ≤ l) {X X' : B.Cell i j h}
    (f : X ⟶ X') [IsIso f] {Y Y' : B.Cell j l h'} (g : Y ⟶ Y') [IsIso g] :
    IsIso (B.mulHom h h' f g) := by
  unfold Collage.mulHom
  infer_instance

namespace CollageHom

variable (F : CollageHom B B') (G : ∀ i j (h : i ≤ j), B.Cell i j h ⥤ B'.Cell i j h)
  (e : ∀ i j h, F.app i j h ≅ G i j h)

/-- The conjugated comparison for composition. -/
def conjμ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : B.Cell i j h) (Y : B.Cell j l h') :
    B'.mul h h' ((G i j h).obj X) ((G j l h').obj Y) ≅
      (G i l (h.trans h')).obj (B.mul h h' X Y) :=
  (asIso (B'.mulHom h h' ((e i j h).hom.app X) ((e j l h').hom.app Y))).symm ≪≫
    F.μ h h' X Y ≪≫ (e i l (h.trans h')).app (B.mul h h' X Y)

/-- The conjugated comparison commutes with the isomorphisms of functors. -/
@[reassoc]
theorem conjμ_hom {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : B.Cell i j h) (Y : B.Cell j l h') :
    B'.mulHom h h' ((e i j h).hom.app X) ((e j l h').hom.app Y) ≫ (F.conjμ G e h h' X Y).hom =
      (F.μ h h' X Y).hom ≫ (e i l (h.trans h')).hom.app (B.mul h h' X Y) := by
  simp [conjμ]

/-- The morphism with the given functors. -/
def conj : CollageHom B B' where
  app := G
  cocontinuous i j h := (F.cocontinuous i j h).of_iso (e i j h)
  isEquivalence i :=
    have := F.isEquivalence i
    Functor.isEquivalence_of_iso (e i i le_rfl)
  μ := F.conjμ G e
  ε i := F.ε i ≪≫ (e i i le_rfl).app (B.unit i)
  μ_naturality_left {i j l} h h' {X X'} f Y := by
    rw [← Collage.mulHom_id_right,
      ← cancel_epi (B'.mulHom h h' ((e i j h).hom.app X) ((e j l h').hom.app Y)),
      Collage.mulHom_comp_assoc, ← (e i j h).hom.naturality f, Category.comp_id,
      ← Category.id_comp ((e j l h').hom.app Y), ← Collage.mulHom_comp_assoc, conjμ_hom,
      Collage.mulHom_id_right, reassoc_of% (F.μ_naturality_left h h' f Y), Category.id_comp,
      conjμ_hom_assoc, NatTrans.naturality]
  μ_naturality_right {i j l} h h' X {Y Y'} g := by
    rw [← Collage.mulHom_id_left,
      ← cancel_epi (B'.mulHom h h' ((e i j h).hom.app X) ((e j l h').hom.app Y)),
      Collage.mulHom_comp_assoc, ← (e j l h').hom.naturality g, Category.comp_id,
      ← Category.id_comp ((e i j h).hom.app X), ← Collage.mulHom_comp_assoc, conjμ_hom,
      Collage.mulHom_id_left, reassoc_of% (F.μ_naturality_right h h' X g), Category.id_comp,
      conjμ_hom_assoc, NatTrans.naturality]
  μ_assoc {i j l p} h h' h'' X Y Z := by
    rw [← Collage.mulHom_id_right, ← Collage.mulHom_id_left,
      ← cancel_epi (B'.mulHom (h.trans h') h''
        (B'.mulHom h h' ((e i j h).hom.app X) ((e j l h').hom.app Y)) ((e l p h'').hom.app Z)),
      Collage.assoc_naturality_assoc, Collage.mulHom_comp_assoc, Collage.mulHom_comp_assoc,
      conjμ_hom, conjμ_hom, Category.comp_id, Category.comp_id,
      ← Category.id_comp ((e l p h'').hom.app Z), ← Collage.mulHom_comp_assoc, conjμ_hom_assoc,
      ← Category.id_comp ((e i j h).hom.app X), ← Collage.mulHom_comp_assoc, conjμ_hom,
      Collage.mulHom_id_right, Collage.mulHom_id_left, ← NatTrans.naturality,
      reassoc_of% (F.μ_assoc h h' h'' X Y Z)]
  μ_lu {i j} h X := by
    have n : B'.mulHom le_rfl h (𝟙 (B'.unit i)) ((e i j h).hom.app X) ≫
        (B'.lu h ((G i j h).obj X)).hom = (B'.lu h ((F.app i j h).obj X)).hom ≫
          (e i j h).hom.app X := by
      rw [Collage.mulHom_id_left]; exact B'.lu_naturality h _
    rw [← Collage.mulHom_id_right,
      ← cancel_epi (B'.mulHom le_rfl h (𝟙 (B'.unit i)) ((e i j h).hom.app X)), n,
      Collage.mulHom_comp_assoc, Category.id_comp, Category.comp_id, Iso.trans_hom, Iso.app_hom,
      ← Category.id_comp ((e i j h).hom.app X), ← Collage.mulHom_comp_assoc, conjμ_hom_assoc,
      Collage.mulHom_id_right, ← NatTrans.naturality, reassoc_of% (F.μ_lu h X), Category.id_comp]
  μ_ru {i j} h X := by
    have n : B'.mulHom h le_rfl ((e i j h).hom.app X) (𝟙 (B'.unit j)) ≫
        (B'.ru h ((G i j h).obj X)).hom = (B'.ru h ((F.app i j h).obj X)).hom ≫
          (e i j h).hom.app X := by
      rw [Collage.mulHom_id_right]; exact B'.ru_naturality h _
    rw [← Collage.mulHom_id_left,
      ← cancel_epi (B'.mulHom h le_rfl ((e i j h).hom.app X) (𝟙 (B'.unit j))), n,
      Collage.mulHom_comp_assoc, Category.id_comp, Category.comp_id, Iso.trans_hom, Iso.app_hom,
      ← Category.id_comp ((e i j h).hom.app X), ← Collage.mulHom_comp_assoc, conjμ_hom_assoc,
      Collage.mulHom_id_left, ← NatTrans.naturality, reassoc_of% (F.μ_ru h X), Category.id_comp]

/-- The isomorphisms of functors are an icon. -/
def conjIcon : F ⟶ F.conj G e where
  app i j h := (e i j h).hom
  μ_comm h h' X Y := (F.conjμ_hom G e h h' X Y).symm.trans (Category.assoc _ _ _)
  ε_comm _ := rfl

/-- The transported morphism is isomorphic to the given one. -/
def conjIso : F ≅ F.conj G e :=
  isoMk (F.conjIcon G e) (fun i j h ↦ (e i j h).inv) (fun i j h ↦ (e i j h).hom_inv_id)
    fun i j h ↦ (e i j h).inv_hom_id

end CollageHom

end BraidedDualizability.TensModel

end
