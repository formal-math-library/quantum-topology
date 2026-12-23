import Canon.PrTensor.Presentation.Proofs.GridPoints.RowPoint
import Canon.PrTensor.Presentation.Proofs.Model.CollageIcon
import Canon.PrTensor.Presentation.Proofs.Model.CollageProductHom

/-!
# Images of points of collages

A morphism of collages sends points to points, functorially, and an icon gives a transformation.

## Main definitions

* `BraidedDualizability.TensModel.CollagePoint.push`: the images of points.
* `BraidedDualizability.TensModel.CollagePoint.pushIcon`: the transformation of an icon.
* `BraidedDualizability.TensModel.CollagePoint.pushObj_comp`: the images under a composite.
-/

universe u

noncomputable section

open CategoryTheory

namespace BraidedDualizability.TensModel.CollagePoint

variable {k : Type u} [Field k] {P : Type} [Preorder P] {B B' B'' : Collage k P}

/-- The image of a point under a morphism of collages. -/
@[simps]
def pushObj (F : CollageHom B B') (e : CollagePoint B) : CollagePoint B' where
  cell i j h := (F.app i j h).obj (e.cell i j h)
  compIso {i j l} h h' := F.μ h h' _ _ ≪≫ (F.app i l (h.trans h')).mapIso (e.compIso h h')
  unitIso i := F.ε i ≪≫ (F.app i i le_rfl).mapIso (e.unitIso i)
  compIso_assoc {i j l p} h h' h'' := by
    rw [← B'.mulHom_id_right, ← B'.mulHom_id_left]
    simp only [Iso.trans_hom, Functor.mapIso_hom]
    rw [B'.mulHom_comp_left_assoc, ← (F.app l p h'').map_id, F.μ_naturality_assoc,
      ← Functor.map_comp, mul_assoc, Functor.map_comp, Functor.map_comp, (F.app l p h'').map_id,
      B'.mulHom_id_right,
      reassoc_of% (F.μ_assoc h h' h'' (e.cell _ _ h) (e.cell _ _ h') (e.cell _ _ h'')),
      B'.mulHom_comp_right_assoc, ← (F.app i j h).map_id, F.μ_naturality_assoc,
      (F.app i j h).map_id, B'.mulHom_id_left]
  compIso_lu {i j} h := by
    rw [← B'.mulHom_id_right]
    simp only [Iso.trans_hom, Functor.mapIso_hom]
    rw [B'.mulHom_comp_left_assoc, ← (F.app i j h).map_id, F.μ_naturality_assoc,
      ← Functor.map_comp, mul_lu, (F.app i j h).map_id, B'.mulHom_id_right]
    exact F.μ_lu h _
  compIso_ru {i j} h := by
    rw [← B'.mulHom_id_left]
    simp only [Iso.trans_hom, Functor.mapIso_hom]
    rw [B'.mulHom_comp_right_assoc, ← (F.app i j h).map_id, F.μ_naturality_assoc,
      ← Functor.map_comp, mul_ru, (F.app i j h).map_id, B'.mulHom_id_left]
    exact F.μ_ru h _

/-- The images of points under a morphism of collages. -/
@[simps]
def push (F : CollageHom B B') : CollagePoint B ⥤ CollagePoint B' where
  obj := pushObj F
  map u :=
    { app := fun i j h => (F.app i j h).map (u.app i j h)
      comp_comm := fun {i j l} h h' => by
        change ((F.μ h h' _ _).hom ≫ (F.app i l (h.trans h')).map _) ≫
            (F.app i l (h.trans h')).map _ =
          B'.mulHom h h' ((F.app i j h).map _) ((F.app j l h').map _) ≫
            (F.μ h h' _ _).hom ≫ (F.app i l (h.trans h')).map _
        rw [F.μ_naturality_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
          u.comp_comm]
      unit_comm := fun i => by
        change ((F.ε i).hom ≫ (F.app i i le_rfl).map _) ≫ (F.app i i le_rfl).map _ =
          (F.ε i).hom ≫ (F.app i i le_rfl).map _
        rw [Category.assoc, ← Functor.map_comp, u.unit_comm] }
  map_id _ := hom_ext fun i j h => (F.app i j h).map_id _
  map_comp _ _ := hom_ext fun i j h => (F.app i j h).map_comp _ _

/-- The transformation of the images of points that an icon gives. -/
@[simps]
def pushIcon {F G : CollageHom B B'} (η : F ⟶ G) : push F ⟶ push G where
  app x :=
    { app := fun i j h => (η.app i j h).app (x.cell i j h)
      comp_comm := fun {i j l} h h' => by
        change ((F.μ h h' _ _).hom ≫ (F.app i l (h.trans h')).map _) ≫
            (η.app i l (h.trans h')).app _ =
          B'.mulHom h h' ((η.app i j h).app _) ((η.app j l h').app _) ≫
            (G.μ h h' _ _).hom ≫ (G.app i l (h.trans h')).map _
        rw [Category.assoc, NatTrans.naturality, reassoc_of% (η.μ_comm h h' _ _)]
        simp only [Collage.mulHom, Category.assoc]
      unit_comm := fun i => by
        change ((F.ε i).hom ≫ (F.app i i le_rfl).map _) ≫ (η.app i i le_rfl).app _ =
          (G.ε i).hom ≫ (G.app i i le_rfl).map _
        rw [Category.assoc, NatTrans.naturality, reassoc_of% (η.ε_comm i)] }
  naturality _ _ u := hom_ext fun i j h => (η.app i j h).naturality (u.app i j h)

/-- Points with the same cells and comparisons are equal. -/
theorem ext_of_comparisons {e e' : CollagePoint B} (h : e.cell = e'.cell)
    (hc : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l), e.compIso h h' ≍ e'.compIso h h')
    (hu : ∀ i, e.unitIso i ≍ e'.unitIso i) : e = e' := by
  obtain ⟨c, μ, ε⟩ := e
  obtain ⟨c', μ', ε'⟩ := e'
  cases h
  obtain rfl : @μ = @μ' := by
    funext i j l h h'
    exact eq_of_heq (hc h h')
  obtain rfl : @ε = @ε' := funext fun i => eq_of_heq (hu i)
  rfl

/-- The image of a point under a composite is the image of its image. -/
theorem pushObj_comp (F : CollageHom B B') (G : CollageHom B' B'') (x : CollagePoint B) :
    pushObj G (pushObj F x) = pushObj (F.comp G) x :=
  ext_of_comparisons rfl
    (fun _ _ => heq_of_eq (Iso.ext ((congrArg (_ ≫ ·) ((G.app _ _ _).map_comp _ _)).trans
      (Category.assoc _ _ _).symm)))
    fun _ => heq_of_eq (Iso.ext ((congrArg (_ ≫ ·) ((G.app _ _ _).map_comp _ _)).trans
      (Category.assoc _ _ _).symm))

/-- The image of a point under the identity is the point. -/
theorem pushObj_id (x : CollagePoint B) : pushObj (CollageHom.id B) x = x :=
  ext_of_comparisons rfl (fun _ _ => heq_of_eq (Iso.ext (Category.id_comp _)))
    fun _ => heq_of_eq (Iso.ext (Category.id_comp _))

end BraidedDualizability.TensModel.CollagePoint
