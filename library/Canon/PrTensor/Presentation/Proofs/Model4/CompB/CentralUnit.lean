import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentralLaws
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.UnitExchange

/-!
# Exchanges of central systems at units

The exchanges of a central system are natural in all variables and respect the unit of the acting
category and the units of the collage.

## Main results

* `BraidedDualizability.BrTensModel.CentralSystem.leftExchange_naturality`,
  `BraidedDualizability.BrTensModel.CentralSystem.rightExchange_naturality`: naturality.
* `BraidedDualizability.BrTensModel.CentralSystem.leftExchange_unit`,
  `BraidedDualizability.BrTensModel.CentralSystem.rightExchange_unit`: units of the category.
* `BraidedDualizability.BrTensModel.CentralSystem.leftExchange_leftUnitor`,
  `BraidedDualizability.BrTensModel.CentralSystem.leftExchange_rightUnitor`,
  `BraidedDualizability.BrTensModel.CentralSystem.rightExchange_leftUnitor`,
  `BraidedDualizability.BrTensModel.CentralSystem.rightExchange_rightUnitor`: units of the
  collage.
-/

noncomputable section

open CategoryTheory MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

namespace CentralSystem

variable {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  [Preadditive A] [Linear k A] {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a}
  {B : Collage k Q} (S : CentralSystem B A br) {p q r : Q} (g : p ≤ q) (g' : q ≤ r)

/-- A unit constraint as an isomorphism of the bicategory of the collage. -/
abbrev εArrow (q : Q) : 𝟙 (pointObj B q) ≅ cellArrow ((S.obj q).obj (𝟙_ A)) :=
  arrowIso (S.ε q)

/-- The inverse of the tensor constraint, followed by a unitor. -/
theorem map_leftUnitor_inv_μ (q : Q) :
    (S.obj q).map (λ_ (𝟙_ A)).inv ≫ (S.μ q (𝟙_ A) (𝟙_ A)).inv =
      (S.ε q).inv ≫ (S.ε q).hom ≫ (B.lu le_rfl _).inv ≫
        B.mulRight le_rfl le_rfl (S.ε q).hom ((S.obj q).obj (𝟙_ A)) := by
  rw [Iso.inv_hom_id_assoc, Iso.eq_inv_comp, ← S.μ_lu]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.hom_inv_id, Category.comp_id]

/-- The inverse crossing of the unit of the category is that of the unitors. -/
theorem cross_tensorUnit_inv (X : B.Cell p q g) :
    B.mulLeft g le_rfl X (S.ε q).hom ≫ (S.cross g (𝟙_ A) X).inv =
      (B.ru g X).hom ≫ (B.lu g X).inv ≫ B.mulRight le_rfl g (S.ε p).hom X := by
  rw [Iso.comp_inv_eq]
  simp only [Category.assoc]
  rw [S.cross_tensorUnit, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

/-- The exchange on the left is natural. -/
theorem leftExchange_naturality {a a' b b' : A} (f : a ⟶ a') (e : b ⟶ b') {X X' : B.Cell p q g}
    (φ : X ⟶ X') {Y Y' : B.Cell q r g'} (ψ : Y ⟶ Y') :
    B.mulHom le_rfl (g.trans g') ((S.obj p).map (f ▷ b ≫ a' ◁ e)) (B.mulHom g g' φ ψ) ≫
        (S.leftExchange g g' a' b' X' Y').hom =
      (S.leftExchange g g' a b X Y).hom ≫
        B.mulHom g g' (B.mulHom le_rfl g ((S.obj p).map f) φ)
          (B.mulHom le_rfl g' ((S.obj q).map e) ψ) := by
  have hμ : B.mulHom le_rfl le_rfl ((S.obj p).map f) ((S.obj p).map e) ≫ (S.μ p a' b').hom =
      (S.μ p a b).hom ≫ (S.obj p).map (f ▷ b ≫ a' ◁ e) := by
    rw [Collage.mulHom, Category.assoc, S.μ_naturality_right,
      reassoc_of% (S.μ_naturality_left p f b),
      ← Functor.map_comp]
  have hc : B.mulHom le_rfl g ((S.obj p).map e) φ ≫ (S.cross g b' X').hom =
      (S.cross g b X).hom ≫ B.mulHom g le_rfl φ ((S.obj q).map e) := by
    rw [Collage.mulHom, Category.assoc, S.cross_naturality_right,
      reassoc_of% (S.cross_naturality_left g e X)]
    congr 1
    exact (B.exchange g le_rfl φ ((S.obj q).map e))
  simp only [leftExchange, Iso.trans_hom, Collage.mulIso_hom, Iso.symm_hom, Iso.refl_hom,
    middleIso_hom]
  rw [B.mulHom_comp_assoc, Category.comp_id,
    show (S.obj p).map (f ▷ b ≫ a' ◁ e) ≫ (S.μ p a' b').inv =
      (S.μ p a b).inv ≫ B.mulHom le_rfl le_rfl ((S.obj p).map f) ((S.obj p).map e) from by
      rw [Iso.comp_inv_eq, Category.assoc, hμ, Iso.inv_hom_id_assoc],
    ← Category.id_comp (B.mulHom g g' φ ψ), ← B.mulHom_comp, Category.assoc, Category.assoc]
  congr 1
  exact middleExchange_naturality (B := CollagePoints B) (f := cellArrow ((S.obj p).obj a))
    (f' := cellArrow ((S.obj p).obj a')) ((S.obj p).map f) (g := cellArrow ((S.obj p).obj b))
    (k := cellArrow ((S.obj p).obj b')) ((S.obj p).map e) (h := cellArrow X) (l := cellArrow X') φ
    (g' := cellArrow X) (k' := cellArrow X') φ (h' := cellArrow ((S.obj q).obj b))
    (l' := cellArrow ((S.obj q).obj b')) ((S.obj q).map e) (i := cellArrow Y) (i' := cellArrow Y')
    ψ _ _ hc

/-- The exchange on the right is natural. -/
theorem rightExchange_naturality {a a' b b' : A} {X X' : B.Cell p q g}
    (φ : X ⟶ X') {Y Y' : B.Cell q r g'} (ψ : Y ⟶ Y') (f : a ⟶ a') (e : b ⟶ b') :
    B.mulHom (g.trans g') le_rfl (B.mulHom g g' φ ψ) ((S.obj r).map (f ▷ b ≫ a' ◁ e)) ≫
        (S.rightExchange g g' X' Y' a' b').hom =
      (S.rightExchange g g' X Y a b).hom ≫
        B.mulHom g g' (B.mulHom g le_rfl φ ((S.obj q).map f))
          (B.mulHom g' le_rfl ψ ((S.obj r).map e)) := by
  have hμ : B.mulHom le_rfl le_rfl ((S.obj r).map f) ((S.obj r).map e) ≫ (S.μ r a' b').hom =
      (S.μ r a b).hom ≫ (S.obj r).map (f ▷ b ≫ a' ◁ e) := by
    rw [Collage.mulHom, Category.assoc, S.μ_naturality_right,
      reassoc_of% (S.μ_naturality_left r f b),
      ← Functor.map_comp]
  have hc : B.mulHom g' le_rfl ψ ((S.obj r).map f) ≫ (S.cross g' a' Y').inv =
      (S.cross g' a Y).inv ≫ B.mulHom le_rfl g' ((S.obj q).map f) ψ := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    symm
    rw [Collage.mulHom, Category.assoc, S.cross_naturality_right,
      reassoc_of% (S.cross_naturality_left g' f Y)]
    congr 1
    exact (B.exchange g' le_rfl ψ ((S.obj r).map f))
  simp only [rightExchange, Iso.trans_hom, Collage.mulIso_hom, Iso.symm_hom, Iso.refl_hom,
    middleIso_hom]
  rw [B.mulHom_comp_assoc, Category.comp_id,
    show (S.obj r).map (f ▷ b ≫ a' ◁ e) ≫ (S.μ r a' b').inv =
      (S.μ r a b).inv ≫ B.mulHom le_rfl le_rfl ((S.obj r).map f) ((S.obj r).map e) from by
      rw [Iso.comp_inv_eq, Category.assoc, hμ, Iso.inv_hom_id_assoc],
    ← Category.id_comp (B.mulHom g g' φ ψ), ← B.mulHom_comp, Category.assoc, Category.assoc]
  congr 1
  exact middleExchange_naturality (B := CollagePoints B) (f := cellArrow X) (f' := cellArrow X') φ
    (g := cellArrow Y) (k := cellArrow Y') ψ (h := cellArrow ((S.obj r).obj a))
    (l := cellArrow ((S.obj r).obj a')) ((S.obj r).map f)
    (g' := cellArrow ((S.obj q).obj a)) (k' := cellArrow ((S.obj q).obj a')) ((S.obj q).map f)
    (h' := cellArrow Y) (l' := cellArrow Y') ψ (i := cellArrow ((S.obj r).obj b))
    (i' := cellArrow ((S.obj r).obj b')) ((S.obj r).map e) _ _ hc

/-- Units acting on the left of a composite act on both factors. -/
theorem leftExchange_unit (X : B.Cell p q g) (Y : B.Cell q r g') :
    B.mulRight le_rfl (g.trans g') ((S.obj p).map (λ_ (𝟙_ A)).inv) (B.mul g g' X Y) ≫
        (S.leftExchange g g' (𝟙_ A) (𝟙_ A) X Y).hom ≫
          B.mulHom g g' (B.mulRight le_rfl g (S.ε p).inv X ≫ (B.lu g X).hom)
            (B.mulRight le_rfl g' (S.ε q).inv Y ≫ (B.lu g' Y).hom) =
      B.mulRight le_rfl (g.trans g') (S.ε p).inv _ ≫ (B.lu (g.trans g') (B.mul g g' X Y)).hom := by
  rw [S.leftExchange_hom]
  exact leftMiddle_unit (B := CollagePoints B) (m := cellArrow X) (n := cellArrow Y)
    (S.εArrow p) (S.εArrow q) (S.εArrow p) (S.μArrow p (𝟙_ A) (𝟙_ A))
    ((S.obj p).map (λ_ (𝟙_ A)).inv) (S.cross g (𝟙_ A) X).hom (S.map_leftUnitor_inv_μ p)
    (S.cross_tensorUnit g X)

/-- Units acting on the right of a composite act on both factors. -/
theorem rightExchange_unit (X : B.Cell p q g) (Y : B.Cell q r g') :
    B.mulLeft (g.trans g') le_rfl (B.mul g g' X Y) ((S.obj r).map (λ_ (𝟙_ A)).inv) ≫
        (S.rightExchange g g' X Y (𝟙_ A) (𝟙_ A)).hom ≫
          B.mulHom g g' (B.mulLeft g le_rfl X (S.ε q).inv ≫ (B.ru g X).hom)
            (B.mulLeft g' le_rfl Y (S.ε r).inv ≫ (B.ru g' Y).hom) =
      B.mulLeft (g.trans g') le_rfl _ (S.ε r).inv ≫ (B.ru (g.trans g') (B.mul g g' X Y)).hom := by
  rw [S.rightExchange_hom]
  exact rightMiddle_unit (B := CollagePoints B) (m := cellArrow X) (n := cellArrow Y)
    (S.εArrow r) (S.εArrow q) (S.εArrow r) (S.μArrow r (𝟙_ A) (𝟙_ A))
    ((S.obj r).map (λ_ (𝟙_ A)).inv) (S.cross g' (𝟙_ A) Y).inv (S.map_leftUnitor_inv_μ r)
    (S.cross_tensorUnit_inv g' Y)

/-- The exchange on the left at a unit of the collage on the left, followed by left unitors. -/
theorem leftExchange_leftUnitor (a : A) (X : B.Cell p q g) :
    (S.leftExchange le_rfl g (𝟙_ A) a (B.unit p) X).hom ≫
        B.mulRight le_rfl g
            (B.mulRight le_rfl le_rfl (S.ε p).inv (B.unit p) ≫ (B.lu le_rfl (B.unit p)).hom)
            (B.mul le_rfl g ((S.obj p).obj a) X) ≫
          (B.lu g (B.mul le_rfl g ((S.obj p).obj a) X)).hom =
      B.mulRight le_rfl g ((S.obj p).map (λ_ a).hom) (B.mul le_rfl g (B.unit p) X) ≫
        B.mulLeft le_rfl g ((S.obj p).obj a) (B.lu g X).hom := by
  rw [S.leftExchange_hom, S.cross_unit]
  exact leftMiddle_leftUnitor (B := CollagePoints B) (v := cellArrow ((S.obj p).obj a))
    (n := cellArrow X) (S.εArrow p) (S.μArrow p (𝟙_ A) a) ((S.obj p).map (λ_ a).hom)
    (by
      change B.mulRight le_rfl le_rfl (S.ε p).inv _ ≫ (B.lu le_rfl _).hom = _
      rw [← S.μ_lu, ← B.mulRight_comp_assoc, Iso.inv_hom_id]
      simp [Collage.mulRight]
      rfl)

/-- The exchange on the left at a unit of the collage on the right, followed by right unitors. -/
theorem leftExchange_rightUnitor (a : A) (X : B.Cell p q g) :
    (S.leftExchange g le_rfl a (𝟙_ A) X (B.unit q)).hom ≫
        B.mulLeft g le_rfl (B.mul le_rfl g ((S.obj p).obj a) X)
            (B.mulRight le_rfl le_rfl (S.ε q).inv (B.unit q) ≫ (B.lu le_rfl (B.unit q)).hom) ≫
          (B.ru g (B.mul le_rfl g ((S.obj p).obj a) X)).hom =
      B.mulRight le_rfl g ((S.obj p).map (ρ_ a).hom) (B.mul g le_rfl X (B.unit q)) ≫
        B.mulLeft le_rfl g ((S.obj p).obj a) (B.ru g X).hom := by
  rw [S.leftExchange_hom]
  exact leftMiddle_rightUnitor (B := CollagePoints B) (u := cellArrow ((S.obj p).obj a))
    (m := cellArrow X) (S.εArrow p) (S.εArrow q) (S.μArrow p a (𝟙_ A))
    ((S.obj p).map (ρ_ a).hom) (S.cross g (𝟙_ A) X).hom
    (by
      change B.mulLeft le_rfl le_rfl _ (S.ε p).inv ≫ (B.ru le_rfl _).hom = _
      rw [← S.μ_ru, ← B.mulLeft_comp_assoc, Iso.inv_hom_id]
      simp [Collage.mulLeft]
      rfl)
    (S.cross_tensorUnit g X)

/-- The exchange on the right at a unit of the collage on the left, followed by left unitors. -/
theorem rightExchange_leftUnitor (X : B.Cell p q g) (b : A) :
    (S.rightExchange le_rfl g (B.unit p) X (𝟙_ A) b).hom ≫
        B.mulRight le_rfl g
            (B.mulLeft le_rfl le_rfl (B.unit p) (S.ε p).inv ≫ (B.ru le_rfl (B.unit p)).hom)
            (B.mul g le_rfl X ((S.obj q).obj b)) ≫
          (B.lu g (B.mul g le_rfl X ((S.obj q).obj b))).hom =
      B.mulRight g le_rfl (B.lu g X).hom ((S.obj q).obj (𝟙_ A ⊗ b)) ≫
        B.mulLeft g le_rfl X ((S.obj q).map (λ_ b).hom) := by
  rw [S.rightExchange_hom]
  exact rightMiddle_leftUnitor (B := CollagePoints B) (n := cellArrow X)
    (t := cellArrow ((S.obj q).obj b)) (S.εArrow q) (S.εArrow p) (S.μArrow q (𝟙_ A) b)
    ((S.obj q).map (λ_ b).hom) (S.cross g (𝟙_ A) X).inv
    (by
      change B.mulRight le_rfl le_rfl (S.ε q).inv _ ≫ (B.lu le_rfl _).hom = _
      rw [← S.μ_lu, ← B.mulRight_comp_assoc, Iso.inv_hom_id]
      simp [Collage.mulRight]
      rfl)
    (S.cross_tensorUnit_inv g X)

/-- The exchange on the right at a unit of the collage on the right, followed by right unitors. -/
theorem rightExchange_rightUnitor (X : B.Cell p q g) (b : A) :
    (S.rightExchange g le_rfl X (B.unit q) b (𝟙_ A)).hom ≫
        B.mulLeft g le_rfl (B.mul g le_rfl X ((S.obj q).obj b))
            (B.mulLeft le_rfl le_rfl (B.unit q) (S.ε q).inv ≫ (B.ru le_rfl (B.unit q)).hom) ≫
          (B.ru g (B.mul g le_rfl X ((S.obj q).obj b))).hom =
      B.mulRight g le_rfl (B.ru g X).hom ((S.obj q).obj (b ⊗ 𝟙_ A)) ≫
        B.mulLeft g le_rfl X ((S.obj q).map (ρ_ b).hom) := by
  have h : (S.cross (le_refl q) b (B.unit q)).inv =
      (B.lu le_rfl ((S.obj q).obj b)).hom ≫ (B.ru le_rfl ((S.obj q).obj b)).inv := by
    rw [← Category.comp_id (S.cross _ b _).inv, Iso.inv_comp_eq, S.cross_unit]
    simp
  rw [S.rightExchange_hom, h]
  exact rightMiddle_rightUnitor (B := CollagePoints B) (m := cellArrow X)
    (z := cellArrow ((S.obj q).obj b)) (S.εArrow q) (S.μArrow q b (𝟙_ A))
    ((S.obj q).map (ρ_ b).hom)
    (by
      change B.mulLeft le_rfl le_rfl _ (S.ε q).inv ≫ (B.ru le_rfl _).hom = _
      rw [← S.μ_ru, ← B.mulLeft_comp_assoc, Iso.inv_hom_id]
      simp [Collage.mulLeft]
      rfl)

end CentralSystem

end BraidedDualizability.BrTensModel

end
