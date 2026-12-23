/-
Duals over pointed objects with labelled frames.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.Points
import Canon.PrTensor.Presentation.Proofs.DualLabels.Frames
import Canon.PrTensor.Presentation.Proofs.DualLabels.PointProduct

/-!
# Duals over pointed objects with labelled frames

Let a monoidal functor go to a category labelled by a sub-4-category `R` with reverses, and let
its images have pointings, multiplicative up to one scalar. A frame of an object is an
isomorphism from a label that carries the labelled point to a pointing. When frames reach all
objects on both sides and labelled morphisms lift between frames, every object upstairs has a
dual. For this the labels of products are moved by a scalar, which does not change zigzags.

* `BraidedDualizability.DualLabels.rightSnake_scalar`, `leftSnake_scalar`: scalars cancel.
* `BraidedDualizability.DualLabels.Labels.exists_exactPairing_of_pointedFrames`
-/

noncomputable section

universe w v' u' u

open CategoryTheory MonoidalCategory PrTensor
open Functor.LaxMonoidal
open BraidedDualizability.TensBridge (scalarAction scalarAction_natural point_comp_scalarAction
  scalarAction_unit)
open BraidedDualizability.TensBridge.LabelData (tensorPoint)

namespace BraidedDualizability.DualLabels

section Scalars

variable {C : Type w} [Category.{w} C] [MonoidalCategory C] [BraidedCategory C]
  (u : 𝟙_ C ≅ 𝟙_ C)

/-- A scalar acts alike on both sides. -/
theorem rightUnitor_scalar (y : C) :
    (ρ_ y).inv ≫ y ◁ u.hom ≫ (ρ_ y).hom = (scalarAction u y).hom := by
  simp only [scalarAction, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  rw [← braiding_leftUnitor y, BraidedCategory.braiding_naturality_right_assoc]
  simp

/-- Inverse scalars on a unit and a counit cancel in the zigzag on the right object. -/
theorem rightSnake_scalar {x y : C} (g : 𝟙_ C ⟶ x ⊗ y) (e : y ⊗ x ⟶ 𝟙_ C) :
    rightSnake (u.hom ≫ g) (e ≫ u.inv) = rightSnake g e := by
  calc rightSnake (u.hom ≫ g) (e ≫ u.inv)
      = (scalarAction u y).hom ≫ rightSnake g e ≫ (scalarAction u y).inv := by
        rw [← rightUnitor_scalar]
        simp [rightSnake, scalarAction]
    _ = rightSnake g e := by
        rw [← Category.assoc, ← scalarAction_natural u (rightSnake g e), Category.assoc,
          Iso.hom_inv_id, Category.comp_id]

/-- Inverse scalars on a unit and a counit cancel in the zigzag on the left object. -/
theorem leftSnake_scalar {x y : C} (g : 𝟙_ C ⟶ x ⊗ y) (e : y ⊗ x ⟶ 𝟙_ C) :
    leftSnake (u.hom ≫ g) (e ≫ u.inv) = leftSnake g e := by
  calc leftSnake (u.hom ≫ g) (e ≫ u.inv)
      = (scalarAction u x).hom ≫ leftSnake g e ≫ (scalarAction u.symm x).hom := by
        rw [← rightUnitor_scalar u.symm]
        simp [leftSnake, scalarAction]
    _ = leftSnake g e := by
        rw [← Category.assoc, ← scalarAction_natural u (leftSnake g e), Category.assoc]
        simp [scalarAction]

end Scalars

namespace Labels

variable {k : Type u} [Field k] {R : SubBrTens k} {C : Type w} [Category.{w} C]
  [MonoidalCategory C] (L : Labels R C)

/-- Labels with another identification of the unit and products moved by a scalar. -/
abbrev rescale (ν : 𝟙_ C ≅ L.obj ⟨BrTensCat.vect k, R.obj_vect⟩) (t : 𝟙_ C ≅ 𝟙_ C) :
    Labels R C :=
  { L with
    vectIso := ν
    productIso := fun {_ _ Z} π => L.productIso π ≪≫ scalarAction t (L.obj Z)
    productIso_naturality := fun {_ _ X _ _ Y _ _ _ _ F} h => by
      simp only [Iso.trans_hom, reassoc_of% L.productIso_naturality h, Category.assoc]
      rw [scalarAction_natural t (L.arr F)] }

variable (hR : HasBopCells R) {X W W' : R.Obj}
  (ν : 𝟙_ C ≅ L.obj ⟨BrTensCat.vect k, R.obj_vect⟩) (t : 𝟙_ C ≅ 𝟙_ C)

/-- The rescaled unit is a scalar followed by the unit. -/
theorem rescale_unit (ρ : BrTensCat.Product (bopObj hR X).1 X.1 W'.1) :
    (L.rescale ν t).unit hR ρ = (ν ≪≫ L.vectIso.symm ≪≫ t.symm).hom ≫ L.unit hR ρ := by
  simp only [unit, Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  refine congrArg (ν.hom ≫ ·) ?_
  rw [← cancel_epi L.vectIso.hom, Iso.hom_inv_id_assoc]
  have h : ∀ {z : C} (p : 𝟙_ C ⟶ z), p ≫ (scalarAction t z).inv = t.inv ≫ p := fun {z} p => by
    rw [Iso.comp_inv_eq, Category.assoc, point_comp_scalarAction, Iso.inv_hom_id_assoc]
  simpa only [Category.assoc] using congrArg (· ≫ (L.productIso ρ).inv)
    (h (L.vectIso.hom ≫
      L.arr ⟨coevaluation ρ, hR.one_of_toTensCat_eq X.2 R.obj_vect W'.2 rfl⟩))

/-- The rescaled counit is the counit followed by the inverse scalar. -/
theorem rescale_counit (π : BrTensCat.Product X.1 (bopObj hR X).1 W.1) :
    (L.rescale ν t).counit hR π = L.counit hR π ≫ (ν ≪≫ L.vectIso.symm ≪≫ t.symm).inv := by
  simp only [counit, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  refine congrArg ((L.productIso π).hom ≫ ·) ?_
  have h : ∀ {z : C} (e : z ⟶ 𝟙_ C), (scalarAction t z).hom ≫ e = e ≫ t.hom := fun e => by
    rw [← scalarAction_natural t e, scalarAction_unit]
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using congrArg
    (· ≫ L.vectIso.hom ≫ ν.inv)
    (h (L.arr ⟨evaluation π, hR.one_of_toTensCat_eq X.2 W.2 R.obj_vect rfl⟩ ≫ L.vectIso.inv))

variable [BraidedCategory C] {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  [BraidedCategory D] (G : D ⥤ C) [G.Monoidal] (Pt : ∀ x, (𝟙_ C ⟶ G.obj x) → Prop)
  (σ : 𝟙_ C ≅ 𝟙_ C)

/-- **Every object over pointed objects with labelled frames has a dual.** -/
theorem exists_exactPairing_of_pointedFrames
    (hid : ∀ {x : D} (a : x ⟶ x), G.map a = 𝟙 (G.obj x) → IsIso a)
    (hfr : ∀ x, ∃ (X : R.Obj) (i : L.obj X ≅ G.obj x), Pt x (ν.hom ≫ L.point hR X ≫ i.hom))
    (hobj : ∀ X : R.Obj, ∃ (x : D) (i : L.obj X ≅ G.obj x),
      Pt x (ν.hom ≫ L.point hR X ≫ i.hom))
    (hvect : L.point hR ⟨BrTensCat.vect k, R.obj_vect⟩ = 𝟙 _)
    (hunit : Pt (𝟙_ D) (ε G))
    (htensor : ∀ {x y} {p : 𝟙_ C ⟶ G.obj x} {r : 𝟙_ C ⟶ G.obj y}, Pt x p → Pt y r →
      Pt (x ⊗ y) (σ.hom ≫ tensorPoint p r ≫ μ G x y))
    (hmap : ∀ {x y X Y} {i : L.obj X ≅ G.obj x} {j : L.obj Y ≅ G.obj y},
      Pt x (ν.hom ≫ L.point hR X ≫ i.hom) → Pt y (ν.hom ≫ L.point hR Y ≫ j.hom) →
        ∀ E : R.One X Y, ∃ a : x ⟶ y, G.map a = i.inv ≫ L.arr E ≫ j.hom)
    (hz : ∀ X : R.Obj, ∃ (W W' : R.Obj) (π : BrTensCat.Product X.1 (bopObj hR X).1 W.1)
      (ρ : BrTensCat.Product (bopObj hR X).1 X.1 W'.1) (E : R.One X X)
      (E' : R.One (bopObj hR X) (bopObj hR X)),
      (rightSnake (L.unit hR ρ) (L.counit hR π) ≫ L.arr E = 𝟙 _ ∧
        L.arr E ≫ rightSnake (L.unit hR ρ) (L.counit hR π) = 𝟙 _) ∧
      (leftSnake (L.unit hR ρ) (L.counit hR π) ≫ L.arr E' = 𝟙 _ ∧
        L.arr E' ≫ leftSnake (L.unit hR ρ) (L.counit hR π) = 𝟙 _))
    (x : D) : ∃ y, Nonempty (ExactPairing x y) := by
  let V : R.Obj := ⟨BrTensCat.vect k, R.obj_vect⟩
  obtain ⟨U, -⟩ := exists_brRightUnitProduct (BrTensCat.vect k)
  let u : 𝟙_ C ≅ 𝟙_ C := (λ_ (𝟙_ C)).symm ≪≫ (ν ⊗ᵢ ν) ≪≫
    L.productIso (X := V) (Y := V) (Z := V) U ≪≫ ν.symm
  let t : 𝟙_ C ≅ 𝟙_ C := u.symm ≪≫ σ.symm
  let L' := L.rescale ν t
  refine L'.exists_exactPairing_of_frames hR G
    (fun x X i => Pt x (ν.hom ≫ L.point hR X ≫ i.hom)) hid hfr hobj ?_
    (fun {x y X Y Z i j} hx hy π => ?_) (fun {x y X Y i j} hx hy E => hmap hx hy E)
    (fun X => ?_) x
  · simpa [hvect] using hunit
  · have hp : tensorPoint (ν.hom ≫ L.point hR X) (ν.hom ≫ L.point hR Y) ≫
        (L'.productIso π).hom = σ.inv ≫ ν.hom ≫ L.point hR Z := by
      have e : tensorPoint (ν.hom ≫ L.point hR X) (ν.hom ≫ L.point hR Y) ≫
          (L.productIso π).hom = u.hom ≫ ν.hom ≫ L.point hR Z := by
        simp only [tensorPoint, u, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Category.assoc,
          Iso.inv_hom_id_assoc, ← tensorHom_comp_tensorHom, L.point_productIso hR π U]
      simp only [L', Iso.trans_hom, reassoc_of% e]
      rw [← Category.assoc ν.hom, point_comp_scalarAction]
      simp [t]
    have hp' : ν.hom ≫ L.point hR Z ≫ (L'.productIso π).inv =
        σ.hom ≫ tensorPoint (ν.hom ≫ L.point hR X) (ν.hom ≫ L.point hR Y) := by
      rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, hp, Iso.hom_inv_id_assoc]
    refine Eq.mp (congrArg (Pt _) ?_) (htensor hx hy)
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Functor.Monoidal.μIso_hom]
    rw [reassoc_of% hp']
    simp [tensorPoint]
  · obtain ⟨W, W', π, ρ, E, E', h⟩ := hz X
    refine ⟨W, W', π, ρ, E, E', ?_⟩
    simpa only [L', rescale_unit, rescale_counit, rightSnake_scalar, leftSnake_scalar] using h

end Labels

end BraidedDualizability.DualLabels

end
