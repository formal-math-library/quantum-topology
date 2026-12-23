import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Snakes
import Canon.PrTensor.Presentation.Proofs.DualLabels.Lift
import Canon.PrTensor.Presentation.Proofs.DualLabels.Zigzag
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Duals over framed objects

Let a monoidal functor go to a category labelled by a sub-4-category `R` with reverses, and let
the images of its objects have frames: identifications with labelled objects, compatible with
the unit and with products, reaching every object of `R`, between which every labelled morphism
lifts. When the zigzags of labelled evaluations and coevaluations have labelled inverses and
every endomorphism over an identity is invertible, every object upstairs has a dual.

* `BraidedDualizability.DualLabels.Labels.exists_exactPairing_of_frames`
-/

universe w' w v' u' u

open CategoryTheory MonoidalCategory PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.DualLabels

section Conjugate

variable {C : Type w} [Category.{w'} C] [MonoidalCategory C] {x y x' y' : C}
  (g : 𝟙_ C ⟶ x ⊗ y) (e : y ⊗ x ⟶ 𝟙_ C) (ix : x ≅ x') (iy : y ≅ y')

/-- The zigzag on the right object of a pair carried along isomorphisms. -/
theorem rightSnake_conj :
    rightSnake (g ≫ (ix.hom ⊗ₘ iy.hom)) ((iy.inv ⊗ₘ ix.inv) ≫ e) =
      iy.inv ≫ rightSnake g e ≫ iy.hom := by
  rw [← Category.assoc iy.inv, ← Iso.comp_inv_eq]
  refine (TensBridge.rightSnake_natural (f := iy.inv) (f' := ix.hom) ?_ ?_).symm
  · simp [tensorHom_def', ← whiskerLeft_comp_assoc]
  · simp [tensorHom_def, ← whiskerLeft_comp]

/-- The zigzag on the left object of a pair carried along isomorphisms. -/
theorem leftSnake_conj :
    leftSnake (g ≫ (ix.hom ⊗ₘ iy.hom)) ((iy.inv ⊗ₘ ix.inv) ≫ e) =
      ix.inv ≫ leftSnake g e ≫ ix.hom := by
  rw [Iso.eq_inv_comp]
  refine TensBridge.leftSnake_natural (f := iy.inv) (f' := ix.hom) ?_ ?_
  · simp [tensorHom_def', ← whiskerLeft_comp_assoc]
  · simp [tensorHom_def, ← whiskerLeft_comp]

end Conjugate

namespace Labels

variable {k : Type u} [Field k] {R : SubBrTens k} {C : Type w} [Category.{w'} C]
  [MonoidalCategory C] (L : Labels R C) (hR : HasBopCells R) {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] [BraidedCategory D] (G : D ⥤ C) [G.Monoidal]
  (Fr : ∀ (x : D) (X : R.Obj), (L.obj X ≅ G.obj x) → Prop)

/-- Every object over framed labels has a dual. -/
theorem exists_exactPairing_of_frames
    (hid : ∀ {x : D} (a : x ⟶ x), G.map a = 𝟙 (G.obj x) → IsIso a)
    (hfr : ∀ x, ∃ X i, Fr x X i) (hobj : ∀ X, ∃ x i, Fr x X i)
    (hunit : Fr (𝟙_ D) ⟨BrTensCat.vect k, R.obj_vect⟩
      (L.vectIso.symm ≪≫ Functor.Monoidal.εIso G))
    (htensor : ∀ {x y X Y Z} {i : L.obj X ≅ G.obj x} {j : L.obj Y ≅ G.obj y}, Fr x X i →
      Fr y Y j → ∀ π : BrTensCat.Product X.1 Y.1 Z.1,
        Fr (x ⊗ y) Z ((L.productIso π).symm ≪≫ (i ⊗ᵢ j) ≪≫ Functor.Monoidal.μIso G x y))
    (hmap : ∀ {x y X Y} {i : L.obj X ≅ G.obj x} {j : L.obj Y ≅ G.obj y}, Fr x X i → Fr y Y j →
      ∀ E : R.One X Y, ∃ a : x ⟶ y, G.map a = i.inv ≫ L.arr E ≫ j.hom)
    (hz : ∀ X : R.Obj, ∃ (W W' : R.Obj) (π : BrTensCat.Product X.1 (bopObj hR X).1 W.1)
      (ρ : BrTensCat.Product (bopObj hR X).1 X.1 W'.1) (E : R.One X X)
      (E' : R.One (bopObj hR X) (bopObj hR X)),
      (rightSnake (L.unit hR ρ) (L.counit hR π) ≫ L.arr E = 𝟙 _ ∧
        L.arr E ≫ rightSnake (L.unit hR ρ) (L.counit hR π) = 𝟙 _) ∧
      (leftSnake (L.unit hR ρ) (L.counit hR π) ≫ L.arr E' = 𝟙 _ ∧
        L.arr E' ≫ leftSnake (L.unit hR ρ) (L.counit hR π) = 𝟙 _))
    (x : D) : ∃ y, Nonempty (ExactPairing x y) := by
  obtain ⟨X, i, hi⟩ := hfr x
  obtain ⟨y, j, hj⟩ := hobj (bopObj hR X)
  obtain ⟨W, W', π, ρ, E, E', ⟨hr, hr'⟩, hl, hl'⟩ := hz X
  obtain ⟨g, hg⟩ := hmap hunit (htensor hj hi ρ)
    ⟨_, hR.one_of_toTensCat_eq X.2 R.obj_vect W'.2 (C := coevaluation ρ) rfl⟩
  obtain ⟨e, he⟩ := hmap (htensor hi hj π) hunit
    ⟨_, hR.one_of_toTensCat_eq X.2 W.2 R.obj_vect (C := evaluation π) rfl⟩
  obtain ⟨a, ha⟩ := hmap hi hi E
  obtain ⟨b, hb⟩ := hmap hj hj E'
  have hg' : ε G ≫ G.map g ≫ δ G y x = L.unit hR ρ ≫ (j.hom ⊗ₘ i.hom) := by
    simp [hg, unit]
  have he' : μ G x y ≫ G.map e ≫ η G = (i.inv ⊗ₘ j.inv) ≫ L.counit hR π := by
    simp [he, counit]
  obtain ⟨p⟩ := nonempty_exactPairing_of_lift G (fun a h => hid a h) g e a b
    ⟨by rw [hg', he', rightSnake_conj, ha]; simp only [Category.assoc, Iso.hom_inv_id_assoc,
        reassoc_of% hr, Iso.inv_hom_id],
      by rw [hg', he', rightSnake_conj, ha]; simp only [Category.assoc, Iso.hom_inv_id_assoc,
        reassoc_of% hr', Iso.inv_hom_id]⟩
    ⟨by rw [hg', he', leftSnake_conj, hb]; simp only [Category.assoc, Iso.hom_inv_id_assoc,
        reassoc_of% hl, Iso.inv_hom_id],
      by rw [hg', he', leftSnake_conj, hb]; simp only [Category.assoc, Iso.hom_inv_id_assoc,
        reassoc_of% hl', Iso.inv_hom_id]⟩
  exact ⟨y, ⟨@BraidedCategory.exactPairing_swap _ _ _ _ y x p⟩⟩

end Labels

end BraidedDualizability.DualLabels
