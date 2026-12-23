/-
Classes of morphisms closed under folding are closed under tensor products.
-/
import Canon.Lemmas.HigherCat.GammaDiagramMonoidal
import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Classes closed under folding

At `⟨1⟩` of a Segal diagram of categories, a class of morphisms with the identities, stable under
composition with isomorphisms and containing the fold of every morphism over `⟨2⟩` with both
images in it is closed under tensor products, so under whiskering.

* `BraidedDualizability.FramedPart.tensor_mem_of_fold`: the tensor products.
* `BraidedDualizability.FramedPart.whiskerRight_mem_of_fold`: the whiskerings.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.Prod HigherCat HigherCat.SegalDiagram

namespace BraidedDualizability.FramedPart

variable {P : SegalGamma ⥤ Cat.{v, u}} (hP : SegalDiagram P)
  (W : MorphismProperty (gammaLevel P 1)) [W.RespectsIso]
  (hW : ∀ {X Y : gammaLevel P 2} (φ : X ⟶ Y),
    W ((gammaPr P (SegalGamma.segalMorphism 2 0)).map φ) →
      W ((gammaPr P (SegalGamma.segalMorphism 2 1)).map φ) → W ((gammaPr P gammaFold).map φ))
include hW

/-- The tensor product of two morphisms of a class closed under folding is in it. -/
theorem tensor_mem_of_fold {x x' y y' : gammaLevel P 1} {f : x ⟶ x'} {g : y ⟶ y'} (hf : W f)
    (hg : W g) : W (hP.tensorFunctor.map (f ×ₘ g)) := by
  obtain ⟨φ, hφ, -⟩ := hP.existsUnique_map (W := hP.lift ![x, y]) (W' := hP.lift ![x', y'])
    (Fin.cons ((hP.fstIso x y).inv ≫ f ≫ (hP.fstIso x' y').hom)
      (Fin.cons ((hP.sndIso x y).inv ≫ g ≫ (hP.sndIso x' y').hom) fun i => i.elim0))
  have h₀ : (hP.fstIso x y).hom ≫ (gammaPr P (SegalGamma.segalMorphism 2 0)).map φ =
      f ≫ (hP.fstIso x' y').hom :=
    (congrArg (_ ≫ ·) (hφ 0)).trans ((hP.fstIso x y).hom_inv_id_assoc _)
  have h₁ : (hP.sndIso x y).hom ≫ (gammaPr P (SegalGamma.segalMorphism 2 1)).map φ =
      g ≫ (hP.sndIso x' y').hom :=
    (congrArg (_ ≫ ·) (hφ 1)).trans ((hP.sndIso x y).hom_inv_id_assoc _)
  have hk := hW φ
    ((W.cancel_left_of_respectsIso (hP.fstIso x y).hom _).1
      (by rw [h₀]; exact (W.cancel_right_of_respectsIso f _).2 hf))
    ((W.cancel_left_of_respectsIso (hP.sndIso x y).hom _).1
      (by rw [h₁]; exact (W.cancel_right_of_respectsIso g _).2 hg))
  let ι : ∀ x y : gammaLevel P 1, hP.tensorFunctor.obj (x, y) ≅
      (gammaPr P gammaFold).obj (hP.lift ![x, y]) := fun x y =>
    hP.foldIso split₂ (hP.fstIso x y) (hP.sndIso x y)
  have e : (ι x y).hom ≫ (gammaPr P gammaFold).map φ =
      hP.tensorFunctor.map (f ×ₘ g) ≫ (ι x' y').hom := by
    change hP.fold split₂ _ _ ≫ _ = _ ≫ hP.fold split₂ _ _
    rw [hP.fold_comp_map, hP.map_comp_fold, h₀, h₁]
  exact (W.cancel_right_of_respectsIso _ (ι x' y').hom).1
    (by rw [← e]; exact (W.cancel_left_of_respectsIso (ι x y).hom _).2 hk)

/-- A class closed under folding is closed under whiskering. -/
theorem whiskerRight_mem_of_fold [W.ContainsIdentities] {x x' : gammaLevel P 1} {f : x ⟶ x'}
    (hf : W f) (z : gammaLevel P 1) :
    letI := hP.monoidalCategory
    W (f ▷ z) :=
  tensor_mem_of_fold hP W hW hf (W.id_mem z)

end BraidedDualizability.FramedPart
