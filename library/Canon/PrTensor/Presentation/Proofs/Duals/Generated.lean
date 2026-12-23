import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Retract

/-!
# Images of fully faithful cocontinuous functors

The essential image of a fully faithful cocontinuous functor on a cocomplete category is closed
under retracts and colimits. In a locally presentable category with zero morphisms, any given
object is a retract of an object of which a small colimit-dense family consists of retracts, so
one object detects whether a cocontinuous functor factors through such an image.

* `BraidedDualizability.BrTensModel.Duals.essImage_of_retract`
* `BraidedDualizability.BrTensModel.Duals.exists_retracts`
-/

universe v u u'

open CategoryTheory Limits

namespace BraidedDualizability.BrTensModel.Duals

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{v, v} C] {D : Type u'} [Category.{v} D]

/-- The essential image of a fully faithful functor on a cocomplete category is closed under
retracts. -/
theorem essImage_of_retract (H : C ⥤ D) [H.Full] [H.Faithful] {x y : D} (r : Retract y x)
    (h : H.essImage x) : H.essImage y := by
  obtain ⟨a, ⟨i⟩⟩ := h
  let e : a ⟶ a := H.preimage (i.hom ≫ r.r ≫ r.i ≫ i.inv)
  have he : e ≫ e = e := H.map_injective (by simp [e])
  let p := coequalizer.π (𝟙 a) e
  let s : coequalizer (𝟙 a) e ⟶ a := coequalizer.desc e (by simp [he])
  have hps : p ≫ s = e := coequalizer.π_desc _ _
  have hep : e ≫ p = p := (coequalizer.condition (𝟙 a) e).symm.trans (Category.id_comp _)
  have hsp : s ≫ p = 𝟙 _ := coequalizer.hom_ext (by
    rw [← Category.assoc, hps, hep, Category.comp_id])
  exact ⟨_, ⟨{
    hom := H.map s ≫ i.hom ≫ r.r
    inv := r.i ≫ i.inv ≫ H.map p
    hom_inv_id := by
      have h : H.map e = i.hom ≫ r.r ≫ r.i ≫ i.inv := H.map_preimage _
      simp only [Category.assoc, ← reassoc_of% h, ← H.map_comp, hep, hsp, H.map_id]
    inv_hom_id := by
      simp [← H.map_comp_assoc, hps, e] }⟩⟩

/-- Given an object, there is one of which it is a retract such that a fully faithful
cocontinuous functor reaches all values of a cocontinuous functor as soon as it reaches the value
there. -/
theorem exists_retracts [IsLocallyPresentable.{v} C] [HasZeroMorphisms C]
    [HasBinaryBiproducts C] (u₀ : C) :
    ∃ s : C, Nonempty (Retract u₀ s) ∧ ∀ {E : Type u'} [Category.{v} E] (H J : C ⥤ E)
      [H.Full] [H.Faithful] [PreservesColimitsOfSize.{v, v} H]
      [PreservesColimitsOfSize.{v, v} J], H.essImage (J.obj s) → ∀ z, H.essImage (J.obj z) := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} C
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_small_generator C κ
  let f : Shrink.{v} (Subtype P) → C := fun i => ((equivShrink _).symm i).1
  refine ⟨∐ f ⊞ u₀, ⟨{ i := biprod.inr, r := biprod.snd }⟩, fun {E} _ H J _ _ _ _ hs z => ?_⟩
  have hP' : ∀ x, P x → H.essImage (J.obj x) := fun x hx => by
    let b := equivShrink (Subtype P) ⟨x, hx⟩
    have e : f b = x := by simp [f, b]
    have r : Retract (f b) (∐ f ⊞ u₀) :=
      { i := Sigma.ι f b ≫ biprod.inl
        r := biprod.fst ≫ retraction (Sigma.ι f b) }
    exact e ▸ essImage_of_retract H (r.map J) hs
  obtain ⟨I, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape z
  have hK : ∀ j, H.essImage ((p.diag ⋙ J).obj j) := fun j => hP' _ (p.prop_diag_obj j)
  let K := Functor.essImage.liftFunctor (p.diag ⋙ J) H hK
  refine ⟨colimit K, ⟨?_⟩⟩
  exact (isColimitOfPreserves H (colimit.isColimit K)).coconePointsIsoOfNatIso
    (isColimitOfPreserves J p.isColimit) (Functor.essImage.liftFunctorCompIso _ _ _)

end BraidedDualizability.BrTensModel.Duals
