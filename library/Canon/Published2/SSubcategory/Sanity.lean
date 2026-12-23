/-
Tests for slightly degenerate s-subcategories.
-/
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.Subcategory
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Lemmas.TensorCat.WittGroup.FermionSubcategories
import Canon.Published2.SSubcategory

/-!
# Tests for slightly degenerate s-subcategories

* They contain the image of `sVec`, and in a braided fusion category over `sVec` they are the
  s-subcategories whose transparent objects lie in this image.
* The image of `sVec` is an example.  The whole category is one exactly when the image of `sVec` is its
  Müger centre, and a non-degenerate category is none.
* The centralizer of an object that centralizes itself is none, unless the object is in the image of
  `sVec`.
-/

namespace Published2.SSubcategory.Sanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

section General

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]
  {e : (SuperVec k).1 ⥤ C} [e.Braided] [e.Additive] [e.Linear k] {P : ObjectProperty C}

/-- Property. Let `C` be over `sVec`, so that the image of `sVec` is transparent.  The slightly
degenerate s-subcategories are the fusion subcategories that contain this image and whose transparent
objects lie in it. -/
theorem isSlightlyDegenerate_iff (he : e.essImage ≤ mugerCenter C) :
    IsSlightlyDegenerate k e P ↔
      IsFusionSubcategory k P ∧ e.essImage ≤ P ∧ P ⊓ centralizer P ≤ e.essImage :=
  ⟨fun h => ⟨h.isFusionSubcategory, h.inf_centralizer_eq.ge.trans inf_le_left,
    h.inf_centralizer_eq.le⟩, fun ⟨hP, h, h'⟩ => ⟨hP, h'.antisymm (le_inf h fun X hX Y _ =>
      he X hX Y trivial)⟩⟩

/-- Link. The whole category is a slightly degenerate s-subcategory of itself exactly when the image of
`sVec` is its Müger centre. -/
theorem isSlightlyDegenerate_top_iff :
    IsSlightlyDegenerate k e ⊤ ↔ e.essImage = mugerCenter C := by
  refine ⟨fun h => by rw [← h.inf_centralizer_eq, top_inf_eq, mugerCenter], fun h =>
    ⟨{ prop_unit := trivial
       prop_tensor := fun _ _ _ _ => trivial
       of_retract := fun _ _ => trivial
       prop_biprod := fun _ _ _ _ => trivial }, by rw [top_inf_eq, h, mugerCenter]⟩⟩

/-- Example. The image of `sVec` is a slightly degenerate s-subcategory. -/
theorem isSlightlyDegenerate_essImage [e.Full] [e.Faithful] :
    IsSlightlyDegenerate k e e.essImage := by
  have : IsFusion k (SuperVec k).1 := VecG.isFusion
  let _ := IsLocallyFinite.toAbelian k (SuperVec k).1
  have := isThickMonoidal_essImage e
  refine ⟨IsThickMonoidal.isFusionSubcategory k _, inf_eq_left.2 ?_⟩
  rintro X ⟨V, ⟨i⟩⟩ Y ⟨W, ⟨j⟩⟩
  have h : mugerCenter (SuperVec k).1 V := (VecG.mugerCenter_sVec k).ge V trivial
  exact ((Centralize.map e (h W trivial)).of_iso_left i).of_iso_right j

/-- Non-example. The centralizer of an object that centralizes itself and lies outside the image of `sVec`
is not slightly degenerate. -/
theorem not_isSlightlyDegenerate_centralizer {Z : C} (hZ : Centralize Z Z) (hne : ¬ e.essImage Z) :
    ¬ IsSlightlyDegenerate k e (centralizer fun X => X = Z) := fun h =>
  hne (h.inf_centralizer_eq.le _ ⟨fun _ hY => hY ▸ hZ, fun _ hY => (hY Z rfl).symm⟩)

/-- Non-example. A non-degenerate category is no slightly degenerate s-subcategory of itself. -/
theorem not_isSlightlyDegenerate_top [IsAlgClosed k] [e.Full] [e.Faithful]
    (hC : HasTrivialMugerCenter C) : ¬ IsSlightlyDegenerate k e ⊤ := fun h => by
  have : Simple (𝟙_ C) := IsFusion.simple_unit k C
  rw [hasTrivialMugerCenter_iff_forall_simple k] at hC
  obtain ⟨Z, hZ, hs, -, hne⟩ := exists_simple_obj_not_iso_unit e
  obtain ⟨i⟩ := hC Z hs ((isSlightlyDegenerate_top_iff.1 h).le _ hZ)
  exact hne.false i

end General

end Published2.SSubcategory.Sanity
