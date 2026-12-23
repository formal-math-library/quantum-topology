/-
A slightly degenerate subcategory as a braided fusion category over super vector spaces.
-/
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.Subcategory
import Canon.Published2.SSubcategory
import Canon.TensorCat.SuperWittGroup

/-!
# The category of a slightly degenerate s-subcategory

A slightly degenerate s-subcategory of a braided fusion category over `sVec` is itself a braided fusion
category over `sVec`.

## Main definitions

* `Published2.SSubcategory.IsSlightlyDegenerate.category`: this category.
-/

universe w v

open CategoryTheory TensorCat

noncomputable section

namespace Published2.SSubcategory

section Lift

variable {k : Type w} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]
  {e : (SuperVec k).1 ⥤ C} [e.Braided] [e.Additive] [e.Linear k] {P : ObjectProperty C}

/-- A slightly degenerate s-subcategory contains the image of `sVec`. -/
theorem IsSlightlyDegenerate.prop_obj (h : IsSlightlyDegenerate k e P) (X : (SuperVec k).1) :
    P (e.obj X) :=
  (h.inf_centralizer_eq.ge _ (e.obj_mem_essImage X)).1

/-- The functor from `sVec` to an s-subcategory is braided. -/
@[reducible]
def IsSlightlyDegenerate.liftBraided [P.IsMonoidal] (h : IsSlightlyDegenerate k e P) :
    (P.lift e h.prop_obj).Braided where
  toMonoidal := liftMonoidal P e h.prop_obj
  braided X Y := P.hom_ext (Functor.LaxBraided.braided X Y)

/-- The image of `sVec` in a slightly degenerate s-subcategory is the Müger centre. -/
theorem IsSlightlyDegenerate.essImage_lift [P.IsMonoidal] (h : IsSlightlyDegenerate k e P) :
    (P.lift e h.prop_obj).essImage = mugerCenter P.FullSubcategory := by
  ext X
  trans (P ⊓ centralizer P) X.obj
  · rw [h.inf_centralizer_eq]
    exact ⟨fun ⟨Y, ⟨i⟩⟩ => ⟨Y, ⟨P.ι.mapIso i⟩⟩, fun ⟨Y, ⟨i⟩⟩ => ⟨Y, ⟨P.isoMk i⟩⟩⟩
  · exact ⟨fun hX Y _ => P.hom_ext (hX.2 _ Y.property),
      fun hX => ⟨X.property, fun Y hY => congrArg P.ι.map (hX ⟨Y, hY⟩ trivial)⟩⟩

end Lift

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]
  {e : (SuperVec k).1 ⥤ C} [e.Braided] [e.Additive] [e.Linear k] {P : ObjectProperty C}

/-- The slightly degenerate s-subcategory `P` of `C` as a **braided fusion category over `sVec`**: the
full subcategory of `C` on `P`, with the sums, multiples, tensor products and braidings of `C`, and the
functor from `sVec` to `P` given by `e`, whose image is the Müger centre.

See more: dno-structure-witt-group p.19 -/
def IsSlightlyDegenerate.category [e.Full] [e.Faithful] (h : IsSlightlyDegenerate k e P) :
    SuperBraidedFusionCat.{w, v} k :=
  have := h.isFusionSubcategory
  have := IsFusionSubcategory.isThickMonoidal k P
  ⟨P.FullSubcategory, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    P.lift e h.prop_obj, h.liftBraided, IsThickMonoidal.isFusion_fullSubcategory k P,
    ⟨P.hom_ext e.map_add⟩, ⟨fun f r => P.hom_ext (e.map_smul r f)⟩,
    ⟨fun f => ⟨e.preimage f.hom, P.hom_ext (e.map_preimage f.hom)⟩⟩,
    ⟨fun h => e.map_injective (congrArg (fun f => f.hom) h)⟩, h.essImage_lift⟩

end Published2.SSubcategory
