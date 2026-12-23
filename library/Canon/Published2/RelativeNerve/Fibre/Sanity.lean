import Canon.Published2.RelativeNerve.Fibre
import Canon.Published2.RelativeNerve.Reindex

/-!
# Tests for the fibres of a relative nerve

* A simplex of the value is got back from its image, which lies over a constant chain.
* The isomorphism of the fibre with the value is the one that turns the inclusion of the fibre into
  the map of the value.
* Both are compatible with a change of the index category.
-/

namespace Published2.RelativeNerveFibreSanity

universe u

open CategoryTheory Simplicial Opposite Export Limits

variable {I J : Type u} [SmallCategory I] [SmallCategory J]

/-- The image of a simplex `x` has `x` in the place of the whole chain. -/
theorem family_id (F : I ⥤ SSet.{u}) (C : I) (n : SimplexCategory) (x : (F.obj C).obj (op n)) :
    ((relativeNerveOfValue F C).app (op n) x : RelativeNerveSimplex F n).family n (𝟙 n) = x := by
  change (F.obj C).map (𝟙 n).op x = x
  simp

/-- The image of a simplex lies over a constant chain. -/
theorem ofValue_comp_proj (F : I ⥤ SSet.{u}) (C : I) :
    relativeNerveOfValue F C ≫ relativeNerve.proj F = SSet.const (nerveEquiv.symm C) :=
  rfl

/-- The map of the value is the inclusion of the fibre. -/
theorem fibreIso_inv_fst (F : I ⥤ SSet.{u}) (C : I) :
    (relativeNerveFibreIso F C).inv ≫ pullback.fst _ _ = relativeNerveOfValue F C :=
  IsPullback.isoPullback_hom_fst _

/-- The map of the value does not change when the index category does. -/
theorem ofValue_comp_reindex (G : I ⥤ J) (F : J ⥤ SSet.{u}) (C : I) :
    relativeNerveOfValue (G ⋙ F) C ≫ (relativeNerveReindex G F).hom ≫ pullback.fst _ _ =
      relativeNerveOfValue F (G.obj C) := by
  rw [relativeNerveReindex_hom_comp_fst]
  ext n x
  refine RelativeNerveSimplex.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ ?_) HEq.rfl
  change G.map (𝟙 C) = 𝟙 (G.obj C) ≫ 𝟙 (G.obj C) ≫ 𝟙 (G.obj C)
  simp

end Published2.RelativeNerveFibreSanity
