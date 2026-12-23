import Canon.Published2.RelativeNerve.Reindex

/-!
# Tests for the change of index category of a relative nerve

* `reindex_comp_fst`, `reindex_comp_snd`: the components of the isomorphism with the fibre product
  are the map that applies the functor to chains, and the projection.
* `reindex_id`, `reindex_comp`: the first component is functorial.
-/

namespace Published2.RelativeNerveReindexSanity

universe u

open CategoryTheory Simplicial Opposite Export Limits

variable {I J K : Type u} [SmallCategory I] [SmallCategory J] [SmallCategory K]

/-- The first component applies the functor to the chain of a simplex and keeps its family. -/
theorem reindex_comp_fst (G : I ⥤ J) (F : J ⥤ SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (s : RelativeNerveSimplex (G ⋙ F) n.unop) :
    ((relativeNerveReindex G F).hom ≫ pullback.fst _ _).app n s =
      (⟨s.chain ⋙ G, s.family, s.compat⟩ : RelativeNerveSimplex F n.unop) :=
  congrArg (fun α ↦ α.app n s) (relativeNerveReindex_hom_comp_fst G F)

/-- The second component is the projection to the nerve. -/
theorem reindex_comp_snd (G : I ⥤ J) (F : J ⥤ SSet.{u}) :
    (relativeNerveReindex G F).hom ≫ pullback.snd _ _ = relativeNerve.proj (G ⋙ F) :=
  IsPullback.isoPullback_hom_snd _

/-- The first component of the identity functor is the identity. -/
theorem reindex_id (F : J ⥤ SSet.{u}) :
    (relativeNerveReindex (𝟭 J) F).hom ≫ pullback.fst _ _ = 𝟙 (relativeNerve F) :=
  relativeNerveReindex_hom_comp_fst _ F

/-- The first component of a composite functor is the composite of the first components. -/
theorem reindex_comp (G : I ⥤ J) (H : J ⥤ K) (F : K ⥤ SSet.{u}) :
    (relativeNerveReindex (G ⋙ H) F).hom ≫ pullback.fst _ _ =
      ((relativeNerveReindex G (H ⋙ F)).hom ≫ pullback.fst _ _) ≫
        (relativeNerveReindex H F).hom ≫ pullback.fst _ _ := by
  simp only [relativeNerveReindex_hom_comp_fst]
  rfl

end Published2.RelativeNerveReindexSanity
