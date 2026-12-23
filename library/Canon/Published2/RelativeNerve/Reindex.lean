import Canon.Export.Higher.RelativeNerve
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Changing the index category of a relative nerve

The nerve of `I` relative to the restriction of a diagram `F : J ⥤ SSet` along a functor `G : I ⥤ J`
is the base change of the nerve of `J` relative to `F`.

## Main definitions

* `Published2.relativeNerveReindex G F`: the isomorphism with the fibre product.
-/

universe u

open CategoryTheory Simplicial Opposite Export Limits

namespace Published2

variable {I J : Type u} [SmallCategory I] [SmallCategory J]

/-- The map `N_{G ⋙ F}(I) ⟶ N_F(J)` of relative nerves given by a functor `G : I ⥤ J` and a
diagram `F : J ⥤ SSet`. It applies `G` to the chain `i₀ ⟶ ⋯ ⟶ iₙ` of a simplex and keeps the
compatible simplices in the values `F (G i)`. -/
noncomputable def relativeNerveReindexMap (G : I ⥤ J) (F : J ⥤ SSet.{u}) :
    relativeNerve (G ⋙ F) ⟶ relativeNerve F where
  app n := ↾fun s : RelativeNerveSimplex (G ⋙ F) n.unop ↦
    { chain := s.chain ⋙ G
      family := s.family
      compat := s.compat }
  naturality _ _ _ := rfl

private theorem isPullback (G : I ⥤ J) (F : J ⥤ SSet.{u}) :
    IsPullback (relativeNerveReindexMap G F) (relativeNerve.proj (G ⋙ F)) (relativeNerve.proj F)
      (nerveMap G) := by
  refine .of_forall_isPullback_app fun n ↦ ?_
  rw [Types.isPullback_iff]
  refine ⟨rfl, ?_, ?_⟩
  · rintro ⟨c, f, hf⟩ ⟨c', f', hf'⟩ ⟨h, h'⟩
    change c = c' at h'
    subst h'
    injection h with _ h
    obtain rfl : f = f' := h
    rfl
  · rintro ⟨c, f, hf⟩ c' h
    change c = c' ⋙ G at h
    subst h
    exact ⟨⟨c', f, hf⟩, rfl, rfl⟩

/-- The isomorphism of the relative nerve `N_{G ⋙ F}(I)` of a restricted diagram with the fibre
product of `N_F(J)` and `N(I)` over `N(J)`, for a functor `G : I ⥤ J` and a diagram `F : J ⥤ SSet`.
Its first component applies `G` to the chain `i₀ ⟶ ⋯ ⟶ iₙ` of a simplex and keeps the compatible
simplices in the values `F (G i)`, its second component is the projection to `N(I)`.

See more: lurie-htt p.214 -/
noncomputable def relativeNerveReindex (G : I ⥤ J) (F : J ⥤ SSet.{u}) :
    relativeNerve (G ⋙ F) ≅ pullback (relativeNerve.proj F) (nerveMap G) :=
  (isPullback G F).isoPullback

/-- The first component of the isomorphism is the map of relative nerves given by the functor. -/
theorem relativeNerveReindex_hom_comp_fst (G : I ⥤ J) (F : J ⥤ SSet.{u}) :
    (relativeNerveReindex G F).hom ≫ pullback.fst _ _ = relativeNerveReindexMap G F :=
  (isPullback G F).isoPullback_hom_fst

end Published2
