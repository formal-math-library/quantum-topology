import Canon.InfinityCat.CoCartesianSections

/-!
# The strict transport of a coCartesian fibration over the nerve of a category

Let `q : X ⟶ N(I)` be a coCartesian fibration over the nerve of a category.  Its strict transport is
a functor from `I` to simplicial sets whose values are equivalent to the fibres of `q`: an object
`i` goes to the simplicial set of the coCartesian sections of `q` along the nerve of the category of
the objects under `i`.

## Main definitions

* `Published2.strictTransportObj q i`: the value at `i`.
* `Published2.strictTransport q`: the functor from `I` to simplicial sets.
-/

namespace Published2

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

variable {I : Type u} [Category.{u} I] {X : SSet.{u}} (q : X ⟶ nerve I)

/-- The value at `i` of the strict transport of `q : X ⟶ N(I)`: the simplicial set of the
coCartesian sections of `q` along the nerve of the category of the objects under `i`.

See more: Lurie, Kerodon, Section 5.3.1
Convention: `q` is any map, while in the source it is a coCartesian fibration; the sections have a point for parameter. -/
def strictTransportObj (i : I) : ((ihom (nerve (Under i))).obj X ⊗ Δ[0]).Subcomplex :=
  coCartesianSections q (fst (nerve (Under i)) Δ[0] ≫ nerveMap (Under.forget i))

private theorem nerveMap_map_whiskerRight_comp {i j : I} (u : i ⟶ j) :
    nerveMap (Under.map u) ▷ (Δ[0] : SSet.{u}) ≫
        fst (nerve (Under i)) Δ[0] ≫ nerveMap (Under.forget i) =
      fst (nerve (Under j)) Δ[0] ≫ nerveMap (Under.forget j) :=
  whiskerRight_fst_assoc ..

/-- The *strict transport* of a coCartesian fibration `q : X ⟶ N(I)`: the functor from `I` to
simplicial sets that sends `i` to the coCartesian sections of `q` under `i`.  A morphism `i ⟶ j`
acts by composition with the functor that it induces from the category of the objects under `j` to
that of the objects under `i`.

See more: Lurie, Kerodon, Section 5.3.1
Convention: `q` is any map, while in the source it is a coCartesian fibration. -/
def strictTransport : I ⥤ SSet.{u} where
  obj i := strictTransportObj q i
  map u := coCartesianSectionsRestrict q _ (nerveMap (Under.map u)) ≫
    Subcomplex.homOfLE (congrArg (coCartesianSections q) (nerveMap_map_whiskerRight_comp u)).le
  map_id i := by
    refine (cancel_mono (strictTransportObj q i).ι).1 ?_
    change (strictTransportObj q i).ι ≫
      (MonoidalClosed.pre (nerveMap (Under.map (𝟙 i)))).app X ▷ Δ[0] = _
    have h : nerveMap (Under.map (𝟙 i)) = 𝟙 _ := congrArg nerveMap (Under.mapId_eq i)
    simp [h]
  map_comp {i j k} u v := by
    refine (cancel_mono (strictTransportObj q k).ι).1 ?_
    change (strictTransportObj q i).ι ≫
        (MonoidalClosed.pre (nerveMap (Under.map (u ≫ v)))).app X ▷ Δ[0] =
      (strictTransportObj q i).ι ≫ (MonoidalClosed.pre (nerveMap (Under.map u))).app X ▷ Δ[0] ≫
        (MonoidalClosed.pre (nerveMap (Under.map v))).app X ▷ Δ[0]
    have h : nerveMap (Under.map (u ≫ v)) = nerveMap (Under.map v) ≫ nerveMap (Under.map u) :=
      congrArg nerveMap (Under.mapComp_eq u v)
    simp [h]

end

end Published2
