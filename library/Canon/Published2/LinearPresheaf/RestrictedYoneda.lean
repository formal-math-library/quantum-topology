/-
The restricted Yoneda functor of linear categories.
-/
import Canon.Lemmas.CategoryTheory.Linear.CauchyCompactProjective

/-!
# The restricted Yoneda functor of linear categories

A linear functor `i : C ⥤ D` turns every object `d` of `D` into the presheaf `c ↦ D(i c, d)` on
`C`.  For the inclusion of a small linear category into its Cauchy completion the presheaves that
arise are the compact projective ones.

## Main definitions

* `Published2.LinearPresheaf.restrictedYoneda k i`: the functor from `D` to the linear presheaves on
  `C`.
* `Published2.LinearPresheaf.cauchyToCompactProjective k C`: the functor from the Cauchy completion
  of `C` to the compact projective linear presheaves on `C`.
-/

universe w v u u'

namespace Published2.LinearPresheaf

open CategoryTheory

/-- The *restricted Yoneda functor* along a `k`-linear functor `i : C ⥤ D`.  It sends an object `d`
of `D` to the linear presheaf on `C` whose value at `c` is the module of morphisms `i c ⟶ d`.

Original citation: Riehl (2014), Categorical homotopy theory, p.203.
See more: Guillou, May, Enriched model categories and presheaf categories, arXiv:1110.3567, Definition
1.10
Convention: in a standard treatment `i` is the inclusion of a full subcategory and the presheaves have values in sets; here the categories are `k`-linear, the values are `k`-modules, and `i` is any linear functor. -/
def restrictedYoneda (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] {D : Type u'} [Category.{v} D] [Preadditive D] [Linear k D] (i : C ⥤ D)
    [i.Additive] [i.Linear k] : D ⥤ Linear.LeftModule k C :=
  Linear.yonedaModule k D ⋙ Linear.pullback k i

/-- The functor from the Cauchy completion of a small `k`-linear category `C` to the compact
projective objects of its free cocompletion, the category of linear presheaves on `C`.  It sends an
object `P` to the presheaf of the morphisms from objects of `C` to `P`.

See more: cooke-excision-skein-categories p.35
Convention: the functor of the equivalence in Proposition 3.26, over a commutative ring `k`. -/
noncomputable def cauchyToCompactProjective (k : Type w) [CommRing k] (C : Type w) [SmallCategory C]
    [Preadditive C] [Linear k C] : cauchyCompletion k C ⥤
      (Linear.IsCompactProjective k (X := Linear.LeftModule k C)).FullSubcategory :=
  (Linear.IsCompactProjective k).lift (restrictedYoneda k (cauchyCompletion.incl k C))
    (cauchyCompletion.isCompactProjective_restrictedYoneda k C)

end Published2.LinearPresheaf
