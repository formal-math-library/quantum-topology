/-
String nets on the annulus as morphisms of a fusion category.
-/
import Canon.Lemmas.Links2.TensorCat.TubeSimples
import Canon.TensorCat.SplittingFamily

/-!
# Nets on the annulus through simple strands

The space of string nets on the annulus with colours in a semisimple monoidal category, and with the
values `V` and `W` on the two boundary circles, is the direct sum over the simple objects `X` of the
spaces of morphisms from `X ⊗ V` to `W ⊗ X`.

* `Published2.TubeSimples.equiv`: this isomorphism, for any family of simple objects that splits the
  category.
-/

namespace Published2.TubeSimples

open CategoryTheory MonoidalCategory DirectSum TensorCat

universe w v u

open scoped Classical in
/-- **Nets on the annulus through simple strands.**  Let `S` be a splitting family of simple objects
of the linear monoidal category `C`, such as one simple object from each isomorphism class if `C` is
a fusion category over an algebraically closed field.  The direct sum over `j` of the spaces of
morphisms from `S j ⊗ V` to `W ⊗ S j` is isomorphic to the space of string nets on the annulus from
`V` to `W`: a morphism `f` in the summand of `j` goes to the net with the strand `S j` across the
radius and `f` in the rectangle.

See more: muger-subfactors-categories-ii p.30
See more: standard notion (Ocneanu's tube algebra)
Convention: `V` and `W` are any objects; the tube algebra is the case in which both are the sum of the members of `S`, with the strand written on the other side, that is, replaced by its dual. -/
noncomputable def equiv {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {J : Type*}
    {S : J → C} (h : IsSimpleSplittingFamily k S) (V W : C) :
    (⨁ j, (S j ⊗ V ⟶ W ⊗ S j)) ≃ₗ[k] Tube.Hom k V W :=
  .ofBijective (toModule k J _ fun j => Tube.mk k (S j)) (bijective_toModule_tubeMk h.2 V W)

end Published2.TubeSimples
