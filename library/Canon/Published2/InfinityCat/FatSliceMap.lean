import Canon.InfinityCat.OverSlice

/-!
# Functoriality of fat slices

A map `F : W ⟶ W'` of simplicial sets carries the simplices of `W` over a diagram `t` to simplices
of `W'` over the diagram `F ∘ t`.

## Main definitions

* `Published2.InfinityCat.altSliceOverMap F h`: the map `W // t ⟶ W' // t'` of fat slices.
-/

universe u

open CategoryTheory SSet InfinityCat

namespace Published2.InfinityCat

variable {Y W W' : SSet.{u}} {t : Y ⟶ W} {t' : Y ⟶ W'}

/-- The map `W // t ⟶ W' // t'` of **fat slices** induced by a map `F : W ⟶ W'` of simplicial sets,
where `t` is a diagram in `W` and `t' = F ∘ t` its image in `W'`.  A simplex of `W // t` is a map
`Δ[n] ◇ Y ⟶ W` that restricts to `t` on `Y`, and it goes to its composite with `F`.  If `t` is a
vertex `x`, this is the map from the fat slice over `x` to the fat slice over `F x`.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.160.
See more: Lurie, Kerodon, Remark 4.6.4.9; proof of Corollary 4.6.4.19 (tags 01KN, 02GL); Riehl, Verity,
The 2-category theory of quasi-categories, arXiv:1306.5144 -/
noncomputable def altSliceOverMap (F : W ⟶ W') (h : t ≫ F = t') :
    altSliceOver t ⟶ altSliceOver t' where
  app n := ↾fun s ↦ ⟨(s.1.1 ≫ F, s.1.2 ≫ F), by rw [← Category.assoc, s.2.1, Category.assoc],
    by rw [← Category.assoc, s.2.2, Category.assoc, h]⟩

end Published2.InfinityCat
