/-
Nested cups and caps as morphisms of the Temperley–Lieb category.
-/
import Canon.Lemmas.TemperleyLieb.Rainbow
import Canon.TemperleyLieb.Category

/-!
# Nested cups and caps

Every object `n` of the Temperley–Lieb category is its own dual.  The coevaluation and the
evaluation are the diagrams of `n` nested arcs on the top edge and on the bottom edge.

* `Published2.TemperleyLieb.nestedCup δ n`: the coevaluation.
* `Published2.TemperleyLieb.nestedCap δ n`: the evaluation.
-/

namespace Published2.TemperleyLieb

open TemperleyLiebB

variable {k : Type*} [CommRing k]

/-- The **nested cup** with `n` arcs, a morphism from `0` to `n + n` of the Temperley–Lieb category:
the diagram with no points on the bottom edge whose arcs join the `i`-th point on the top edge from
the left to the `i`-th point from the right.

See more: snyder-tingley-half-twist p.7
See more: hrw-kirby-color-khovanov p.31
Convention: the source has the reflected morphism, the nested cap. -/
noncomputable def nestedCup (δ : k) (n : ℕ) : TLCat.obj k δ 0 ⟶ TLCat.obj k δ (n + n) :=
  (Finsupp.single (Diagram.rainbowCup n) 1 : Diagram 0 (n + n) →₀ k)

/-- The **nested cap** with `n` arcs, a morphism from `n + n` to `0` of the Temperley–Lieb category:
the diagram with no points on the top edge whose arcs join the `i`-th point on the bottom edge from
the left to the `i`-th point from the right.

See more: hrw-kirby-color-khovanov p.31
Convention: the source has dots on the arcs as further morphisms. -/
noncomputable def nestedCap (δ : k) (n : ℕ) : TLCat.obj k δ (n + n) ⟶ TLCat.obj k δ 0 :=
  (Finsupp.single (Diagram.rainbowCap n) 1 : Diagram (n + n) 0 →₀ k)

end Published2.TemperleyLieb
