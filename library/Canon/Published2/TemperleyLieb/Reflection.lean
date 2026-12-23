/-
The reflection of Temperley–Lieb diagrams in a horizontal line.
-/
import Canon.TemperleyLieb.Category

/-!
# The reflection of Temperley–Lieb diagrams

* `Published2.TemperleyLieb.reflect δ m n`: the linear map from the morphisms `m ⟶ n` of the
  Temperley–Lieb category to the morphisms `n ⟶ m` that turns every diagram upside down; for `m = n`
  the standard anti-involution of the Temperley–Lieb algebra.
-/

namespace Published2.TemperleyLieb

open TemperleyLiebB

/-- The **reflection** of Temperley–Lieb diagrams: the linear map that sends a diagram with `m`
points on the bottom edge and `n` points on the top edge to its mirror image in a horizontal line,
which has `n` points on the bottom edge and `m` points on the top edge. On the diagrams with `n`
points on both edges it is the antiautomorphism of the Temperley–Lieb algebra that fixes the
generators.

See more: ridout-saint-aubin-temperley-lieb p.13
Convention: the map is linear over the coefficients, as in the source, and not conjugate linear; the source draws the two edges as vertical lines, and it has `m = n`. -/
noncomputable def reflect {k : Type*} [CommRing k] (δ : k) (m n : ℕ) :
    (TLCat.obj k δ m ⟶ TLCat.obj k δ n) →ₗ[k] (TLCat.obj k δ n ⟶ TLCat.obj k δ m) :=
  flipLin

end Published2.TemperleyLieb
