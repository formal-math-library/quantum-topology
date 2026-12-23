/-
The crossing of two neighbouring strands as an element of the Temperley–Lieb algebra.
-/
import Canon.TemperleyLieb.Encircle

/-!
# Crossings in the Temperley–Lieb algebra

* `Published2.TemperleyLieb.crossing A i h`: the crossing of the strands `i` and `i + 1` among `n`
  strands, resolved by the Kauffman bracket.
-/

namespace Published2.TemperleyLieb

open TemperleyLiebB

/-- The **crossing** of the strands `i` and `i + 1` among `n` strands as an element of the
Temperley–Lieb algebra with the loop value `-A² - A⁻²`. The Kauffman bracket resolves it: `A` times
the vertical strands plus `A⁻¹` times the diagram in which the two strands are replaced by a cup
above a cap. It is the image of a standard generator of the braid group on `n` strands.

See more: ohtsuki-problems-invariants p.94
Convention: strands are numbered from `0`, so that this is the image of the `σ_{i+1}` of the source; the coefficients lie in any commutative ring with an invertible element `A`. -/
noncomputable def crossing {k : Type*} [CommRing k] (A : kˣ) {n : ℕ} (i : ℕ) (h : i + 1 < n) :
    TL k (bracketLoop A) n :=
  bracketCrossing A i h

end Published2.TemperleyLieb
