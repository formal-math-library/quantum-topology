import Canon.Published3.Braid.Word
import Mathlib.Algebra.Algebra.Basic

/-!
# Braid words in the Temperley–Lieb algebra

Kauffman resolves a crossing into two pictures without it: the two strands run straight on, or they
turn back. Resolving all crossings of a braid word in this way sends it to an element of the
Temperley–Lieb algebra, and from there to every algebra on which the Temperley–Lieb algebra acts.

## Main definitions

* `Published3.resolveLetter a b e s`: the value `a + b e_i` or `b + a e_i` of the letter `s`.
* `Published3.resolveWord a b e w`: the product of these values over the letters of the word `w`.
-/

namespace Published3

variable {R 𝒜 : Type*} [CommRing R] [Ring 𝒜] [Algebra R 𝒜] {n : ℕ}

/-- The value of one letter of a braid word when its crossing is resolved as in the Kauffman
bracket: `a + b * e i` for the generator `σ i` and `b + a * e i` for its inverse. Here `e i` is an
element of an algebra that stands for the picture in which the strands `i` and `i + 1` turn back,
such as a Temperley–Lieb generator or its matrix in a representation.

See more: ohtsuki-problems-invariants p.94
Convention: the scalars `a` and `b` are the source's `A` and `A⁻¹`; strands are numbered from `0`. -/
def resolveLetter (a b : R) (e : Fin (n - 1) → 𝒜) (s : Fin (n - 1) × Bool) : 𝒜 :=
  if s.2 then a • 1 + b • e s.1 else b • 1 + a • e s.1

/-- The value of a braid word when all its crossings are resolved as in the Kauffman bracket: the
product of the values `resolveLetter a b e s` of its letters `s`, in the order of the word. For
`b = a⁻¹` and elements `e i` with the relations of the Temperley–Lieb algebra for the loop value
`-a² - a⁻²` this is the Jones–Kauffman representation of the braid group.

See more: ohtsuki-problems-invariants p.94 -/
def resolveWord (a b : R) (e : Fin (n - 1) → 𝒜) (w : Braid.Word n) : 𝒜 :=
  (w.map (resolveLetter a b e)).prod

end Published3
