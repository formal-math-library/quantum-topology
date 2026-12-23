/-
The full twist of a band of parallel strands as an element of the Temperley–Lieb algebra.
-/
import Canon.Published2.TemperleyLieb.Crossing

/-!
# The full twist in the Temperley–Lieb algebra

When a flat band of `n` framed strands is turned once about its axis, the strands wind around each
other, and the framing of each of them makes a full turn. The Kauffman bracket makes this an element
of the Temperley–Lieb algebra. It is the twist of the ribbon category of framed tangles.

## Main definitions

* `Published2.TemperleyLieb.fullTwist A n`: the full twist of `n` strands.
-/

namespace Published2.TemperleyLieb

open TemperleyLiebB

/-- The **full twist** of a band of `n` parallel framed strands as an element of the Temperley–Lieb
algebra with the loop value `-A² - A⁻²`: the braid `(σ₁ ⋯ σₙ₋₁)ⁿ`, whose crossings are resolved by
the Kauffman bracket, times the factor `-A³` of a full turn of the framing for each strand.

See more: standard textbooks
Convention: the crossing is `A` times the vertical strands plus `A⁻¹` times the cup above the cap, and the framing turns in the same direction as the band. -/
noncomputable def fullTwist {k : Type*} [CommRing k] (A : kˣ) (n : ℕ) : TL k (bracketLoop A) n :=
  (-(A : k) ^ 3) ^ n •
    ((List.finRange (n - 1)).map fun i : Fin (n - 1) =>
      crossing A i (Nat.add_lt_of_lt_sub i.2)).prod ^ n

end Published2.TemperleyLieb
