/-
The encircling operator of the Temperley–Lieb algebra: a tangle together with one simple closed
curve around it.
-/
import Canon.TemperleyLieb.Algebra

/-!
# The encircling operator of the Temperley–Lieb algebra

The Temperley–Lieb algebra on `n` strands at the Kauffman variable `A` is the skein module of
the square with `n` marked points on its upper edge and `n` on its lower edge; in its basis of
crossingless diagrams a closed loop has the value `-A² - A⁻²` and a crossing is `A` times the
two vertical strands plus `A⁻¹` times the cup over the cap. The encircling operator sends a
tangle to the union of the tangle with one simple closed curve around it.

## Main definitions

* `TemperleyLiebB.bracketLoop A`, `TemperleyLiebB.bracketCrossing A i h`: the value of a loop
  and the crossing of two neighbouring strands in the Kauffman bracket.
* `TemperleyLiebB.aroundStrands A n`: the last of `n + 1` strands carried once around the other
  `n` strands.
* `TemperleyLiebB.closeLast δ n`: the closure of the last strand.
* `TemperleyLiebB.encircle A n`: the encircling operator on `n` strands.
-/

namespace TemperleyLiebB

universe u

variable {k : Type u} [CommRing k]

/-- The value of a closed loop in the Kauffman bracket with variable `A`: `-A² - A⁻²`. -/
def bracketLoop (A : kˣ) : k :=
  -(A : k) ^ 2 - ((A⁻¹ : kˣ) : k) ^ 2

/-- The crossing of the strands `i` and `i + 1` in the Temperley–Lieb algebra on `n` strands,
resolved by the Kauffman bracket relation: `A` times the diagram of vertical strands plus `A⁻¹`
times the generator that joins the two strands by an arc below and an arc above. -/
noncomputable def bracketCrossing (A : kˣ) {n : ℕ} (i : ℕ) (h : i + 1 < n) :
    TL k (bracketLoop A) n :=
  (A : k) • (1 : TL k (bracketLoop A) n) + ((A⁻¹ : kˣ) : k) • TL.gen k (bracketLoop A) i h

/-- The last of `n + 1` strands carried once around the other `n` strands and back to its
place: it crosses the strands `n - 1`, …, `0` one after the other, and then crosses them again
in the opposite order, every crossing being the one of the Kauffman bracket. With no other
strand this is the single vertical strand. -/
noncomputable def aroundStrands (A : kˣ) : ∀ n : ℕ, TL k (bracketLoop A) (n + 1)
  | 0 => 1
  | n + 1 =>
    bracketCrossing A n (Nat.lt_succ_self (n + 1)) *
      TL.addStrand k (bracketLoop A) (n + 1) (aroundStrands A n) *
      bracketCrossing A n (Nat.lt_succ_self (n + 1))

/-- The arc with its two ends on the top edge: no bottom point, and two top points joined. -/
def Diagram.arcUp : Diagram 0 2 :=
  ⟨Sum.map _root_.id Fin.rev, by decide⟩

/-- The arc with its two ends on the bottom edge: two bottom points joined, and no top
point. -/
def Diagram.arcDown : Diagram 2 0 :=
  ⟨Sum.map Fin.rev _root_.id, by decide⟩

/-- The closure of the last strand of a combination of diagrams on `n + 1` strands: a vertical
strand is added on the right, and it is joined to the last strand by an arc below the diagram
and by an arc above it; a closed loop gives a factor `δ`. The result is a combination of
diagrams on `n` strands. -/
noncomputable def closeLast (δ : k) (n : ℕ) : TL k δ (n + 1) →ₗ[k] TL k δ n :=
  ((compose δ
        (Finsupp.single ((Diagram.id n).tensor Diagram.arcUp) 1 :
          Diagram n (n + 1 + 1) →₀ k)).comp
      ((compose δ).flip
        (Finsupp.single ((Diagram.id n).tensor Diagram.arcDown) 1 :
          Diagram (n + 1 + 1) n →₀ k))).comp
    (TL.addStrand k δ (n + 1))

/-- The encircling operator `Φ` of the Temperley–Lieb algebra on `n` strands at the Kauffman
variable `A`, the skein module of the square with `n` marked points on the upper edge and `n`
on the lower edge: the linear map that sends the class of a tangle `L` to the class of the
union of `L` with one simple closed curve around it, unknotted and passing in front of the
strands of `L` on the way and behind them on the way back.

On a combination `x` of crossingless diagrams, `Φ x` is obtained by adding a strand to the
right of `x`, carrying this strand once around the `n` upper ends of `x` and closing it; the
crossings are resolved by the Kauffman bracket relation and a closed loop has the value
`-A² - A⁻²`.

Convention: the Temperley–Lieb algebra is taken in its basis of crossingless diagrams, with loop value `-A² - A⁻²`, and the crossings of the curve with the strands are resolved by the bracket relation `A • (two vertical strands) + A⁻¹ • (cup over cap)`; the curve, which the source places at mid-height, is drawn around the upper ends of the strands, to which it slides along the boundary of the thickened square; the coefficients lie in any commutative ring with an invertible element `A`.

See more: le-roots-of-unity p.8
See more: le-roots-of-unity p.7
See more: le-roots-of-unity p.8 -/
noncomputable def encircle (A : kˣ) (n : ℕ) :
    TL k (bracketLoop A) n →ₗ[k] TL k (bracketLoop A) n :=
  (closeLast (bracketLoop A) n).comp
    ((LinearMap.mulLeft k (aroundStrands A n)).comp (TL.addStrand k (bracketLoop A) n))

end TemperleyLiebB
