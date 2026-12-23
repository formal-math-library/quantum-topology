/-
The symbol of a Vassiliev invariant of braids.
-/
import Canon.ChordDiagram.OfSingularBraid

/-!
# The symbol of a Vassiliev invariant of braids

A Vassiliev invariant of order at most `k` takes on a singular braid with `k` double points a value
that only depends on the permutation and on the horizontal chord diagram of the singular braid.

## Main definitions

* `Published2.Braid.IsSymbol s k v W`: the linear map `W` on horizontal chord diagrams is the symbol
  of the invariant `v` of order at most `k` of the braids with permutation `s`.
-/

namespace Published2.Braid

open _root_.Braid ChordDiagram

/-- The linear map `W` on the horizontal chord diagrams on `n` strands is the **symbol** of the
function `v` on braids with `n` strands, taken as a Vassiliev invariant of order at most `k` of the
braids with the permutation `s`: the extension of `v` by the Vassiliev skein relation takes on every
singular braid with permutation `s` and `k` double points the value of `W` at its chord diagram.

See more: cdm-vassiliev-book p.81
See more: cdm-vassiliev-book p.365
Convention: the source defines symbols for knots, and treats the braids with each permutation alike; values in any module over a commutative ring `R`; only the values of `W` at the diagrams with `k` chords matter, and they are zero if `v` has order less than `k`. -/
def IsSymbol {R : Type*} [CommRing R] {n : ℕ} {A : Type*} [AddCommGroup A] [Module R A]
    (s : Equiv.Perm (Fin n)) (k : ℕ) (v : BraidGroup n → A) (W : HorizontalAlgebra R n →ₗ[R] A) :
    Prop :=
  ∀ x : SingularBraidMonoid n, SingularBraidMonoid.toPerm n x = s → x.doublePoints = k →
    W (SingularBraidMonoid.chordDiagram R n x) = skeinExtension v x

end Published2.Braid
