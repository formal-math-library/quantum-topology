/-
The transmissions and the truncation in a cycle of the orbit counting algorithm.
-/
import Canon.Published3.OrbitCounting.IntervalPairing
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Logic.Relation

/-!
# The end of a cycle of the orbit counting algorithm

The orbit counting algorithm of Agol, Hass and Thurston goes through its modifications again and
again.  At the end of each cycle the other pairings slide along a pairing with a maximal range, and
this pairing is then truncated.

## Main definitions

* `Published3.OrbitCounting.IsTransmitted g h k`: `k` is the result of all possible transmissions of
  `h` by `g`.
* `Published3.OrbitCounting.IsCycleEnd P Q`: the end of a cycle turns the pairings `P` into the
  pairings `Q`.
-/

namespace Published3.OrbitCounting

/-- The pairing `k` results from `h` by **all possible transmissions** by the pairing `g`: the
higher interval of `h`, which is its range, slides along `g` as long as it is contained in the range
of `g`. After a slide the other interval may be the higher one, and then it slides in its turn, so
both intervals move down as far as possible.

See more: lackenby-algorithms-3-manifold-theory p.23
Convention: if the range of `h` is not contained in the range of `g`, no transmission is possible, and `k` is `h` itself; there is no `k` if the transmissions never end, as for an empty pairing `h`, which the source does not have, or for a restriction `g` of the identity. -/
def IsTransmitted (g h k : IntervalPairing) : Prop :=
  Relation.ReflTransGen (fun a b => a.range ⊆ g.range ∧ b = g.transmit a) h k ∧
    ¬k.range ⊆ g.range

/-- The **end of a cycle of the orbit counting algorithm**, its transmissions and its truncation.
It takes a maximal pairing `g`, which reaches the greatest number and is the widest among those that
do, and transmits the other pairings by `g` as often as possible.  Then it truncates `g` at the
greatest number `n` that the other pairings reach.  If the whole range of `g` lies above the other
pairings, or if there are none, `g` is eliminated.

See more: standard notion (I. Agol, J. Hass, W. Thurston, The computational complexity of knot genus and spanning area)
Convention: the earlier steps of the cycle, which delete, contract, trim and merge pairings, are not part of it; they leave a pairing `g` that is no restriction of the identity and has disjoint intervals if it reverses the order; the pairings are not empty, as in the source. -/
def IsCycleEnd (P Q : Multiset IntervalPairing) : Prop :=
  ∃ g ∈ P, (∀ h ∈ P, h.high + h.width < g.high + g.width ∨
      h.high + h.width = g.high + g.width ∧ h.width ≤ g.width) ∧
    0 < g.width ∧ g.low < g.high ∧ (g.reversing = true → Disjoint g.domain g.range) ∧
    ∃ R, Multiset.Rel (IsTransmitted g) (P.erase g) R ∧
      ((∃ n, (∃ h ∈ R, n ∈ h.range) ∧ (∀ h ∈ R, ∀ x ∈ h.range, x ≤ n) ∧ g.high ≤ n ∧
          Q = g.truncate n ::ₘ R) ∨
        (∀ h ∈ R, ∀ x ∈ h.range, x < g.high) ∧ Q = R)

end Published3.OrbitCounting
