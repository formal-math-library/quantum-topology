/-
Proper links, and the linking number of a part of a link with the rest.
-/
import Canon.Diagram.Linking

/-!
# Proper link diagrams

An oriented link is proper if every component has an even linking number with the rest of the link.
For such links there is an Arf invariant, and the Jones polynomial does not vanish at `i`.

## Main definitions

* `Published3.sublinkLinking D o S`: the linking number of the components in `S` with the others.
* `Published3.IsProperLink D o`: the link diagram `D` with the orientation `o` is proper.
-/

namespace Published3

open Diagram

/-- The **linking number** `lk (S, L - S)` of a sublink with the rest of the link `L`, read off an
oriented diagram `D` of `L`. The sublink is given by the set `S` of its components, and the number
is the sum of the signs of the crossings at which the sublink passes over the rest.

See more: cdm-vassiliev-book p.43
Convention: the source has two components `A` and `B`; here they may be any two complementary parts of a link. -/
def sublinkLinking (D : PD) (o : D.Orientation) (S : Finset D.Component) : ℤ :=
  ∑ c with D.overComponent c ∈ S ∧ D.underComponent c ∉ S, D.sign o c

/-- The link diagram `D` with the orientation `o` is **proper**: for every component `K` the linking
number `lk (K, L - K)` with the rest of the link, the sum of the linking numbers with the other
components, is even.

See more: standard textbooks -/
def IsProperLink (D : PD) (o : D.Orientation) : Prop :=
  ∀ a, Even (∑ b with b ≠ a, D.linking o a b)

end Published3
