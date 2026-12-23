/-
The writhe of a framed link in Euclidean 3-space.
-/
import Canon.Knot.PairLinkingNumber
import Canon.Lemmas.Knot.FramedLinking

/-!
# The writhe of a framed link

A framed oriented link `L` in `ℝ³` has a push-off, the copy of `L` moved a little along its
framing.  The writhe of `L` is the linking number of `L` with this copy.  It is the sum of the
framings of the components and of the linking numbers of all ordered pairs of components.

## Main definitions

* `Published2.FramedLinkWrithe.pushOff L ε`: the push-off of the framed link `L` by `ε`.
* `Published2.FramedLinkWrithe.linkingNumber A B`: the linking number of two links.
* `Published2.FramedLinkWrithe.writhe L`: the writhe of the framed link `L`.
-/

open Filter
open scoped Topology

noncomputable section

namespace Published2.FramedLinkWrithe

variable {m n : ℕ}

/-- The **push-off** of the framed link `L` in `ℝ³` by `ε` along its framing: the closed curves
`t ↦ Lᵢ(t) + ε vᵢ(t)`, where `vᵢ` is the framing of the component `Lᵢ`.

See more: ren-willis-khovanov-homology-exotic p.15
Convention: the framing vectors are not normalised, so `ε` is the distance for unit vectors; a negative `ε` moves the link against the framing. -/
def pushOff (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) (ε : ℝ) :
    Fin n → ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun i => L.pushoff i ε

/-- The **linking number** of two disjoint oriented links in `ℝ³`, whose components are the closed
curves `Aᵢ` and `Bⱼ` of period `2π`: the sum of the linking numbers of all components of the first
link with all components of the second.

See more: ren-willis-khovanov-homology-exotic p.15
Convention: the links are smooth and disjoint; for any other maps the summands are the values of `Knot.lk`, the integers nearest to Gauss's integral over `4π`. -/
def linkingNumber (A : Fin m → ℝ → EuclideanSpace ℝ (Fin 3))
    (B : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) : ℤ :=
  ∑ i, ∑ j, Knot.lk (A i) (B j)

/-- The **writhe** `w(L)` of a framed oriented link `L` in `ℝ³`: the linking number of `L` with a
slight push-off of `L` along the framing.  It is the value that the linking number of `L` with its
push-off by `ε` has for all small `ε > 0`.

See more: ren-willis-khovanov-homology-exotic p.15
Convention: the link lies in `ℝ³`, the 3-sphere without a point. -/
def writhe (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) : ℤ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε => linkingNumber L.toFun (pushOff L ε)

end Published2.FramedLinkWrithe
