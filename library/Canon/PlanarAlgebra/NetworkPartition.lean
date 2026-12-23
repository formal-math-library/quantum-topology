/-
The partition function of a planar algebra on labelled planar networks.
-/
import Canon.PlanarAlgebra.Basic

/-!
# The partition function of a planar algebra on networks

A planar algebra `P` with a presenting map `Φ` on a set of labels gives a scalar `Z_Φ(N)` for
every labelled planar network `N`: a network whose outer region is unshaded is presented in
`P_0`, a network whose outer region is shaded is put on the right of a straight string and
presented in `P_1`; both algebras of such images are one-dimensional, and `Z_Φ(N)` is the
coordinate of the image on the unit.

## Main definition

* `Planar.partitionFunction Φ N`: the scalar `Z_Φ(N)`. The partition function of formal
  combinations of networks, `PlanarAlgebraB.Presentation.partitionFunction`, takes this value
  at the single network `N`.
-/

universe u v w

namespace Planar

open PlanarAlgebraB

variable {K : Type w} [CommRing K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

open Classical in
/-- The partition function `Z_Φ` of a planar algebra `P`, relative to the presenting map `Φ`, at
the labelled planar network `N`. If the outer region of `N` is unshaded (positively oriented),
`Z_Φ(N)` is the scalar with `Φ(N) = Z_Φ(N) · 1` in `P_0`. If the outer region of `N` is shaded
(negatively oriented), `Z_Φ(N)` is the scalar with `Φ(N') = Z_Φ(N) · 1` in `P_1`, where `N'` is
the tangle on one string made of a straight vertical string with `N` on its right. A network is
a class of planar isotopy, so the value depends on the class only.

In a planar algebra these scalars exist and are unique, the images of closed networks and of
tangles with a straight string being one-dimensional with unit not zero. The definition is made
for every presentation `Φ` of a filtered algebra on labelled tangles.

See more: jones-planar-algebras-i p.22
See more: jones-planar-algebras-i p.22
Convention: the outer region of `N` is shaded (negatively oriented) iff `s` holds and unshaded (positively oriented) otherwise; the value is zero unless exactly one scalar has the stated property, which happens in every planar algebra. -/
noncomputable def partitionFunction (Φ : Presentation K L P incl) {s : Bool}
    (N : TangleB L s 0 0) : K :=
  match s, N with
  | false, N =>
    if h : ∃! c : K, algebraMap K (P 0) c = Φ.toFun 0 (MonoidAlgebra.of K _ N) then
      h.exists.choose
    else 0
  | true, N =>
    if h : ∃! c : K, algebraMap K (P 1) c = Φ.toFun 1 (MonoidAlgebra.of K _ N.addStrandLeft) then
      h.exists.choose
    else 0

end Planar
