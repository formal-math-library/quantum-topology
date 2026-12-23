/-
The homomorphism that counts how the loops of a space link a closed curve in Euclidean 3-space.
-/
import Canon.Lemmas.Knot.LinkingHomology

/-!
# Linking numbers with a closed curve as a homomorphism

Let `K` be a closed curve in `ℝ³`, and let a space `X` be mapped to the complement of `K`.  The
linking number of `K` with the image of a loop of `X` depends only on the class of the loop in the
abelianized fundamental group of `X`, and it defines a homomorphism from this group to the integers.

Seen from a point off the curve, `K` subtends a solid angle, which is a number modulo the full solid
angle `4π`.  As the point runs through a loop, the solid angle turns a whole number of times, and
this number is the linking number.  So the linking number is defined for every continuous loop.

## Main definition

* `Published3.linkingHomAlong hK hp f x`: the homomorphism for the closed curve `K`, the map `f` and
  the base point `x`.
-/

noncomputable section

namespace Published3

/-- The **linking homomorphism** of the closed curve `K` in `ℝ³` along a continuous map `f` from a
space `X` to the complement of `K`: the homomorphism from the abelianized fundamental group of `X`,
at the base point `x`, to the integers that sends the class of a loop to the linking number of `K`
with the image of the loop under `f`.  This number is the degree of the map `y ↦ Ω (f y)` on the
loop, where `Ω` is the solid angle that `K` subtends at a point, a continuous function on the
complement of `K` with values modulo `4π`.

Original citation: Rolfsen, Knots and Links.
See more: standard notion (Elhamdadi–Hajij–Istvan, Framed knots, arXiv:1910.10257, Section 3.1, Theorem 3.5;
Cohen, Bundles, Manifolds, and Homotopy)
Convention: the curve is a continuously differentiable map `ℝ → ℝ³` of period `2π`, which may cross itself; the group of integers is written multiplicatively, as `Multiplicative ℤ`; the signs are those of `Knot.lk`. -/
def linkingHomAlong {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K)
    (hp : Function.Periodic K (2 * Real.pi)) {X : Type*} [TopologicalSpace X]
    (f : C(X, ↥(Set.range K)ᶜ)) (x : X) :
    Abelianization (FundamentalGroup X x) →* Multiplicative ℤ :=
  Abelianization.lift ((Knot.linkingHom hK hp (f x)).comp (FundamentalGroup.map f x))

end Published3
