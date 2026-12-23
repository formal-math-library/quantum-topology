/-
The Bruschlinsky group of a space.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Homotopy.Basic

/-!
# The Bruschlinsky group

Two continuous maps from a space `X` to the circle can be multiplied value by value, and the
homotopy class of the product depends only on the homotopy classes of the factors.  The group of
homotopy classes so obtained is the Bruschlinsky group `π¹(X) = [X, S¹]`.

## Main definitions

* `Published2.Bruschlinsky.BruschlinskyGroup X`: the group of homotopy classes.
* `Published2.Bruschlinsky.homotopyClass u`: the class of a map `u` from `X` to the circle.
* `Published2.Bruschlinsky.pullback f`: the homomorphism `[u] ↦ [u ∘ f]` of a continuous map `f`.
-/

noncomputable section

namespace Published2.Bruschlinsky

/-- Homotopy of maps from `X` to the circle, as a congruence for the pointwise product. -/
def homotopyCon (X : Type*) [TopologicalSpace X] : Con C(X, Circle) where
  r := ContinuousMap.Homotopic
  iseqv := ContinuousMap.Homotopic.equivalence
  mul' hu hv := (ContinuousMap.Homotopic.refl
    (⟨fun p => p.1 * p.2, continuous_mul⟩ : C(Circle × Circle, Circle))).comp (hu.prodMk hv)

/-- The **Bruschlinsky group** `π¹(X) = [X, S¹]` of a space `X`: the homotopy classes of the
continuous maps from `X` to the unit circle, where classes are added by multiplying the values of
maps, complex numbers of modulus one.

See more: standard notion (Bruschlinsky, Math. Ann. 109, 1934)
Convention: the group is written additively; maps and homotopies are free, without base points. -/
def BruschlinskyGroup (X : Type*) [TopologicalSpace X] : Type _ :=
  Additive (homotopyCon X).Quotient

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

instance : AddCommGroup (BruschlinskyGroup X) :=
  inferInstanceAs (AddCommGroup (Additive (homotopyCon X).Quotient))

/-- The class of a continuous map `u` from `X` to the unit circle in the Bruschlinsky group of
`X`: its homotopy class.

See more: standard notion (Bruschlinsky, Math. Ann. 109, 1934) -/
def homotopyClass (u : C(X, Circle)) : BruschlinskyGroup X :=
  Additive.ofMul (u : (homotopyCon X).Quotient)

/-- The homomorphism of Bruschlinsky groups that a continuous map `f` from `X` to `Y` induces, in
the opposite direction: the class of a map `u` from `Y` to the circle goes to the class of
`u ∘ f`.

See more: standard notion (Bruschlinsky, Math. Ann. 109, 1934) -/
def pullback (f : C(X, Y)) : BruschlinskyGroup Y →+ BruschlinskyGroup X :=
  MonoidHom.toAdditive ((homotopyCon Y).lift
    ((homotopyCon X).mk'.comp (ContinuousMap.compMonoidHom' f)) fun _ _ h =>
      (homotopyCon X).eq.2 (ContinuousMap.Homotopic.comp h (.refl f)))

end Published2.Bruschlinsky
