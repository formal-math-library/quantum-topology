import Canon.RepresentationTheory.Soergel.Classical.Character
import Canon.RepresentationTheory.Soergel.Classical.TwistedBimodule

/-!
# The normalised isomorphism of a twisted Soergel bimodule

For an element `x` fixed by a diagram automorphism `ι` the indecomposable Soergel bimodule `B_x` is
isomorphic to its twist `B_x^♯`. Lusztig's `φ_x` is the isomorphism in the twisted category whose
trace on the line of maps `B_x → R_x[ℓ(x)]` is one.
-/

universe u

open CategoryTheory Module

namespace ComplementaryLemmas.TwistedBimodule

open scoped GradedBimodule

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [Field k] [AddCommGroup h]
  [Module k h] [Module.Finite k h] {P : M.Realization k h} {W : Type*} [Group W]
  {cs : CoxeterSystem M W}

attribute [local instance] ComplementaryLemmas.GradedTensor.hasFiniteBiproducts

/-- Lusztig's `φ_x : B_x^♯ → B_x`, for `x` fixed by the diagram automorphism `ι`: the multiple of
`φ` with `ε^x_{ℓ(x)}(B_x, φ_x) = 1`, where `X = (B_x, φ)` is any object of the twisted category over
`B_x`. It does not depend on `φ`.

See more: standard textbooks
Convention: `k` is any field and `𝔥` any realization; `x` is fixed by `ι` when `ι` commutes with the action of `x` on `R`. -/
noncomputable def normalised (ι : P.TwistDatum) {x : W}
    (hx : ∀ r, ι.aut.symm (P.polyAction cs x (ι.aut r)) = P.polyAction cs x r)
    (X : (sharp ι).Twisted)
    (_hX : Soergel.IsIndecomposableSoergel cs (gradedBottSamelson P cs) x X.obj.a) :
    (sharp ι).functor.obj X.obj.a ⟶ X.obj.a :=
  standardTrace ι hx (cs.length x) X • X.obj.str

end ComplementaryLemmas.TwistedBimodule
