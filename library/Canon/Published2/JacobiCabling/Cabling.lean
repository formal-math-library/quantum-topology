/-
Cabling of Jacobi diagrams along a partial map of the components of skeletons.
-/
import Canon.Jacobi.TangleLift
import Canon.Lemmas.Links2.JacobiCabling.Relations

/-!
# Cabling of Jacobi diagrams

Replacing each component of a skeleton by the components that lie over it sends a Jacobi diagram to
the sum of all its liftings. This respects the relations between diagrams, so that it is a linear
map. Doubling a component and deleting a component are examples.

## Main definition

* `Published2.JacobiCabling.cabling R f hf`: this linear map.
-/

noncomputable section

namespace Published2.JacobiCabling

open Jacobi

/-- The cabling of Jacobi diagrams along a partial map `f` from the components `T` of a skeleton to
the components `S` of another one, each component being of the kind of the one under it: the linear
map that sends the class of a diagram to the sum of the classes of all its liftings. Over a
component of `S` there may be any number of components; when there is none, the diagrams with a leg
on it go to zero.

See more: cdm-vassiliev-book p.273
See more: le-murakami-ohtsuki p.5
See more: bgrt-aarhus-integral-rational p.6 -/
def cabling (R : Type*) [CommRing R] {S T : Type} [Fintype T] [DecidableEq T] {κ : S → SiteKind}
    {ν : T → SiteKind} (f : T → Option S) (hf : ∀ t s, f t = some s → ν t = κ s) :
    TangleSpace R κ →ₗ[R] TangleSpace R ν :=
  TangleSpace.lift (liftSum R ν f) (liftSum_iso R ν hf)
    (fun D v _ _ hij => liftSum_swapSlots R ν D v hij) (liftSum_ihx R ν)
    (liftSum_stu R ν hf) (liftSum_link R ν hf)

end Published2.JacobiCabling

end
