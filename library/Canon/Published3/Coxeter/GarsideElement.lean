/-
The Garside element of an Artin monoid of spherical type.
-/
import Canon.GroupTheory.Coxeter.Parabolic
import Canon.Published3.Coxeter.ArtinMonoid

/-!
# Garside elements of Artin monoids

A finite Coxeter group has a longest element `w₀`.  Its lift `Δ` to the Artin monoid is a common
multiple of all simple elements, and its square is central.

## Main definitions

* `Published3.Coxeter.ArtinMonoid.garsideElement M`: the Garside element `Δ`.
-/

namespace Published3.Coxeter.ArtinMonoid

variable {B : Type*} (M : CoxeterMatrix B)

/-- The **Garside element** `Δ` of the Artin monoid of a Coxeter matrix `M` with a finite Coxeter
group: the simple element `κ(w₀)` of the longest element `w₀`.

See more: paris-braid-groups-artin p.18 -/
noncomputable def garsideElement [Finite M.Group] : ArtinMonoid M :=
  simpleElement M (M.toCoxeterSystem.parabolicLongestElement Set.univ inferInstance)

end Published3.Coxeter.ArtinMonoid
