import Canon.AlgebraicTopology.SimplicialSet.Smooth
import Canon.HigherCat.CoherentNat
import Canon.HigherCat.NFold

/-!
# The Segal localisation of n-uple simplicial spaces

In the injective model structure on n-uple simplicial spaces the cofibrations are the levelwise
monomorphisms and the weak equivalences the levelwise weak homotopy equivalences. Its left
Bousfield localisation at the Segal maps in the `n` directions has the fibrant n-uple Segal spaces
as fibrant objects, and its weak equivalences are the maps that every fibrant n-uple Segal space
sees as weak homotopy equivalences.

## Main definitions

* `Published2.NUpleSegal.IsFibrantSegal X`: `X` is a fibrant n-uple Segal space.
* `Published2.NUpleSegal.IsSegalEquivalence f`: `f` is a weak equivalence of the localisation.
-/

universe u

open CategoryTheory HigherCat

namespace Published2.NUpleSegal

variable {n : ℕ}

/-- A fibrant n-uple Segal space: an n-uple simplicial space that satisfies the Segal condition in
each of its `n` directions and is fibrant in the injective model structure, which means that its
map to the terminal diagram has the right lifting property against the levelwise monomorphisms
that are levelwise weak homotopy equivalences. These are the fibrant objects of the Bousfield
localisation of the injective model structure at the Segal maps.

See more: calaque-scheimbauer-infinity-n-cobordisms p.15 -/
def IsFibrantSegal (X : NUpleSimplicialSpace.{u} n) : Prop :=
  SimplicialPresheaf.injectiveFibrations _ (Limits.terminal.from X) ∧ IsNUpleSegal X

/-- A map `f : A ⟶ B` of n-uple simplicial spaces is a Segal equivalence, that is, a weak
equivalence of the Bousfield localisation at the Segal maps, when for every fibrant n-uple Segal
space `X` precomposition with `f` is a weak homotopy equivalence from the derived mapping space
of maps `B ⟶ X` to that of maps `A ⟶ X`.

See more: grady-pavlov-extended-field-theories-local p.9
See more: calaque-scheimbauer-infinity-n-cobordisms p.15
Convention: derived mapping spaces are the spaces of homotopy coherent natural transformations; `X` has its levels in the universe of those of `A` and `B`. -/
def IsSegalEquivalence {A B : NUpleSimplicialSpace.{u} n} (f : A ⟶ B) : Prop :=
  ∀ X : NUpleSimplicialSpace.{u} n, IsFibrantSegal X → IsWeakEquivalence (coherentNat.precomp f X)

end Published2.NUpleSegal
