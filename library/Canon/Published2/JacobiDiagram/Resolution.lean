import Canon.Jacobi.ChordSpace
import Canon.Lemmas.Jacobi.Resolution.Bijective

/-!
# Resolving closed Jacobi diagrams into chord diagrams

By the STU relation a closed Jacobi diagram is a combination of chord diagrams: every trivalent
vertex can be traded for a difference of two diagrams with one vertex less.  Modulo the four-term
relations the result does not depend on the order in which the vertices are resolved, and this
gives the inverse of the map from chord diagrams to closed diagrams.

## Main definition

* `Published2.JacobiDiagram.resolveChords k`: the map from closed diagrams to chord diagrams.
-/

noncomputable section

namespace Published2.JacobiDiagram

open Jacobi

/-- The **resolution of closed Jacobi diagrams into chord diagrams**: the linear map `ρ` from the
space of closed Jacobi diagrams to the space of chord diagrams on a circle modulo the four-term
relations that is inverse to the isomorphism `λ`, which reads a chord diagram as a closed diagram
without trivalent vertices.

Its value on a closed diagram is the combination of chord diagrams obtained by resolving all the
trivalent vertices with the STU relation, in any order.

See more: cdm-vassiliev-book p.135
See more: bar-natan-vassiliev-invariants p.7
Convention: the coefficients are any commutative ring, where the sources have a field of characteristic zero. -/
def resolveChords (k : Type*) [CommRing k] : ClosedSpace k ≃ₗ[k] ChordDiagram.Space k 1 :=
  (LinearEquiv.ofBijective (ofChordSpace k) (ofChordSpace_bijective k)).symm

end Published2.JacobiDiagram

end
