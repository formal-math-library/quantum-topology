/-
The chain map of an isotopy of link diagrams in Khovanov homology.
-/
import Canon.Khovanov.Homology
import Canon.Khovanov.LabelAt
import Canon.Lemmas.Khovanov.CubeRelabel

/-!
# The chain map of an isotopy of diagrams

An isotopy of the plane between two link diagrams carries the crossings of the first one to those
of the second one, and every smoothing of the first diagram to a smoothing of the second.  The
chain map that it induces between the Khovanov complexes carries along the labels of the circles.

A diagram is given by its code, in which the crossings are numbered and so are the four ends of
strands at a crossing.  The isotopy is recorded by what becomes of the crossings, of the ends and of
the components without crossings.

## Main definitions

* `Published3.Khovanov.CodeIsotopy D D'`: the isotopies from `D` to `D'`;
* `Published3.Khovanov.isotopyMap R φ`: its chain map.
-/

namespace Published3.Khovanov

open Diagram KhovanovB

universe u

/-- An **isotopy of link diagrams**, from the diagram with code `D` to the diagram with code `D'`,
recorded by the isomorphism of codes that it gives: the crossing, the end of a strand at a crossing
and the component without crossings that each of those of `D` becomes.  The isotopy keeps the cyclic
order of the ends at a crossing, so it turns the labels of the four ends by some number of quarter
turns; it carries arcs to arcs and over strands to over strands.

See more: hayden-sundberg-khovanov-homology-exotic p.9
Original citation: Lando, Zvonkin, Graphs on Surfaces and Their Applications.
See more: standard notion (Kawarabayashi, Mohar, Nedela, Zeman, Automorphism groups of maps in linear time,
arXiv:2008.01616, Section 2, eq. (2.1), isomorphisms of maps on the sphere)
Convention: isotopies with the same effect on the crossings, ends and components are not distinguished; a code does not tell which face of the diagram is the unbounded one, so isotopies of the sphere are included. -/
structure CodeIsotopy (D D' : PD) where
  /-- The crossing that a crossing becomes. -/
  crossing : D.Crossing ≃ D'.Crossing
  /-- The end `(c, i)` of a strand becomes the end `(crossing c, i + turn c)`. -/
  turn : D.Crossing → ZMod 4
  /-- The component without crossings that such a component becomes. -/
  loop : Fin D.loops ≃ Fin D'.loops
  /-- The two ends of an arc become the two ends of an arc. -/
  edge_eq : ∀ c i, D'.edge (crossing c, i + turn c) =
    (crossing (D.edge (c, i)).1, (D.edge (c, i)).2 + turn (D.edge (c, i)).1)
  /-- An over strand becomes an over strand. -/
  isOver_eq : ∀ c i, D'.isOver (crossing c, i + turn c) = D.isOver (c, i)

/-- The isotopy `φ` carries the enhanced state `S` of `D` to the enhanced state `S'` of `D'`:
corresponding crossings have the same smoothing, and the circles through corresponding points have
the same label. -/
def CodeIsotopy.Carries {D D' : PD} (φ : CodeIsotopy D D') (S : EnhancedState D)
    (S' : EnhancedState D') : Prop :=
  (∀ c, S'.state (φ.crossing c) = S.state c) ∧
    (∀ c i, S'.labelAt (.inl (φ.crossing c, i + φ.turn c)) = S.labelAt (.inl (c, i))) ∧
    ∀ l, S'.labelAt (.inr (φ.loop l)) = S.labelAt (.inr l)

instance {D D' : PD} (φ : CodeIsotopy D D') (S : EnhancedState D) (S' : EnhancedState D') :
    Decidable (φ.Carries S S') := by
  unfold CodeIsotopy.Carries
  infer_instance

/-- The **chain map of an isotopy** `φ` from the link diagram `D` to the link diagram `D'`.  It
sends the basis vector of an enhanced state of `D` to that of the enhanced state of `D'` to which
the isotopy carries it, with the same smoothings and the same labels of the circles.  There is a
sign: the signs of the differentials depend on the order of the crossings, and an enhanced state
gets the factor `-1` for each pair of crossings with the 1-smoothing whose order is reversed.

See more: hayden-sundberg-khovanov-homology-exotic p.9
Convention: the source leaves out the signs, which are all `1` when the crossings keep their order; a code does not tell which face of the diagram is the unbounded one, so isotopies of the sphere are included. -/
def isotopyMap (R : Type u) [CommRing R] {D D' : PD} (φ : CodeIsotopy D D') :
    (EnhancedState D → R) →ₗ[R] (EnhancedState D' → R) :=
  Matrix.vecMulLinear (Matrix.of fun S S' =>
    if φ.Carries S S' then (CubeRelabel.reorderSign φ.crossing S.state : R) else 0)

end Published3.Khovanov
