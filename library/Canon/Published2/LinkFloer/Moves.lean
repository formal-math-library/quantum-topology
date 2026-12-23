/-
Heegaard moves between diagrams of links with numbered basepoints.
-/
import Canon.Published2.HeegaardStabilisation
import Canon.Published2.LinkFloer.Diagram

/-!
# Moves between diagrams of links

The complex of a Heegaard diagram of a link is a module over a polynomial ring with one variable for
each basepoint `w i`.  To compare the complexes of two diagrams one therefore has to know which
basepoint of one corresponds to which basepoint of the other.  The moves of this file keep the
numbers of the basepoints: isotopies and handleslides leave the basepoints where they are, and
diffeomorphisms and stabilisations carry `w i` to `w i` and `z i` to `z i`.

## Main definitions

* `Published2.LinkFloer.LinkDiagram.AreDiffeomorphic`, `LinkDiagram.IsIsotopic`,
  `LinkDiagram.IsHandleslide`, `LinkDiagram.IsStabilisationAt`, `LinkDiagram.IsStabilisation`: the
  different moves.
* `Published2.LinkFloer.LinkDiagram.IsMove`: one move of any kind.
-/

open Set FloerAnalysis
open scoped Manifold ContDiff

namespace Published2.LinkFloer.LinkDiagram

variable (D D' : LinkDiagram)

/-- The map `f` from the surface of `D` to that of `D'` carries the basepoints of `D` to those of
`D'` with the same numbers. -/
def MatchesBasepoints (f : D.Surface → D'.Surface) : Prop :=
  ∃ h : D.k = D'.k, ∀ i, f (D.w i) = D'.w (Fin.cast h i) ∧ f (D.z i) = D'.z (Fin.cast h i)

/-- The diagrams `D` and `D'` of links are *diffeomorphic*: an orientation-preserving diffeomorphism
of their surfaces carries the lower circles to the lower circles, the upper circles to the upper
circles and every basepoint to the basepoint of the same kind with the same number.

See more: ozsvath-szabo-holomorphic-disks p.6
Convention: circles are compared as sets, without numbers and parametrisation; the surfaces are oriented by their complex structures. -/
def AreDiffeomorphic : Prop :=
  ∃ e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface,
    PointedDiagram.IsPointedDiffeomorphism D.toPointedDiagram D'.toPointedDiagram e ∧
      MatchesBasepoints D D' e

/-- The diagram `D'` of a link is *isotopic* to `D`: it has the same surface with the same numbered
basepoints, and its lower circles are found from those of `D` by an isotopy through disjoint circles
that never meet a basepoint of either kind, and likewise its upper circles.

See more: sarkar-wang-algorithm-heegaard-floer p.3 ; manolescu-ozsvath-sarkar-combinatorial p.10
Convention: two surfaces count as the same when a biholomorphism matches the numbered basepoints; during the isotopy a lower circle may meet an upper circle in any way. -/
def IsIsotopic : Prop :=
  ∃ e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface, MatchesBasepoints D D' e ∧
    IsSmoothCircleIsotopy (range D'.w ∪ range D'.z) (fun i => e ∘ D.lower i) D'.lower ∧
    IsSmoothCircleIsotopy (range D'.w ∪ range D'.z) (fun i => e ∘ D.upper i) D'.upper

/-- The diagram `D'` of a link is found from `D` by a *handleslide*: it has the same surface with
the same numbered basepoints, one of the two families of circles is the same, and in the other one
circle is slid over another one, across a pair of pants that contains no basepoint of either kind.

See more: sarkar-wang-algorithm-heegaard-floer p.3 ; manolescu-ozsvath-sarkar-combinatorial p.10
Convention: two surfaces count as the same when a biholomorphism matches the numbered basepoints. -/
def IsHandleslide : Prop :=
  ∃ e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface, MatchesBasepoints D D' e ∧
    ((range (fun i => range (e ∘ D.lower i)) = range (range ∘ D'.lower) ∧
        IsSmoothHandleslide (range D'.w ∪ range D'.z) (fun i => e ∘ D.upper i) D'.upper) ∨
      (range (fun i => range (e ∘ D.upper i)) = range (range ∘ D'.upper) ∧
        IsSmoothHandleslide (range D'.w ∪ range D'.z) (fun i => e ∘ D.lower i) D'.lower))

/-- The diagram `D'` of a link is a *stabilisation* of `D` *at the point* `p`, which is on no circle
and is no basepoint: it is the connected sum of `D`, at `p`, with a torus carrying a new lower
circle and a new upper circle that meet in one point, and the basepoints keep their numbers.

See more: ozsvath-szabo-holomorphic-disks p.6 ; manolescu-ozsvath-sarkar-combinatorial p.11 -/
def IsStabilisationAt (p : D.Surface) : Prop :=
  ∃ f : OpenPartialHomeomorph D.Surface D'.Surface,
    HeegaardStabilisation.IsSumMap D.toPointedDiagram (range D.z) D'.toPointedDiagram (range D'.z)
      p f ∧ MatchesBasepoints D D' f

/-- The diagram `D'` of a link is a *stabilisation* of `D`, at some point of its surface.

See more: ozsvath-szabo-holomorphic-disks p.6 ; manolescu-ozsvath-sarkar-combinatorial p.11 -/
def IsStabilisation : Prop :=
  ∃ p, IsStabilisationAt D D' p

/-- The diagram `D'` of a link is found from `D` by one *Heegaard move*: an isotopy, a handleslide,
a stabilisation, the reverse of a stabilisation, or a diffeomorphism of diagrams.  The basepoints
keep their numbers.

See more: sarkar-wang-algorithm-heegaard-floer p.3 ; ozsvath-szabo-holomorphic-disks p.6
Convention: a diffeomorphism of diagrams is counted as a move, the sources connecting diagrams up to diffeomorphism. -/
def IsMove : Prop :=
  AreDiffeomorphic D D' ∨ IsIsotopic D D' ∨ IsHandleslide D D' ∨ IsStabilisation D D' ∨
    IsStabilisation D' D

end Published2.LinkFloer.LinkDiagram
