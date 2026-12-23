import Canon.FloerAnalysis.Moves
import Canon.Published2.AmbientIsotopy.Basic

/-!
# Embedded Heegaard diagrams and their moves

A Heegaard diagram is an abstract surface with circles, which determines a three-manifold `M` up to
diffeomorphism, or it lies in `M`.  Here the diagrams lie in `M`, and two of them are compared by
moves inside `M`.

## Main definitions

* `Published2.HeegaardDiagram.EmbeddedDiagram o`: the pointed Heegaard diagrams embedded in the
  oriented three-manifold `(M, o)`.
* `EmbeddedDiagram.IsAmbientIsotopic`, `EmbeddedDiagram.IsCircleMove`,
  `EmbeddedDiagram.IsLocalStabilisation`: the three kinds of moves.
* `EmbeddedDiagram.IsElementaryMove`, `EmbeddedDiagram.IsEmbeddedMove`: a move of any kind, forwards
  and in either direction.
-/

open scoped Manifold ContDiff

open Metric Set

namespace Published2.HeegaardDiagram

/-- A *pointed Heegaard diagram embedded in the oriented three-manifold* `(M, o)`: a pointed diagram
whose surface is smoothly embedded in `M` and divides it into two handlebodies, the lower circles
being attaching circles of one, which bound disjoint discs in it, and the upper circles of the
other.

See more: jtz-naturality-mapping-class p.13
Convention: `M` is closed and the diagram has `k ≥ 1` basepoints, for the sutured manifold of the source that `M` becomes without `k` balls; the surface is a Riemann surface, whose complex structure gives the orientation, that of the boundary of the body of the lower circles; each family has at least one circle, as in `FloerAnalysis.PointedDiagram`, so the diagram of the three-sphere on a two-sphere without circles is left out. -/
structure EmbeddedDiagram {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) extends FloerAnalysis.PointedDiagram where
  /-- The handlebody of the lower circles. -/
  lowerBody : Set M
  /-- The handlebody of the upper circles. -/
  upperBody : Set M
  /-- The inclusion of the surface in the manifold. -/
  inclusion : Surface → M
  /-- The surface, the circles and the basepoints form a Heegaard diagram of the manifold. -/
  isDiagram : HeegaardFloer.IsComplexHeegaardDiagram o genus k lowerBody upperBody
    (fun i => inclusion ∘ lower (Fin.cast toPointedDiagram.genus_add_k_sub_one i))
    (fun i => inclusion ∘ upper (Fin.cast toPointedDiagram.genus_add_k_sub_one i)) (inclusion ∘ w)
    inclusion

namespace EmbeddedDiagram

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The embedded diagrams `D` and `D'` are *related by a diffeomorphism isotopic to the identity* of
`M` relative to the points of `P`: the end of an ambient isotopy of `M` that fixes these points
carries the two bodies of `D`, and with them the surface, its circles and its basepoints to those
of `D'`.

See more: jtz-naturality-mapping-class p.18
Convention: `P` is the set of the basepoints for diagrams of a based manifold, and empty if the basepoints may move; circles are compared as sets of unparametrised circles. -/
def IsAmbientIsotopic (P : Set M) (D D' : EmbeddedDiagram o) : Prop :=
  ∃ F : AmbientIsotopy (𝓡 3) M, (∀ t, ∀ p ∈ P, F.stage t p = p) ∧
    F.stage 1 '' D.lowerBody = D'.lowerBody ∧ F.stage 1 '' D.upperBody = D'.upperBody ∧
    (range fun i => range (F.stage 1 ∘ D.inclusion ∘ D.lower i)) =
      (range fun i => range (D'.inclusion ∘ D'.lower i)) ∧
    (range fun i => range (F.stage 1 ∘ D.inclusion ∘ D.upper i)) =
      (range fun i => range (D'.inclusion ∘ D'.upper i)) ∧
    range (F.stage 1 ∘ D.inclusion ∘ D.w) = range (D'.inclusion ∘ D'.w)

/-- The embedded diagrams `D` and `D'` differ by a *move of the circles*: they have one surface and
the same basepoints, and either both families of circles of `D` go to those of `D'` by isotopies of
the surface without the basepoints, or one of the families is the same and a handleslide in the
surface without the basepoints changes the other.

See more: jtz-naturality-mapping-class p.14 ; jtz-naturality-mapping-class p.12 ; ozsvath-szabo-holomorphic-disks p.6
Convention: one isotopy or one handleslide, of which the equivalences of the source are sequences; the diffeomorphism `e` of the surfaces is the identity of the surface in `M`, on which the diagrams may have two complex structures. -/
def IsCircleMove (D D' : EmbeddedDiagram o) : Prop :=
  D'.lowerBody = D.lowerBody ∧ D'.upperBody = D.upperBody ∧
    ∃ e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface, D'.inclusion ∘ e = D.inclusion ∧
      e '' range D.w = range D'.w ∧
      ((FloerAnalysis.IsSmoothCircleIsotopy (range D'.w) (fun i => e ∘ D.lower i) D'.lower ∧
          FloerAnalysis.IsSmoothCircleIsotopy (range D'.w) (fun i => e ∘ D.upper i) D'.upper) ∨
        ((range fun i => range (e ∘ D.lower i)) = range (range ∘ D'.lower) ∧
          FloerAnalysis.IsSmoothHandleslide (range D'.w) (fun i => e ∘ D.upper i) D'.upper) ∨
        ((range fun i => range (e ∘ D.upper i)) = range (range ∘ D'.upper) ∧
          FloerAnalysis.IsSmoothHandleslide (range D'.w) (fun i => e ∘ D.lower i) D'.lower))

/-- The embedded diagram `D'` is a *stabilisation* of `D`: there are coordinates `φ` on an open
ball of `M`, off the circles and basepoints of `D`, in which the body of the lower circles of `D` is
the lower half-space, so that the surface is the plane of height `0`; the two surfaces agree outside
the closed unit ball of these coordinates; and the diagram `D'` has the basepoints and circles of
`D` and besides one lower circle `A` and one upper circle `B`, which lie in the unit ball and meet
in exactly one point.  So a disc of the surface of `D` is replaced by a torus with one hole.

See more: jtz-naturality-mapping-class p.14 ; ozsvath-szabo-holomorphic-disks p.6
Convention: the disc and the torus with one hole lie in one ball of `M`, as for the connected sum of `M` with the standard diagram of genus one of the three-sphere. -/
def IsLocalStabilisation (D D' : EmbeddedDiagram o) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → M,
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ ∧ Function.Injective φ ∧
    (∀ v, φ v ∈ D.lowerBody ↔ v 2 ≤ 0) ∧
    (∀ i, Disjoint (range φ) (range (D.inclusion ∘ D.lower i))) ∧
    (∀ i, Disjoint (range φ) (range (D.inclusion ∘ D.upper i))) ∧
    Disjoint (range φ) (range (D.inclusion ∘ D.w)) ∧
    D'.lowerBody \ φ '' closedBall 0 1 = D.lowerBody \ φ '' closedBall 0 1 ∧
    D'.upperBody \ φ '' closedBall 0 1 = D.upperBody \ φ '' closedBall 0 1 ∧
    range (D'.inclusion ∘ D'.w) = range (D.inclusion ∘ D.w) ∧
    ∃ (A B : Set M) (x : M), A ∪ B ⊆ φ '' closedBall 0 1 ∧ A ∩ B = {x} ∧
      (range fun i => range (D'.inclusion ∘ D'.lower i)) =
        insert A (range fun i => range (D.inclusion ∘ D.lower i)) ∧
      (range fun i => range (D'.inclusion ∘ D'.upper i)) =
        insert B (range fun i => range (D.inclusion ∘ D.upper i))

/-- The embedded diagram `D'` comes from `D` by an *elementary move*: a diffeomorphism isotopic to
the identity of `M` relative to `P`, a move of the circles or a stabilisation.

See more: jtz-naturality-mapping-class p.18 ; jtz-naturality-mapping-class p.9 -/
def IsElementaryMove (P : Set M) (D D' : EmbeddedDiagram o) : Prop :=
  IsAmbientIsotopic P D D' ∨ IsCircleMove D D' ∨ IsLocalStabilisation D D'

/-- The embedded diagrams `D` and `D'` are *joined by an edge* of the graph of the embedded diagrams
of `M`: an elementary move leads from one to the other, in either direction, so that
destabilisations count.

See more: jtz-naturality-mapping-class p.18 ; jtz-naturality-mapping-class p.9 -/
def IsEmbeddedMove (P : Set M) (D D' : EmbeddedDiagram o) : Prop :=
  IsElementaryMove P D D' ∨ IsElementaryMove P D' D

end EmbeddedDiagram

end Published2.HeegaardDiagram
