/-
The chain maps of Reidemeister moves in Khovanov homology.
-/
import Canon.Khovanov.BigradedCohomology
import Canon.Published3.Khovanov.BigonMap
import Canon.Published3.Khovanov.CurlMap
import Canon.Published3.Khovanov.IsotopyMap
import Canon.Published3.Khovanov.MirrorDual
import Canon.Published3.Khovanov.TriangleMap

/-!
# The chain maps of Reidemeister moves

A Reidemeister move between oriented link diagrams induces an isomorphism of Khovanov homology.  For
the moves in three standard positions Khovanov's maps `ρ₁`, `ρ₂` and `ρ₃` give it by formulas on
chains.  Every other move is one of these or a mirror image of one, up to isotopies of the two
diagrams, and the isomorphism of a mirror image is the dual one.

An isomorphism of homology is recorded here by pairs of chains: a cycle of the first diagram and
one of the second form such a pair only if their classes correspond, and there is a pair for every
class.

## Main definitions

* `Published3.Khovanov.IsMoveMap R X Y f`: the chain map `f` induces the isomorphism of a
  Reidemeister move from `X` to `Y`, one that adds crossings or slides a strand across a crossing;
* `Published3.Khovanov.IsInverseMoveMap R X Y g`: the chain map `g` induces the inverse of such an
  isomorphism, as the chain map of the move made backwards does.
-/

namespace Published3.Khovanov

open Diagram KhovanovB

universe u

/-- The isotopy `φ` of diagrams carries the directions of the strands and of the components without
crossings of `X` to those of `Y`. -/
def KeepsDirections {X Y : Σ D : PD, D.Orientation} (φ : CodeIsotopy X.1 Y.1) : Prop :=
  (∀ c i, Y.2.out (φ.crossing c, i + φ.turn c) = X.2.out (c, i)) ∧
    ∀ l, Y.2.loopDir (φ.loop l) = X.2.loopDir l

/-- The mirror image of an oriented diagram, with the same directions. -/
def mirrorImage (X : Σ D : PD, D.Orientation) : Σ D : PD, D.Orientation :=
  ⟨X.1.mirror, X.2.out, X.2.out_edge, X.2.out_opp, X.2.loopDir⟩

/-- The components without crossings that the two diagrams share, under the same numbers, have the
same directions in both. -/
def SameLoopDirections (X Y : Σ D : PD, D.Orientation) : Prop :=
  ∀ (l : Fin X.1.loops) (l' : Fin Y.1.loops), (l : ℕ) = l' → X.2.loopDir l = Y.2.loopDir l'

variable (R : Type u) [CommRing R]

/-- The relation `w = ρ z` between chains `z` of `X` and `w` of `Y` for a Reidemeister move from `X`
to `Y` in standard position with **Khovanov's isomorphism** `ρ₁`, `ρ₂` or `ρ₃`: a positive curl is
added, one strand is pushed over another, or a strand slides across a crossing.  The strands keep
their directions away from the move.

See more: plamenevskaya-transverse-knots-khovanov p.7
See more: rasmussen-slice-genus p.15
See more: rasmussen-slice-genus p.16
See more: rasmussen-slice-genus p.18
Convention: the direction of a component that has crossings in only one of the two diagrams is not compared: a code records no place for a circle without crossings, and the isomorphism does not depend on its direction. -/
inductive IsStandardMove : ∀ X Y : Σ D : PD, D.Orientation,
    ((EnhancedState X.1 → R) → (EnhancedState Y.1 → R) → Prop) → Prop
  /-- The first move. -/
  | curl {D : PD} {d : D.Dart} (hd : D.edge d = D.rot d) (hu : D.isOver d = false)
      (o : (D.resolve d.1 true).Orientation) (o' : D.Orientation)
      (out_eq : ∀ k i, o'.out (PD.skip d.1 k, i) = o.out (k, i))
      (loops : SameLoopDirections ⟨_, o⟩ ⟨_, o'⟩) :
      IsStandardMove ⟨_, o⟩ ⟨_, o'⟩ fun z w => w = curlMap R hd hu z
  /-- The second move. -/
  | bigon {D : PD} {a b : D.Dart} {a' : (D.resolve b.1 true).Crossing} (h : IsBigon D a b a')
      (o : ((D.resolve b.1 true).resolve a' false).Orientation) (o' : D.Orientation)
      (out_eq : ∀ k i, o'.out (PD.skip b.1 (PD.skip a' k), i) = o.out (k, i))
      (loops : SameLoopDirections ⟨_, o⟩ ⟨_, o'⟩) :
      IsStandardMove ⟨_, o⟩ ⟨_, o'⟩ fun z w => w = bigonMap R h o z
  /-- The third move. -/
  | triangle {D D' : PD} {a b c : D.Crossing} {x y z : D.Dart} {e : D.Crossing ≃ D'.Crossing}
      {r : D.Crossing → ZMod 4} {Ψ : D.Dart → D'.Dart} (h : IsTriangle D D' a b c x y z e r Ψ)
      (o : D.Orientation) (o' : D'.Orientation)
      (out_eq : ∀ k i, o'.out (e k, i + r k) = o.out (k, i))
      (loops : SameLoopDirections ⟨_, o⟩ ⟨_, o'⟩) :
      IsStandardMove ⟨_, o⟩ ⟨_, o'⟩ fun z w => ∃ hz, w = triangleMap R h ⟨z, hz⟩

/-- The relation between chains of `X` and `Y` that records the **isomorphism of a Reidemeister
move** from `X` to `Y`: the classes of two cycles in this relation correspond, and there are such
cycles for every class.

See more: plamenevskaya-transverse-knots-khovanov p.5
See more: rasmussen-slice-genus p.10
Convention: Khovanov's homology; a move that is the mirror image of one in standard position has the dual isomorphism, where the source takes a composite of standard moves, the same up to a sign. -/
inductive IsMove : ∀ X Y : Σ D : PD, D.Orientation,
    ((EnhancedState X.1 → R) → (EnhancedState Y.1 → R) → Prop) → Prop
  /-- A move in standard position. -/
  | standard {X Y ρ} (h : IsStandardMove R X Y ρ) : IsMove X Y ρ
  /-- The mirror image of a first or third move in standard position.  A chain of a mirror image
  is a functional on the chains of the diagram itself, and two functionals correspond if they have
  the same values on chains that correspond. -/
  | mirror {X Y ρ} (h : IsStandardMove R X Y ρ)
      (hn : Y.1.numCrossings ≠ X.1.numCrossings + 2) :
      IsMove (mirrorImage X) (mirrorImage Y) fun u v =>
        ∀ z w, ρ z w → (mirrorDual R X.1).symm u z = (mirrorDual R Y.1).symm v w
  /-- A move after isotopies of the two diagrams. -/
  | isotopy {X X' Y Y' : Σ D : PD, D.Orientation} {ρ} (φ : CodeIsotopy X.1 X'.1)
      (ψ : CodeIsotopy Y.1 Y'.1) (hφ : KeepsDirections φ) (hψ : KeepsDirections ψ)
      (h : IsMove X Y ρ) : IsMove X' Y' (Relation.Map ρ (isotopyMap R φ) (isotopyMap R ψ))

/-- The linear map `f` between the Khovanov complexes of the oriented diagrams `X` and `Y` is a
chain map: it commutes with the differentials and keeps the homological and the quantum degree. -/
def IsGradedChainMap (X Y : Σ D : PD, D.Orientation)
    (f : (EnhancedState X.1 → R) →ₗ[R] (EnhancedState Y.1 → R)) : Prop :=
  differential R Y.1 ∘ₗ f = f ∘ₗ differential R X.1 ∧
    ∀ i j, (bigradedCochains R X.1 X.2 i j).map f ≤ bigradedCochains R Y.1 Y.2 i j

/-- The linear map `f` from the Khovanov chains of the oriented diagram `X` to those of `Y` is a
**chain map of a Reidemeister move** from `X` to `Y`: a chain map that induces the isomorphism of
Khovanov homology that belongs to the move.  The move adds a curl, pushes one strand over another or
slides a strand across a crossing.

See more: plamenevskaya-transverse-knots-khovanov p.5
See more: rasmussen-slice-genus p.10
Convention: Khovanov's homology, with the isomorphisms of `Published3.Khovanov.IsMove`; every chain map that induces the isomorphism of the move counts. -/
def IsMoveMap (X Y : Σ D : PD, D.Orientation)
    (f : (EnhancedState X.1 → R) →ₗ[R] (EnhancedState Y.1 → R)) : Prop :=
  IsGradedChainMap R X Y f ∧ ∃ ρ, IsMove R X Y ρ ∧ ∀ z w, ρ z w →
    differential R X.1 z = 0 → differential R Y.1 w = 0 → ∃ y, f z = w + differential R Y.1 y

/-- The linear map `g` from the Khovanov chains of the oriented diagram `Y` to those of `X` is a
**chain map of the inverse of a Reidemeister move** from `X` to `Y`: a chain map that induces the
inverse of the isomorphism of Khovanov homology that belongs to the move.  The inverse move
removes a curl, pulls two strands apart or slides a strand back across a crossing.

See more: plamenevskaya-transverse-knots-khovanov p.5
See more: rasmussen-slice-genus p.10
Convention: Khovanov's homology, with the isomorphisms of `Published3.Khovanov.IsMove`; every chain map that induces the inverse of the isomorphism of the move counts. -/
def IsInverseMoveMap (X Y : Σ D : PD, D.Orientation)
    (g : (EnhancedState Y.1 → R) →ₗ[R] (EnhancedState X.1 → R)) : Prop :=
  IsGradedChainMap R Y X g ∧ ∃ ρ, IsMove R X Y ρ ∧ ∀ z w, ρ z w →
    differential R X.1 z = 0 → differential R Y.1 w = 0 → ∃ x, g w = z + differential R X.1 x

end Published3.Khovanov
