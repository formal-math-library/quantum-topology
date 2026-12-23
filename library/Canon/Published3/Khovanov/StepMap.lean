/-
The chain map of a step of a movie in Khovanov homology.
-/
import Canon.Khovanov.BirthDeath
import Canon.Khovanov.Saddle
import Canon.Knot.Movie
import Canon.Published3.Khovanov.MoveMap

/-!
# The chain map of a step of a movie

A movie presents a link cobordism as a sequence of elementary cobordisms between link diagrams: an
isotopy of the plane, a Reidemeister move, the birth or the death of a circle, or a saddle.  Each of
them has a chain map between the Khovanov complexes of the two diagrams, and the composite of these
chain maps is the one that the cobordism induces.

## Main definitions

* `Published3.Khovanov.IsStepMap R k X Y f`: the linear map `f` is the chain map of a step of the
  kind `k` from the oriented diagram `X` to the oriented diagram `Y`.
-/

namespace Published3.Khovanov

open Diagram KhovanovB Knot

universe u

/-- The linear map `f` from the Khovanov chains of the oriented link diagram `X` to those of `Y` is
the **chain map of an elementary cobordism**, a step of a movie, of the kind `k`:

* an isotopy of the plane carries the labels of the circles along;
* a Reidemeister move, in either direction, has a chain map that induces the isomorphism of homology
  that belongs to the move;
* the birth of a circle gives the new circle the label `1`, by the unit `ι` of Khovanov's algebra;
* the death of a circle applies the counit `ε` to its label;
* a saddle applies the multiplication `m` at the smoothings where it merges two circles and the
  comultiplication `Δ` at those where it splits one.

The directions of the strands are kept.

See more: plamenevskaya-transverse-knots-khovanov p.5
See more: hayden-sundberg-khovanov-homology-exotic p.9
Convention: chains before the shifts; diagrams are given by codes, and each step may be preceded and followed by isotopies, which renumber the crossings; a saddle is given by a crossing placed where it happens, whose two smoothings are the two diagrams. -/
inductive IsStepMap (R : Type u) [CommRing R] : MoveKind → ∀ X Y : Σ D : PD, D.Orientation,
    ((EnhancedState X.1 → R) →ₗ[R] (EnhancedState Y.1 → R)) → Prop
  /-- An isotopy of the plane. -/
  | isotopy {X Y : Σ D : PD, D.Orientation} (φ : CodeIsotopy X.1 Y.1) (hφ : KeepsDirections φ) :
      IsStepMap R .isotopy X Y (isotopyMap R φ)
  /-- A Reidemeister move. -/
  | move {X Y f} (h : IsMoveMap R X Y f) : IsStepMap R .reidemeister X Y f
  /-- A Reidemeister move made backwards. -/
  | inverseMove {X Y g} (h : IsInverseMoveMap R X Y g) : IsStepMap R .reidemeister Y X g
  /-- The birth of a circle. -/
  | birth (D : PD) (o : D.Orientation) (o' : D.addLoop.Orientation) (out_eq : o'.out = o.out)
      (loops : SameLoopDirections ⟨D, o⟩ ⟨D.addLoop, o'⟩) :
      IsStepMap R .birth ⟨D, o⟩ ⟨D.addLoop, o'⟩ (birthMap R D)
  /-- The death of a circle. -/
  | death (D : PD) (o : D.Orientation) (o' : D.addLoop.Orientation) (out_eq : o'.out = o.out)
      (loops : SameLoopDirections ⟨D, o⟩ ⟨D.addLoop, o'⟩) :
      IsStepMap R .death ⟨D.addLoop, o'⟩ ⟨D, o⟩ (deathMap R D)
  /-- A saddle. -/
  | saddle (D : PD) (c : D.Crossing) (o : (D.resolve c false).Orientation)
      (o' : (D.resolve c true).Orientation) (out_eq : ∀ k i, o'.out (k, i) = o.out (k, i))
      (loops : ∀ l, o'.loopDir (Fin.castAdd _ l) = o.loopDir (Fin.castAdd _ l)) :
      IsStepMap R .saddle ⟨_, o⟩ ⟨_, o'⟩ (saddleMap R D c)
  /-- A step after an isotopy and followed by another one. -/
  | conj {k} {X X' Y Y' : Σ D : PD, D.Orientation} {f} (φ : CodeIsotopy X'.1 X.1)
      (ψ : CodeIsotopy Y.1 Y'.1) (hφ : KeepsDirections φ) (hψ : KeepsDirections ψ)
      (h : IsStepMap R k X Y f) : IsStepMap R k X' Y' (isotopyMap R ψ ∘ₗ f ∘ₗ isotopyMap R φ)

end Published3.Khovanov
