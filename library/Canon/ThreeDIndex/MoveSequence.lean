/-
Sequences of moves through 1-efficient triangulations.
-/
import Canon.ThreeDIndex.CuspTriangulation
import Canon.ThreeDIndex.Moves
import Canon.ThreeDIndex.NormalSurface

/-!
# Sequences of moves

Two triangulations are connected when a finite sequence of 2–3, 3–2, 0–2 and 2–0 moves leads from
one to the other through 1-efficient triangulations, a triangulation being regarded up to the
numbering of its tetrahedra and of their vertices.

## Main definitions

* `TuraevViro.GluedTetrahedra.IsRelabelling`: equality up to an oriented renumbering.
* `TuraevViro.GluedTetrahedra.IsMoveConnected`: connection by moves through 1-efficient
  triangulations.
-/

noncomputable section

open Equiv

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M]

/-- `T'` is `T` with its tetrahedra renamed and the vertices of each renumbered evenly: the
gluings correspond. -/
def IsRelabelling (T T' : GluedTetrahedra M) : Prop :=
  ∃ (e : T.Tet ≃ T'.Tet) (σ : T.Tet → Perm (Fin 4)), (∀ t, Perm.sign (σ t) = 1) ∧
    ∀ t a, T'.neighbourSide (e t) (σ t a) =
        (e (T.neighbourSide t a).1, σ (T.neighbourSide t a).1 (T.neighbourSide t a).2) ∧
      T'.gluingPerm (e t) (σ t a) = σ (T.neighbourSide t a).1 * T.gluingPerm t a * (σ t)⁻¹

/-- One step between 1-efficient ideal triangulations: a 2–3, 3–2, 0–2 or 2–0 move or a
relabelling. -/
def IsMoveStep (T T' : GluedTetrahedra M) : Prop :=
  (T.IsTorusCusped ∧ T.IsOneEfficient) ∧ (T'.IsTorusCusped ∧ T'.IsOneEfficient) ∧
    (T.IsRelabelling T' ∨ Nonempty (TwoThreeMove T T') ∨ Nonempty (TwoThreeMove T' T) ∨
      Nonempty (ZeroTwoMove T T') ∨ Nonempty (ZeroTwoMove T' T))

/-- The triangulations are **connected by 2–3, 3–2, 0–2 and 2–0 moves through 1-efficient
triangulations**: the first is 1-efficient with torus cusps, and a finite sequence of such moves
through such triangulations leads from it to the other.

See more: ghrs-1-efficient-triangulations p.5
Convention: triangulations differing by an orientation-preserving renumbering of tetrahedra and vertices count as the same; as for the moves, all triangulations are of one manifold and their homeomorphisms to it are not compared. -/
def IsMoveConnected (T T' : GluedTetrahedra M) : Prop :=
  (T.IsTorusCusped ∧ T.IsOneEfficient) ∧ Relation.ReflTransGen IsMoveStep T T'

end TuraevViro.GluedTetrahedra

end
