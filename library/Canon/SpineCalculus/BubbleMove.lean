/-
The bubble move on triangulations by glued tetrahedra.
-/
import Canon.ThreeDIndex.Moves

/-!
# The bubble move

The bubble move cuts a triangulation open along one face and fills the cavity with two tetrahedra
around a new vertex, glued to each other along their three sides at that vertex. It is the move
that changes the number of vertices, next to the 2–3 move and the 0–2 move of
`Canon.ThreeDIndex.Moves`. The three vertices of the face are called `0`, `1`, `2` and the new
vertex `3`.

## Main definitions

* `SpineCalculus.BubbleMove`: the bubble move.
-/

noncomputable section

open Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-- A **bubble move** from `T` to `T'`: one face of `T` is replaced by two tetrahedra which have
the three vertices of the face and a common new vertex, and which are glued to each other along
their three sides at the new vertex. The first is glued to the chosen side `outerSide` of the
face, the second to its other side; all other gluings stay, and so does the ideal status of every
vertex, the new one being not ideal. Links are left to `SpineCalculus.BubbleHMove`, which adds
their rerouting to the move.

See more: gpt-modified-6j-symbols p.28
See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.8
See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.7
Convention: triangulations are of Q(Y), which crushes the sphere around a removed ball to a point, so the new vertex is material; old tetrahedra keep their numberings; `label` names the new vertex `3` and those of the face as `outerMap` does; new numberings need not respect an orientation. -/
structure BubbleMove (T : GluedTetrahedra M) (T' : GluedTetrahedra M') where
  /-- The two new tetrahedra. -/
  pillow : Fin 2 → T'.Tet
  pillow_injective : Function.Injective pillow
  /-- The old tetrahedra, which keep the numbering of their vertices. -/
  keep : T.Tet ≃ {t : T'.Tet // t ∉ Set.range pillow}
  /-- The vertices of each new tetrahedron at the named vertices. -/
  label : Fin 2 → Perm (Fin 4)
  /-- The side of the face to which the first new tetrahedron is glued. -/
  outerSide : T.Tet × Fin 4
  /-- The vertices of the face in that tetrahedron at the names `0`, `1`, `2`. -/
  outerMap : Perm (Fin 4)
  outerMap_apex : outerMap 3 = outerSide.2
  /-- The new tetrahedra are glued to each other along the sides at the new vertex. -/
  glue_inner : ∀ o : Fin 4, o ≠ 3 →
    T'.neighbourSide (pillow 0) (label 0 o) = (pillow 1, label 1 o) ∧
      T'.gluingPerm (pillow 0) (label 0 o) = label 1 * (label 0)⁻¹
  /-- The first new tetrahedron is glued to the chosen side. -/
  glue_first :
    T'.neighbourSide (keep outerSide.1).1 outerSide.2 = (pillow 0, label 0 3) ∧
      T'.gluingPerm (keep outerSide.1).1 outerSide.2 = label 0 * outerMap⁻¹
  /-- The second new tetrahedron is glued to the other side. -/
  glue_second :
    T'.neighbourSide (keep (T.neighbourSide outerSide.1 outerSide.2).1).1
        (T.neighbourSide outerSide.1 outerSide.2).2 = (pillow 1, label 1 3) ∧
      T'.gluingPerm (keep (T.neighbourSide outerSide.1 outerSide.2).1).1
          (T.neighbourSide outerSide.1 outerSide.2).2 =
        label 1 * outerMap⁻¹ * (T.gluingPerm outerSide.1 outerSide.2)⁻¹
  /-- All other sides are glued as before. -/
  glue_keep : ∀ t a, (t, a) ≠ outerSide → (t, a) ≠ T.neighbourSide outerSide.1 outerSide.2 →
    T'.neighbourSide (keep t).1 a =
        ((keep (T.neighbourSide t a).1).1, (T.neighbourSide t a).2) ∧
      T'.gluingPerm (keep t).1 a = T.gluingPerm t a
  /-- The vertices of the old tetrahedra are ideal as before. -/
  ideal_keep : ∀ t a, T'.ideal (keep t).1 a ↔ T.ideal t a
  /-- The new vertex is not ideal. -/
  ideal_centre : ¬T'.ideal (pillow 0) (label 0 3)

end SpineCalculus

end
