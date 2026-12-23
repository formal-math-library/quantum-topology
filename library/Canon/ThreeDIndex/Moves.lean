/-
The 2–3 and 0–2 moves on ideal triangulations, with what they do to peripheral curves.
-/
import Canon.ThreeDIndex.NormalMulticurve
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Basic

/-!
# The 2–3 and 0–2 moves

The 2–3 move exchanges two tetrahedra with a common face for three tetrahedra around a new edge.
The five vertices of the bipyramid are called `0` and `4` (the poles) and `1`, `2`, `3` (on the
equator), and the tetrahedron that misses the vertex `i` is `T_i`, as in the source: `T₄` and `T₀`
are exchanged for `T₁`, `T₂`, `T₃`.

The 0–2 move cuts the triangulation open along two faces with a common edge and fills the cavity
with two tetrahedra around a new edge of valence two.  The four vertices of the cavity are called
`0` and `1` (the ends of the common edge) and `2`, `3` (the third vertices of the two faces).

## Main definitions

* `TuraevViro.GluedTetrahedra.TwoThreeMove`, `TwoThreeMove.IsInduced`: the 2–3 move and the
  multicurve that it induces.
* `TuraevViro.GluedTetrahedra.ZeroTwoMove`, `ZeroTwoMove.Identifies`: the 0–2 move and its
  identification of peripheral homology.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-- The vertex of the bipyramid that is missed by each of the two tetrahedra `T₄`, `T₀`. -/
def missedOld : Fin 2 → Fin 5 :=
  ![4, 0]

/-- The vertex of the bipyramid that is missed by each of the three tetrahedra `T₁`, `T₂`, `T₃`. -/
def missedNew : Fin 3 → Fin 5 :=
  ![1, 2, 3]

/-- The poles of the bipyramid. -/
def IsPole (v : Fin 5) : Prop :=
  v = 0 ∨ v = 4

/-- The side `x` before the move becomes the side `x'` after it, by the map `φ` of vertices, when
`T₄`, `T₀` and `T₁`, `T₂`, `T₃` are named by `oldTet`, `newTet` and their vertices by the two
orders: a side of another tetrahedron is kept, and an outer side of the bipyramid is the side of
the new tetrahedron with the same vertices. -/
def SidesCorrespond {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (oldTet : Fin 2 → T.Tet)
    (newTet : Fin 3 → T'.Tet)
    (keep : {t : T.Tet // t ∉ Set.range oldTet} ≃ {t : T'.Tet // t ∉ Set.range newTet})
    (oldOrder : Fin 2 → Perm (Fin 4)) (newOrder : Fin 3 → Perm (Fin 4))
    (x : T.Tet × Fin 4) (x' : T'.Tet × Fin 4) (φ : Perm (Fin 4)) : Prop :=
  (∃ h, x' = ((keep ⟨x.1, h⟩).1, x.2) ∧ φ = 1) ∨
    ∃ j k, x.1 = oldTet j ∧ (missedOld j).succAbove (oldOrder j x.2) = missedNew k ∧
      x'.1 = newTet k ∧ (missedNew k).succAbove (newOrder k x'.2) = missedOld j ∧ φ x.2 = x'.2 ∧
        ∀ v, v ≠ x.2 → (missedNew k).succAbove (newOrder k (φ v)) =
          (missedOld j).succAbove (oldOrder j v)

/-- A **2–3 move** from `T` to `T'`: two distinct tetrahedra of `T` glued along a face are
replaced by three tetrahedra around a new edge joining the vertices not on that face.  The space of
an ideal triangulation does not change: `TwoThreeMove.exists_homeomorph_keep` gives a homeomorphism
that is the identity on the tetrahedra that are kept.

In the bipyramid with poles `0`, `4` and equator `1`, `2`, `3`, the tetrahedra `T₄`, `T₀` share the
triangle `123` and `T₁`, `T₂`, `T₃` the edge `04`; outside it the two triangulations do not differ:
the six outer faces are paired as before, all other tetrahedra are kept, and so is the ideal
status of every vertex.

See more: ghrs-1-efficient-triangulations p.7
See more: ghrs-1-efficient-triangulations p.50
Convention: the move keeps the orientation; a 3–2 move is a 2–3 move read backwards; that the spaces triangulated are homeomorphic follows from the gluings (not proved here). -/
structure TwoThreeMove (T : GluedTetrahedra M) (T' : GluedTetrahedra M') where
  /-- The tetrahedra `T₄` and `T₀`. -/
  oldTet : Fin 2 → T.Tet
  oldTet_injective : Function.Injective oldTet
  /-- The tetrahedra `T₁`, `T₂` and `T₃`. -/
  newTet : Fin 3 → T'.Tet
  newTet_injective : Function.Injective newTet
  /-- The other tetrahedra, which keep the numbering of their vertices. -/
  keep : {t : T.Tet // t ∉ Set.range oldTet} ≃ {t : T'.Tet // t ∉ Set.range newTet}
  /-- The order of the vertices of `T₄` and `T₀` among those of the bipyramid. -/
  oldOrder : Fin 2 → Perm (Fin 4)
  sign_oldOrder : ∀ j, Perm.sign (oldOrder j) = 1
  /-- The order of the vertices of `T₁`, `T₂`, `T₃` among those of the bipyramid, positive for a
  positively oriented bipyramid. -/
  newOrder : Fin 3 → Perm (Fin 4)
  sign_newOrder : ∀ k, Perm.sign (newOrder k) = if k = 1 then -1 else 1
  /-- `T₄` and `T₀` are glued along the equatorial triangle. -/
  glue_old : ∀ a, (missedOld 0).succAbove (oldOrder 0 a) = 0 →
    (T.neighbourSide (oldTet 0) a).1 = oldTet 1 ∧
      ∀ v, v ≠ a → (missedOld 1).succAbove (oldOrder 1 (T.gluingPerm (oldTet 0) a v)) =
        (missedOld 0).succAbove (oldOrder 0 v)
  /-- The three new tetrahedra are glued along the triangles at the new edge. -/
  glue_new : ∀ k l, k ≠ l → ∀ a, (missedNew k).succAbove (newOrder k a) = missedNew l →
    (T'.neighbourSide (newTet k) a).1 = newTet l ∧
      ∀ v, v ≠ a → (missedNew l).succAbove (newOrder l (T'.gluingPerm (newTet k) a v)) =
        (missedNew k).succAbove (newOrder k v)
  /-- All other sides are glued as before. -/
  glue_outer : ∀ x x' φ, SidesCorrespond oldTet newTet keep oldOrder newOrder x x' φ → ∀ y' ψ,
    SidesCorrespond oldTet newTet keep oldOrder newOrder (T.neighbourSide x.1 x.2) y' ψ →
      T'.neighbourSide x'.1 x'.2 = y' ∧
        T'.gluingPerm x'.1 x'.2 = ψ * T.gluingPerm x.1 x.2 * φ⁻¹
  /-- The vertices of the other tetrahedra are ideal as before. -/
  ideal_keep : ∀ t a, T'.ideal (keep t).1 a ↔ T.ideal t.1 a
  /-- The vertices of the bipyramid are ideal as before. -/
  ideal_bipyramid : ∀ j a k a', (missedNew k).succAbove (newOrder k a') =
    (missedOld j).succAbove (oldOrder j a) → (T'.ideal (newTet k) a' ↔ T.ideal (oldTet j) a)

namespace TwoThreeMove

variable {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (m : TwoThreeMove T T')

/-- The vertex of the bipyramid at the vertex `a` of `T₄` or `T₀`. -/
def oldLabel (j : Fin 2) (a : Fin 4) : Fin 5 :=
  (missedOld j).succAbove (m.oldOrder j a)

/-- The vertex of the bipyramid at the vertex `a` of `T₁`, `T₂` or `T₃`. -/
def newLabel (k : Fin 3) (a : Fin 4) : Fin 5 :=
  (missedNew k).succAbove (m.newOrder k a)

/-- The side `x` before the move becomes the side `x'` after it, by the map `φ` of vertices. -/
def SideCorr (x : T.Tet × Fin 4) (x' : T'.Tet × Fin 4) (φ : Perm (Fin 4)) : Prop :=
  SidesCorrespond m.oldTet m.newTet m.keep m.oldOrder m.newOrder x x' φ

/-- The multicurve `γ'` is **induced** by `γ` under the 2–3 move.  It is `γ` outside the bipyramid
and crosses its outer sides as `γ` does.  At a pole an arc around a corner becomes the arcs around
that corner in the two new triangles there, so none passes around the new vertex.  In the
quadrilateral at a vertex of the equator the arcs around an end of the old diagonal are those of
`γ` that passed around it through both old triangles.  By `IsInduced.isImageClass_homologyClass` the
class of `γ'` in the homology of the boundary is the image of that of `γ`.

See more: ghrs-1-efficient-triangulations p.50
See more: ghrs-1-efficient-triangulations p.51
Convention: each arc passes on the side of a new central vertex on which its corner was. -/
def IsInduced (γ : T.NormalMulticurve) (γ' : T'.NormalMulticurve) : Prop :=
  (∀ t a c, γ'.arcs (m.keep t).1 a c = γ.arcs t.1 a c) ∧
    (∀ x x' φ, m.SideCorr x x' φ → ∀ π : Perm (Fin 4), Perm.sign π = 1 → π 1 = x.2 →
      sideCrossings γ'.arcs x'.1 (φ * π) = sideCrossings γ.arcs x.1 π) ∧
    (∀ j k a c a' c', IsPole (m.oldLabel j a) → ¬IsPole (m.oldLabel j c) →
      m.newLabel k a' = m.oldLabel j a → m.newLabel k c' = m.oldLabel j c →
        γ'.arcs (m.newTet k) a' c' = γ.arcs (m.oldTet j) a c) ∧
    (∀ k a' c', a' ≠ c' → IsPole (m.newLabel k a') → IsPole (m.newLabel k c') →
      γ'.arcs (m.newTet k) a' c' = []) ∧
    ∀ k a c b d a' c', a' ≠ c' → ¬IsPole (m.newLabel k a') → ¬IsPole (m.newLabel k c') →
      m.oldLabel 0 a = m.newLabel k a' → m.oldLabel 0 c = m.newLabel k c' →
      m.oldLabel 1 b = m.newLabel k a' → m.oldLabel 1 d = m.newLabel k c' →
        γ'.arcs (m.newTet k) a' c' = (γ.arcs (m.oldTet 0) a c).take
          (min (γ.arcs (m.oldTet 0) a c).length (γ.arcs (m.oldTet 1) b d).length)

/-- The multicurve **avoids** the tetrahedra involved in the move: it has no arc in any of their
truncation triangles, so the arcs in the other tetrahedra, which both triangulations share, are
all of it.  By `TuraevViro.GluedTetrahedra.TwoThreeMove.isInduced_of_avoids` the move then induces
the same multicurve, read in the new triangulation.

See more: standard textbooks
Convention: literal disjointness from the truncation triangles of the two old tetrahedra, a special case in which the induced multicurve is the same one; it is not the standard position to which the proof of the invariance isotopes a curve, and a curve need not admit it. -/
def Avoids (γ : T.NormalMulticurve) : Prop :=
  ∀ j a c, γ.arcs (m.oldTet j) a c = []

end TwoThreeMove

/-- The name of the vertex of the cavity opposite to each of the two outer faces of a new
tetrahedron of a 0–2 move. -/
def cavityApex : Fin 2 → Fin 4 :=
  ![3, 2]

/-- A **0–2 move** from `T` to `T'`: two distinct faces of `T` with a common edge are cut open,
the edge becoming two edges, and the cavity is filled with two tetrahedra glued to each other
along the two faces at their common edge, which has valence two.  The space of an ideal
triangulation does not change: `ZeroTwoMove.exists_homeomorph_pressing` gives a homeomorphism that
is the inclusion of the old tetrahedra up to a deformation that presses the two new ones flat.

The names `0`, `1` stand for the same ends of the common edge in both faces, and vertices stay ideal
or not.  The first new tetrahedron is glued to the chosen sides `outerSide` of the two faces and the
second to their other sides.

See more: ghrs-1-efficient-triangulations p.7
Convention: the tetrahedra of `T` keep the numberings of their vertices; that the common edge is split in two is the condition of a 2–0 move that the edges opposite to the edge of valence two differ; that the spaces are homeomorphic follows from the gluings (not proved here). -/
structure ZeroTwoMove (T : GluedTetrahedra M) (T' : GluedTetrahedra M') where
  /-- The two new tetrahedra. -/
  pillow : Fin 2 → T'.Tet
  pillow_injective : Function.Injective pillow
  /-- The old tetrahedra, which keep the numbering of their vertices. -/
  keep : T.Tet ≃ {t : T'.Tet // t ∉ Set.range pillow}
  /-- The vertices of each new tetrahedron at the named vertices of the cavity. -/
  label : Fin 2 → Perm (Fin 4)
  /-- The sides of the two faces to which the first new tetrahedron is glued. -/
  outerSide : Fin 2 → T.Tet × Fin 4
  /-- The vertices of those tetrahedra at the named vertices of the cavity. -/
  outerMap : Fin 2 → Perm (Fin 4)
  outerMap_apex : ∀ i, outerMap i (cavityApex i) = (outerSide i).2
  /-- The two faces are distinct. -/
  faces_ne : outerSide 1 ≠ outerSide 0 ∧
    outerSide 1 ≠ T.neighbourSide (outerSide 0).1 (outerSide 0).2
  /-- The two faces contain one edge of `T`, with its ends named alike. -/
  common_ends : T.vertexAt ⟨((outerSide 0).1, outerMap 0 0, outerMap 0 1),
      (outerMap 0).injective.ne (by decide)⟩ =
    T.vertexAt ⟨((outerSide 1).1, outerMap 1 0, outerMap 1 1),
      (outerMap 1).injective.ne (by decide)⟩
  /-- The common edge is split into two edges. -/
  split : T'.edge (pillow 0) (leadingEdge (label 0)) ≠ T'.edge (pillow 1) (leadingEdge (label 1))
  /-- The new tetrahedra are glued to each other along the faces at the edge of valence two. -/
  glue_inner : ∀ o : Fin 4, o = 0 ∨ o = 1 →
    T'.neighbourSide (pillow 0) (label 0 o) = (pillow 1, label 1 o) ∧
      T'.gluingPerm (pillow 0) (label 0 o) = label 1 * (label 0)⁻¹
  /-- The first new tetrahedron is glued to the chosen sides. -/
  glue_first : ∀ i, T'.neighbourSide (keep (outerSide i).1).1 (outerSide i).2 =
      (pillow 0, label 0 (cavityApex i)) ∧
    T'.gluingPerm (keep (outerSide i).1).1 (outerSide i).2 = label 0 * (outerMap i)⁻¹
  /-- The second new tetrahedron is glued to the other sides of the two faces. -/
  glue_second : ∀ i,
    T'.neighbourSide (keep (T.neighbourSide (outerSide i).1 (outerSide i).2).1).1
        (T.neighbourSide (outerSide i).1 (outerSide i).2).2 =
      (pillow 1, label 1 (cavityApex i)) ∧
    T'.gluingPerm (keep (T.neighbourSide (outerSide i).1 (outerSide i).2).1).1
        (T.neighbourSide (outerSide i).1 (outerSide i).2).2 =
      label 1 * (outerMap i)⁻¹ * (T.gluingPerm (outerSide i).1 (outerSide i).2)⁻¹
  /-- All other sides are glued as before. -/
  glue_keep : ∀ t a, (∀ i, (t, a) ≠ outerSide i ∧
      (t, a) ≠ T.neighbourSide (outerSide i).1 (outerSide i).2) →
    T'.neighbourSide (keep t).1 a =
        ((keep (T.neighbourSide t a).1).1, (T.neighbourSide t a).2) ∧
      T'.gluingPerm (keep t).1 a = T.gluingPerm t a
  /-- The vertices of the old tetrahedra are ideal as before. -/
  ideal_keep : ∀ t a, T'.ideal (keep t).1 a ↔ T.ideal t a

/-- The two faces contain one edge of `T`. -/
theorem ZeroTwoMove.common_edge {T : GluedTetrahedra M} {T' : GluedTetrahedra M'}
    (m : ZeroTwoMove T T') : T.edge (m.outerSide 0).1 (leadingEdge (m.outerMap 0)) =
      T.edge (m.outerSide 1).1 (leadingEdge (m.outerMap 1)) := by
  refine congrArg (Quot.lift (fun x : T.Corner => T.edge x.1.1
    ⟨{x.1.2.1, x.1.2.2}, Finset.card_pair x.2⟩) ?_) m.common_ends
  rintro x y ⟨f, ht, ha, hc, hy⟩
  refine Quot.sound ⟨f, ht, ?_, congrArg Prod.fst hy, ?_⟩
  · simp [ha.symm, hc.symm]
  · simp [hy, Finset.image_insert, Finset.image_singleton]

/-- The peripheral class `x'` of `T'` **corresponds** to the class `x` of `T` under the
homeomorphism of the 0–2 move: cycles in the two classes agree on all old truncation triangles.
This is the map that the homeomorphism of the move induces on the singular homology of the boundary
tori: see `ZeroTwoMove.exists_homeomorph_identifies_iff`.

See more: ghrs-1-efficient-triangulations p.30
Convention: the homeomorphism is the identity outside the cavity, and the cavity meets each cusp torus in discs, so a class is followed through cycles that agree outside the cavity; that this is the map of the homeomorphism on singular homology is `ZeroTwoMove.exists_homeomorph_identifies_iff`. -/
def ZeroTwoMove.Identifies {T : GluedTetrahedra M} {T' : GluedTetrahedra M'}
    (m : ZeroTwoMove T T') (x : T.PeripheralHomology) (x' : T'.PeripheralHomology) : Prop :=
  ∃ (φ : T.peripheralCycles) (φ' : T'.peripheralCycles),
    QuotientAddGroup.mk φ = x ∧ QuotientAddGroup.mk φ' = x' ∧
      ∀ t a b, φ'.1 (m.keep t).1 a b = φ.1 t a b

end TuraevViro.GluedTetrahedra

end
