/-
The moves on triangulations with a Hamiltonian link inside a 3-manifold.
-/
import Canon.Knot.Ambient
import Canon.RelativeModular.Spherical.HTriangulation
import Canon.SpineCalculus.BubbleMove

/-!
# Moves on H-triangulations

An H-triangulation `TuraevViro.HTriangulation M L` of a 3-manifold `M` with a link is more than
its gluing: each tetrahedron has its map into `M`. The moves keep track of these maps. A 2–3 move
changes them only in the interior of its bipyramid. A lune move and a bubble move insert two
tetrahedra into a cavity, and a deformation of `M` crushes these back onto the faces from which
they were opened. An isotopy moves the whole triangulation by an ambient isotopy, and may renumber
it.

The moves respect the link: a 2–3 or lune move neither adds nor removes an edge of the link, and a
bubble move reroutes one edge of the link through the new vertex.

## Main definitions

* `SpineCalculus.IsIsotopic`: isotopy of H-triangulations, up to renumbering.
* `SpineCalculus.CrushesTo`: a deformation of the space crushes one triangulation to another.
* `SpineCalculus.TwoThreeHMove`, `SpineCalculus.LuneHMove`, `SpineCalculus.BubbleHMove`: the
  three H-moves.
* `SpineCalculus.IsHMoveConnected`: connection by isotopies and H-moves through H-triangulations
  of one link up to isotopy.
-/

noncomputable section

open Equiv TuraevViro TuraevViro.GluedTetrahedra
open scoped unitInterval

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {L L' : Set M}

/-- Two H-triangulations are **isotopic**: an ambient isotopy of `M` carries each tetrahedron of
the first onto a tetrahedron of the second, affinely in barycentric coordinates for a renumbering
of the vertices, and the edges of the link onto the edges of the link.

See more: standard textbooks
Convention: a triangulation is counted up to a renaming of its tetrahedra and any renumbering of the vertices of each, so a renumbering alone is an isotopy; the isotopy is continuous, through homeomorphisms of `M`. -/
def IsIsotopic (H : HTriangulation M L) (H' : HTriangulation M L') : Prop :=
  ∃ (h : I → M ≃ₜ M) (e : H.tri.Tet ≃ H'.tri.Tet) (π : H.tri.Tet → Perm (Fin 4)),
    Continuous (fun p : I × M => h p.1 p.2) ∧ h 0 = Homeomorph.refl M ∧
      (∀ (t : H.tri.Tet) (p : TuraevViro.truncatedTetrahedron (H.tri.ideal t))
          (p' : TuraevViro.truncatedTetrahedron (H'.tri.ideal (e t))),
        (∀ a, (p' : Fin 4 → ℝ) (π t a) = (p : Fin 4 → ℝ) a) →
          h 1 (H.tri.tetrahedronMap t p) = H'.tri.tetrahedronMap (e t) p') ∧
      ∀ (t : H.tri.Tet) (s s' : TetEdge), s'.1 = s.1.image (π t) →
        (H'.tri.edge (e t) s' ∈ H'.linkEdges ↔ H.tri.edge t s ∈ H.linkEdges)

/-- The triangulation `T'` **crushes to** `T` along the tetrahedra `keep`: a deformation of `M`
that starts at the identity and runs through homeomorphisms until, at its end, it maps the
tetrahedron `keep t` of `T'` onto the tetrahedron `t` of `T` with the same barycentric
coordinates. The other tetrahedra of `T'` are pressed flat; read backwards, the deformation opens
`T` up to make room for them. -/
def CrushesTo (T' T : GluedTetrahedra M) (keep : T.Tet → T'.Tet) : Prop :=
  ∃ F : C(I × M, M), (∀ x, F (0, x) = x) ∧
    (∀ r : I, r < 1 → IsHomeomorph fun x => F (r, x)) ∧
      ∀ (t : T.Tet) (p : TuraevViro.truncatedTetrahedron (T.ideal t))
          (p' : TuraevViro.truncatedTetrahedron (T'.ideal (keep t))),
        (p' : Fin 4 → ℝ) = p → F (1, T'.tetrahedronMap (keep t) p') = T.tetrahedronMap t p

/-- A **2–3 H-move**: a 2–3 move made inside the bipyramid in `M`. The two triangulations have
the same tetrahedra outside it and the same six outer faces, pointwise; the edges of the link are
the same, and the new edge is not one of them. Read backwards it is a 3–2 move, which is allowed
only when the edge that disappears is not in the link.

See more: gpt-modified-6j-symbols p.28
Convention: as for `TwoThreeMove`, the numberings of the tetrahedra of the bipyramid agree with one orientation; others are renumbered first, by `IsIsotopic`. -/
structure TwoThreeHMove (H : HTriangulation M L) (H' : HTriangulation M L')
    extends TwoThreeMove H.tri H'.tri where
  /-- The other tetrahedra have the same maps. -/
  map_keep : ∀ (t : {t : H.tri.Tet // t ∉ Set.range oldTet})
      (p : TuraevViro.truncatedTetrahedron (H.tri.ideal t))
      (p' : TuraevViro.truncatedTetrahedron (H'.tri.ideal (keep t))),
    (p' : Fin 4 → ℝ) = p → H'.tri.tetrahedronMap (keep t) p' = H.tri.tetrahedronMap t p
  /-- The outer sides of the bipyramid have the same maps. -/
  map_outer : ∀ x x' φ, SidesCorrespond oldTet newTet keep oldOrder newOrder x x' φ →
    ∀ (p : TuraevViro.truncatedTetrahedron (H.tri.ideal x.1)) (p' : TuraevViro.truncatedTetrahedron (H'.tri.ideal x'.1)),
      (p : Fin 4 → ℝ) x.2 = 0 → (∀ a, (p' : Fin 4 → ℝ) (φ a) = (p : Fin 4 → ℝ) a) →
        H'.tri.tetrahedronMap x'.1 p' = H.tri.tetrahedronMap x.1 p
  /-- The edges on these sides, which are all old edges, are in the link as before. -/
  link_iff : ∀ x x' φ, SidesCorrespond oldTet newTet keep oldOrder newOrder x x' φ →
    ∀ s s' : TetEdge, x.2 ∉ s.1 → s'.1 = s.1.image φ →
      (H'.tri.edge x'.1 s' ∈ H'.linkEdges ↔ H.tri.edge x.1 s ∈ H.linkEdges)
  /-- The new edge, which joins the poles, is not in the link. -/
  axis_notMem : ∀ (k : Fin 3) (a b : Fin 4) (hab : a ≠ b),
    IsPole ((missedNew k).succAbove (newOrder k a)) →
      IsPole ((missedNew k).succAbove (newOrder k b)) →
        H'.tri.edge (newTet k) ⟨{a, b}, Finset.card_pair hab⟩ ∉ H'.linkEdges

/-- A **lune H-move**: two faces with a common edge are opened into two tetrahedra inside `M`.
The edges of the link are carried to those of the link by the crushing, and the new edge of
valence two is not in the link; so when the common edge is in the link, one of its two copies is.
Read backwards it is allowed only when the edge that disappears is not in the link.

See more: gpt-modified-6j-symbols p.28
See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.8
Convention: opening the two faces is read as a crushing of the new triangulation, so that it is one of the same manifold; the clauses on the link name no copy of a split edge, which is left to both triangulations being H-triangulations. -/
structure LuneHMove (H : HTriangulation M L) (H' : HTriangulation M L')
    extends ZeroTwoMove H.tri H'.tri where
  /-- The new tetrahedra are crushed onto the two faces. -/
  crushes : CrushesTo H'.tri H.tri fun t => (keep t).1
  /-- The edges of the link are the images of those of the new link. -/
  link_iff : ∀ (t : H.tri.Tet) (s : TetEdge), H.tri.edge t s ∈ H.linkEdges ↔
    ∃ t' s', H.tri.edge t' s' = H.tri.edge t s ∧ H'.tri.edge (keep t').1 s' ∈ H'.linkEdges
  /-- The edge of valence two is not in the link. -/
  new_notMem : H'.tri.edge (pillow 0)
    ⟨{label 0 2, label 0 3}, Finset.card_pair ((label 0).injective.ne (by decide))⟩ ∉ H'.linkEdges

/-- A **bubble H-move**: a bubble move inside `M` on a face whose edge between the vertices named
`1` and `2` is in the link. That edge leaves the link and the two edges from the new vertex to its
ends enter it; every other old edge is in the link as before.

See more: gpt-modified-6j-symbols p.28
Convention: ungluing and inserting a ball is read as a crushing of the new triangulation, so that it is one of the same manifold. -/
structure BubbleHMove (H : HTriangulation M L) (H' : HTriangulation M L')
    extends BubbleMove H.tri H'.tri where
  /-- The new tetrahedra are crushed onto the face. -/
  crushes : CrushesTo H'.tri H.tri fun t => (keep t).1
  /-- The edge to be rerouted is in the link. -/
  old_mem : H.tri.edge outerSide.1
    ⟨{outerMap 1, outerMap 2}, Finset.card_pair (outerMap.injective.ne (by decide))⟩ ∈ H.linkEdges
  /-- The old edges in the new link are those of the old link but the rerouted one. -/
  link_iff : ∀ (t : H.tri.Tet) (s : TetEdge),
    H'.tri.edge (keep t).1 s ∈ H'.linkEdges ↔
      H.tri.edge t s ∈ H.linkEdges ∧ H.tri.edge t s ≠ H.tri.edge outerSide.1
        ⟨{outerMap 1, outerMap 2}, Finset.card_pair (outerMap.injective.ne (by decide))⟩
  /-- At the new vertex the link has the edges to the vertices named `1` and `2`. -/
  rerouted : ∀ (a : Fin 4) (ha : a ≠ 3), H'.tri.edge (pillow 0)
      ⟨{label 0 3, label 0 a}, Finset.card_pair ((label 0).injective.ne ha.symm)⟩ ∈ H'.linkEdges ↔
    a ≠ 0

/-- One step between H-triangulations of links isotopic to `L`: an isotopy, an H-move or an
inverse H-move. -/
def IsHStep (L : Set M) (X Y : Σ L' : Set M, HTriangulation M L') : Prop :=
  (Knot.AmbientIsotopic L X.1 ∧ Knot.AmbientIsotopic L Y.1) ∧
    (IsIsotopic X.2 Y.2 ∨ Nonempty (TwoThreeHMove X.2 Y.2) ∨ Nonempty (TwoThreeHMove Y.2 X.2) ∨
      Nonempty (LuneHMove X.2 Y.2) ∨ Nonempty (LuneHMove Y.2 X.2) ∨
        Nonempty (BubbleHMove X.2 Y.2) ∨ Nonempty (BubbleHMove Y.2 X.2))

/-- Two H-triangulations of `(M, L)`, the link being taken up to ambient isotopy, are **connected
by H-moves**: both are triangulations of links isotopic to `L`, and a finite sequence of
isotopies, H-moves and their inverses leads from one to the other through such triangulations.

See more: gpt-modified-6j-symbols p.28
See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.25
Convention: the moves are the three kinds of distinguished moves of BB p.25 (2↔3, 0↔2 i.e. lune, bubble), lune moves being H-moves in their own right; each stage is quasi-regular, as H-triangulations are; isotopy is a step, the link counting up to ambient isotopy. -/
def IsHMoveConnected (L : Set M) {L₁ L₂ : Set M} (H₁ : HTriangulation M L₁)
    (H₂ : HTriangulation M L₂) : Prop :=
  (Knot.AmbientIsotopic L L₁ ∧ Knot.AmbientIsotopic L L₂) ∧
    Relation.ReflTransGen (IsHStep L) ⟨L₁, H₁⟩ ⟨L₂, H₂⟩

end SpineCalculus

end
