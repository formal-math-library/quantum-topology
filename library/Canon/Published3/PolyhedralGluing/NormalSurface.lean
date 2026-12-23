/-
Normal surfaces in gluings of polyhedra and in triangulations.
-/
import Canon.Lemmas.Links3.PolyhedralGluing.CornerArc
import Canon.NormalSurfaces.Counting
import Canon.Published3.PolyhedralGluing.Triangulation

/-!
# Normal surfaces

A surface in a gluing of polyhedra is known from its arcs in the faces. The arcs of a normal surface
cut off corners, and so they are known from their numbers. In a triangulation these numbers are
given by the normal coordinates.

## Main definitions

* `Published3.PolyhedralGluing.Surface.ofCorners G w`: the surface with given numbers of arcs.
* `Published3.PolyhedralGluing.normalSurface hT hx`: the normal surface with the coordinates `x`.
-/

namespace Published3.PolyhedralGluing

open CombinatorialMap NormalSurfaces

variable {D : Type*} [Finite D] (G : PolyhedralGluing D)

/-- The **surface with given numbers of normal arcs**: `w d` of its arcs cut off the corner at which
the side `d` of a face starts, and it has no other arcs. The numbers must fit at the edges of the
polyhedra, where the two faces have equally many crossings, and at the corners of glued faces.

See more: lackenby-algorithms-3-manifold-theory p.13
Convention: the polyhedra of the source are tetrahedra; the discs that the arcs bound need not be normal. -/
def Surface.ofCorners (w : D → ℕ) (hflip : ∀ d, G.sideCount w (G.flip d) = G.sideCount w d)
    (hglue : ∀ d, G.glue d ≠ d → w (G.glue d) = w (G.next d)) : G.Surface where
  count := G.sideCount w
  arc := G.cornerArc w
  count_flip := hflip
  arc_arc := G.cornerArc_involutive
  arc_ne := G.cornerArc_ne
  sameCycle_arc := G.sameCycle_cornerArc
  passes_arc := G.passes_cornerArc
  count_glue := sideCount_glue hglue
  arc_glue := cornerArc_reverse_glue hglue

variable {n : ℕ} {T : PartialGluing n} (hT : IsOrientedGluing T) {x : Fin n × Fin 7 → ℕ}

/-- The number of normal arcs that cut off the corner at which the side `s` of a face starts. -/
def cornerNumber (x : Fin n × Fin 7 → ℕ) (s : Fin n × (⊤ : SimpleGraph (Fin 4)).Dart) : ℕ :=
  arcsAt x s.1 (tetrahedron.face s.2) s.2.fst

/-- The number of crossings with a side of a face, from the arcs at its two ends. -/
theorem sideCount_cornerNumber (s : Fin n × (⊤ : SimpleGraph (Fin 4)).Dart) :
    (ofTriangulation hT).sideCount (cornerNumber x) s =
      arcsAt x s.1 (tetrahedron.face s.2) s.2.fst +
        arcsAt x s.1 (tetrahedron.face s.2) s.2.snd := by
  have h : ∀ d, (tetrahedron.dual.rot d).fst = d.snd := by decide +kernel
  change _ + arcsAt x s.1 (tetrahedron.face (tetrahedron.dual.rot s.2))
    (tetrahedron.dual.rot s.2).fst = _
  rw [face_rot, h]
  rfl

/-- A square with an arc at one end of an edge in one of the two faces at the edge has an arc at the
other end in the other face. -/
theorem square_iff : ∀ (d : (⊤ : SimpleGraph (Fin 4)).Dart) (k : Fin 7), 4 ≤ k.val →
    ((tetrahedron.face (tetrahedron.flip d) ∈ discSide k ↔ d.snd ∈ discSide k) ↔
      (tetrahedron.face d ∈ discSide k ↔ d.fst ∈ discSide k)) ∧
    ((tetrahedron.face (tetrahedron.flip d) ∈ discSide k ↔ d.fst ∈ discSide k) ↔
      (tetrahedron.face d ∈ discSide k ↔ d.snd ∈ discSide k)) := by
  decide +kernel

/-- The two faces at an edge of a tetrahedron have equally many crossings with it. -/
theorem sideCount_cornerNumber_flip (s : Fin n × (⊤ : SimpleGraph (Fin 4)).Dart) :
    (ofTriangulation hT).sideCount (cornerNumber x) ((ofTriangulation hT).flip s) =
      (ofTriangulation hT).sideCount (cornerNumber x) s := by
  rw [sideCount_cornerNumber, sideCount_cornerNumber]
  change arcsAt x s.1 (tetrahedron.face (tetrahedron.flip s.2)) s.2.snd +
    arcsAt x s.1 (tetrahedron.face (tetrahedron.flip s.2)) s.2.fst = _
  simp only [arcsAt]
  rw [Finset.filter_congr fun k _ => and_congr_right fun hk => (square_iff s.2 k hk).1,
    Finset.filter_congr fun k _ => and_congr_right fun hk => (square_iff s.2 k hk).2]
  ring

/-- Two glued faces have equally many arcs at a corner. -/
theorem cornerNumber_glue (hx : SatisfiesMatching T x) (s : Fin n × (⊤ : SimpleGraph (Fin 4)).Dart)
    (hs : (ofTriangulation hT).glue s ≠ s) : cornerNumber x ((ofTriangulation hT).glue s) =
      cornerNumber x ((ofTriangulation hT).next s) := by
  obtain h | ⟨⟨f, σ⟩, h⟩ := Option.eq_none_or_eq_some (T.pairing (s.1, tetrahedron.face s.2))
  · exact absurd (gluedSide_of_eq_none h) hs
  have h1 : ∀ d, (tetrahedron.dual.rot d).fst = d.snd := by decide +kernel
  have h2 : ∀ d, d.snd ≠ tetrahedron.face d := by decide +kernel
  change cornerNumber x (gluedSide T s) =
    arcsAt x s.1 (tetrahedron.face (tetrahedron.dual.rot s.2)) (tetrahedron.dual.rot s.2).fst
  rw [gluedSide_of_eq_some h, face_rot, h1, hx _ _ _ _ h _ (h2 s.2), cornerNumber,
    face_glueSide σ (hT _ _ _ h), T.pairing_opposite _ _ _ h]
  rfl

/-- The **normal surface with given coordinates** in an oriented triangulation: `x (t, k)` is the
number of its discs of the type `k` in the tetrahedron `t`. The types `0` to `3` are the triangles
that cut off these corners, and the types `4`, `5` and `6` the squares that separate the corners
`01`, `02` and `03` from the other two.

See more: hass-lagarias-pippenger-complexity p.12
Convention: the source asks besides the matching equations that squares of at most one type occur in each tetrahedron; otherwise the surface has the arcs of the discs that `x` counts, but they bound other discs. -/
def normalSurface (hx : SatisfiesMatching T x) : (ofTriangulation hT).Surface :=
  .ofCorners _ (cornerNumber x) (sideCount_cornerNumber_flip hT) (cornerNumber_glue hT hx)

end Published3.PolyhedralGluing
