/-
Tests for the normal surfaces in gluings of polyhedra and in triangulations.
-/
import Canon.Lemmas.Links3.PolyhedralGluing.DiscTypes
import Canon.Lemmas.Links3.PolyhedralGluing.Examples
import Canon.Lemmas.Links3.PolyhedralGluing.NormalDiscs
import Canon.Published3.PolyhedralGluing.NormalSurface

/-!
# Tests

* The number of points of a normal surface on an edge, in terms of its coordinates.
* If squares of at most one type occur in each tetrahedron, the discs are triangles and squares,
  with the given numbers. An example is a square in a tetrahedron.
* The number of arcs that cut off a corner of a face. The surface with one arc at each corner is the
  union of the links of the vertices.
-/

namespace Published3.PolyhedralGluing.NormalSurfaceSanity

open CombinatorialMap NormalSurfaces

variable {n : ℕ} {T : PartialGluing n} (hT : IsOrientedGluing T) {x : Fin n × Fin 7 → ℕ}
  (hx : SatisfiesMatching T x)

/-- The **points on an edge**: one for each triangle at an end of the edge and one for each square
that separates its ends. -/
theorem count_normalSurface (t : Fin n) (d : (⊤ : SimpleGraph (Fin 4)).Dart) :
    (normalSurface hT hx).count (t, d) = x (t, d.fst.castLE (by norm_num)) +
      x (t, d.snd.castLE (by norm_num)) +
        ∑ k : Fin 7 with 4 ≤ k.val ∧ ¬(d.fst ∈ discSide k ↔ d.snd ∈ discSide k), x (t, k) := by
  have h : ∀ (d : (⊤ : SimpleGraph (Fin 4)).Dart) (k : Fin 7), 4 ≤ k.val →
      (tetrahedron.face d ∈ discSide k ↔ d.fst ∈ discSide k) ∧
        ¬(tetrahedron.face d ∈ discSide k ↔ d.snd ∈ discSide k) ∧
          ¬(d.fst ∈ discSide k ↔ d.snd ∈ discSide k) ∨
      ¬(tetrahedron.face d ∈ discSide k ↔ d.fst ∈ discSide k) ∧
        (tetrahedron.face d ∈ discSide k ↔ d.snd ∈ discSide k) ∧
          ¬(d.fst ∈ discSide k ↔ d.snd ∈ discSide k) ∨
      ¬(tetrahedron.face d ∈ discSide k ↔ d.fst ∈ discSide k) ∧
        ¬(tetrahedron.face d ∈ discSide k ↔ d.snd ∈ discSide k) ∧
          (d.fst ∈ discSide k ↔ d.snd ∈ discSide k) := by decide +kernel
  refine (sideCount_cornerNumber hT (t, d)).trans ?_
  simp only [arcsAt, Finset.sum_filter]
  rw [add_add_add_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : 4 ≤ k.val
  · obtain ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ := h d k hk
    · rw [if_pos ⟨hk, h1⟩, if_neg fun h => h2 h.2, if_pos ⟨hk, h3⟩, add_zero]
    · rw [if_neg fun h => h1 h.2, if_pos ⟨hk, h2⟩, if_pos ⟨hk, h3⟩, zero_add]
    · rw [if_neg fun h => h1 h.2, if_neg fun h => h2 h.2, if_neg fun h => h.2 h3, add_zero]
  · simp [hk]

/-- **Triangles and squares with the given numbers**: if squares of at most one type occur in each
tetrahedron, then the surface has `x (t, k)` discs in the tetrahedron `t` that separate the corners
in `discSide k` from the others, that is, that meet exactly the edges between these and those. -/
theorem card_disc (h : HasOneSquareType x) (t : Fin n) (k : Fin 7) :
    Nat.card {δ : (normalSurface hT hx).Disc // ∀ d : (⊤ : SimpleGraph (Fin 4)).Dart,
      (∃ p : Crossing (normalSurface hT hx).count,
        p.1 = (t, d) ∧ (normalSurface hT hx).disc p = δ) ↔
          ¬ (d.fst ∈ discSide k ↔ d.snd ∈ discSide k)} = x (t, k) :=
  card_disc_normalSurface hT hx h t k

/-- These discs are normal: each of them meets an edge of a tetrahedron at most once. -/
theorem eq_of_disc_eq (h : HasOneSquareType x) (p q : Crossing (normalSurface hT hx).count)
    (hpq : p.1 = q.1) (hd : (normalSurface hT hx).disc p = (normalSurface hT hx).disc q) : p = q :=
  eq_of_disc_eq_normalSurface hT hx h hpq hd

/-- One tetrahedron with free faces. -/
def free : PartialGluing 1 where
  pairing _ := none
  pairing_symm _ _ _ h := nomatch h
  pairing_ne _ _ _ h := nomatch h
  pairing_opposite _ _ _ h := nomatch h

/-- The surface that is one square between the edges `01` and `23` of a tetrahedron. -/
def square : (ofTriangulation (G := free) fun _ _ _ h => nomatch h).Surface :=
  normalSurface _ (x := Pi.single (0, 4) 1) fun _ _ _ _ h => nomatch h

/-- The square meets the four other edges once, and its boundary has **four arcs**. -/
theorem square_arc (p : Crossing square.count) :
    let next (q : Crossing square.count) := (square.arc q).reverse _ square.count_flip
    next (next (next (next p))) = p ∧ next (next p) ≠ p := by
  revert p
  decide +kernel

/-- The **number of arcs** of a surface that cut off the corner between two sides of a face with
more than two sides. -/
theorem card_corner {D : Type*} [Finite D] (G : PolyhedralGluing D) {w : D → ℕ}
    (hflip : ∀ d, G.sideCount w (G.flip d) = G.sideCount w d)
    (hglue : ∀ d, G.glue d ≠ d → w (G.glue d) = w (G.next d)) {d : D}
    (hd : G.next (G.next d) ≠ d) :
    Nat.card {p : Crossing (Surface.ofCorners G w hflip hglue).count //
      p.1 = G.next d ∧ ((Surface.ofCorners G w hflip hglue).arc p).1 = d} = w (G.next d) := by
  have h0 (i : Fin (w (G.next d))) : i.1 < w (G.next d) + w (G.next (G.next d)) := by omega
  let f (i : Fin (w (G.next d))) : {p : Crossing (Surface.ofCorners G w hflip hglue).count //
      p.1 = G.next d ∧ ((Surface.ofCorners G w hflip hglue).arc p).1 = d} :=
    ⟨⟨G.next d, i.1, h0 i⟩, rfl, (G.cornerArc_of_lt (p := ⟨G.next d, i.1, h0 i⟩) i.2).1.trans
      (G.next.symm_apply_apply d)⟩
  refine (Nat.card_eq_of_bijective f ⟨fun i j h => ?_, fun p => ?_⟩).symm.trans (Nat.card_fin _)
  · exact Fin.ext (congrArg (fun p => p.1.2.1) h :)
  · obtain ⟨p, h1, h2⟩ := p
    have h3 : p.2.1 < w p.1 := by
      by_contra h3
      exact hd (h1 ▸ (G.cornerArc_of_le (not_lt.1 h3)).1.symm.trans h2)
    exact ⟨⟨p.2.1, h1 ▸ h3⟩, Subtype.ext (Crossing.ext_val h1.symm rfl)⟩

/-- One arc at each corner: the **links of the vertices**. -/
theorem ofCorners_eq_vertexLink {D : Type*} [Finite D] (G : PolyhedralGluing D) {w : D → ℕ}
    (hflip : ∀ d, G.sideCount w (G.flip d) = G.sideCount w d)
    (hglue : ∀ d, G.glue d ≠ d → w (G.glue d) = w (G.next d)) (hw : ∀ d, w d = 1) :
    Surface.ofCorners G w hflip hglue = G.vertexLink := by
  obtain rfl : w = 1 := funext hw
  refine Surface.ext rfl (heq_of_eq (funext fun p => ?_))
  obtain ⟨d, i, hi⟩ := p
  obtain rfl | rfl : i = 0 ∨ i = 1 := by
    have : i < 2 := hi
    omega
  · exact Crossing.ext_val rfl rfl
  · exact Crossing.ext_val rfl rfl

/-- If squares of at most one type occur in each tetrahedron, the discs are **triangles and
squares**: the walk along the boundary of a disc, which follows an arc and then goes over to the
other face at its end, comes back after three or four arcs. -/
theorem triangle_or_square (h : HasOneSquareType x) (p : Crossing (normalSurface hT hx).count) :
    (normalSurface hT hx).step^[3] p = p ∨ (normalSurface hT hx).step^[4] p = p :=
  iterate_step_normalSurface h p

end Published3.PolyhedralGluing.NormalSurfaceSanity
