/-
The octahedral triangulation of the exterior of a fundamental shadow link.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Fibres
import Canon.TuraevViro.GluedTetrahedra

/-!
# The octahedral triangulation of the exterior of a fundamental shadow link

A block less the six edges of its tetrahedron is, in each of its two layers, an ideal octahedron:
its six vertices are the strands, four of its faces are the triangles at the corners and the other
four are the hexagons, with their edges on strands shrunk.  Each octahedron is coned from its
centre, so gives one tetrahedron for each face.

In a tetrahedron on the face of the corner `i` the vertex `i` is the centre and another vertex `m`
is the strand between `i` and `m`.  In a tetrahedron on the hexagon opposite to `k` the vertex `k`
is the centre and another vertex `m` is the strand opposite to that between `k` and `m`.  So the
side opposite to `k` of the former is glued to the side opposite to `i` of the latter by the
exchange of `i` with `k` and of the other two vertices, the two layers are glued along the hexagons
by the identity, and the triangles at the two ends of an edge of the graph by its gluing.

## Main definitions

* `TuraevViro.ShadowLink.octSide`, `TuraevViro.ShadowLink.octPerm`: the gluings.
* `TuraevViro.ShadowLink.Exterior`: the space of the tetrahedra truncated at the strands.
* `TuraevViro.ShadowLink.octahedralTriangulation`: the triangulation of the exterior.
-/

noncomputable section

open FundamentalShadowLink

namespace TuraevViro.ShadowLink

variable {g : ℕ}

/-- The tetrahedra: a vertex of the graph, a layer, and a face of the octahedron, which is a
corner on the left or the hexagon opposite to a corner on the right. -/
abbrev OctTet (g : ℕ) : Type :=
  Fin g × Bool × (Fin 4 ⊕ Fin 4)

/-- The centre of the octahedron as a vertex of one of its tetrahedra. -/
def OctTet.centre (t : OctTet g) : Fin 4 :=
  Sum.elim id id t.2.2

/-- The vertices on the strands, all but the centre. -/
def OctTet.IsIdeal (t : OctTet g) (a : Fin 4) : Prop :=
  a ≠ t.centre

/-- The strand at a vertex other than the centre of a tetrahedron. -/
def OctTet.strandAt (t : OctTet g) (a : Fin 4) : Fin 6 :=
  Sum.elim (fun i => strandBetween i a) (fun k => strandBetween k a + 3) t.2.2

/-- The exchange of two vertices and of the other two. -/
def pairSwap (i k : Fin 4) : Equiv.Perm (Fin 4) :=
  Function.Involutive.toPerm (fun a => a ^^^ i ^^^ k) (fun a => by revert a i k; decide)

/-- The two vertices are exchanged. -/
theorem pairSwap_left (i k : Fin 4) : pairSwap i k i = k := by
  revert i k
  decide

/-- The two vertices are exchanged. -/
theorem pairSwap_right (i k : Fin 4) : pairSwap i k k = i := by
  revert i k
  decide

/-- The strand at a vertex does not change from the tetrahedron on a corner to that on a
hexagon. -/
theorem strandBetween_pairSwap {i k a : Fin 4} (hik : i ≠ k) (hi : a ≠ i) (hk : a ≠ k) :
    strandBetween k (pairSwap i k a) + 3 = strandBetween i a := by
  revert i k a
  decide

variable (D : FundamentalShadowLink g)

/-- An end of an edge of the graph is below the other end or the other way round. -/
theorem toLex_partner_lt {e : Fin g × Fin 4} (h : ¬ toLex e < toLex (D.partner e)) :
    toLex (D.partner e) < toLex (D.partner (D.partner e)) := by
  rw [D.partner_partner]
  exact lt_of_le_of_ne (not_lt.1 h) fun h' => D.partner_ne e (toLex.injective h')

/-- The layer across an edge and back is the layer itself. -/
theorem flipLayer_partner (e : Fin g × Fin 4) (b : Bool) :
    D.flipLayer (D.partner e) (D.flipLayer e b) = b := by
  simp only [flipLayer, D.gluing_partner, Equiv.Perm.sign_inv]
  split_ifs <;> simp

/-- The faces: those inside an octahedron, one for each corner and another hexagon, the hexagons,
and one in each layer for each edge of the graph. -/
abbrev OctFace : Type :=
  (Fin g × Bool × {p : Fin 4 × Fin 4 // p.1 ≠ p.2}) ⊕ (Fin g × Fin 4) ⊕
    ({e : Fin g × Fin 4 // toLex e < toLex (D.partner e)} × Bool)

/-- The sides of a face. -/
def sideOfFace : OctFace D × Bool → OctTet g × Fin 4
  | (Sum.inl (v, b, p), false) => ((v, b, Sum.inl p.1.1), p.1.2)
  | (Sum.inl (v, b, p), true) => ((v, b, Sum.inr p.1.2), p.1.1)
  | (Sum.inr (Sum.inl (v, k)), s) => ((v, s, Sum.inr k), k)
  | (Sum.inr (Sum.inr (e, b)), false) => ((e.1.1, b, Sum.inl e.1.2), e.1.2)
  | (Sum.inr (Sum.inr (e, b)), true) =>
    (((D.partner e.1).1, D.flipLayer e.1 b, Sum.inl (D.partner e.1).2), (D.partner e.1).2)

/-- The face of a side and the place of the side in it. -/
def faceOfSide : OctTet g × Fin 4 → OctFace D × Bool
  | ((v, b, Sum.inl i), a) =>
    if h : i ≠ a then (Sum.inl (v, b, ⟨(i, a), h⟩), false)
    else if he : toLex (v, i) < toLex (D.partner (v, i)) then
      (Sum.inr (Sum.inr (⟨(v, i), he⟩, b)), false)
    else (Sum.inr (Sum.inr (⟨D.partner (v, i), toLex_partner_lt D he⟩, D.flipLayer (v, i) b)), true)
  | ((v, b, Sum.inr k), a) =>
    if h : a ≠ k then (Sum.inl (v, b, ⟨(a, k), h⟩), true) else (Sum.inr (Sum.inl (v, k)), b)

/-- The two sides of each face of the octahedral triangulation. -/
def octSide : OctFace D × Bool ≃ OctTet g × Fin 4 where
  toFun := sideOfFace D
  invFun := faceOfSide D
  left_inv := by
    rintro ⟨(⟨v, b, ⟨⟨i, k⟩, h⟩⟩ | ⟨v, k⟩ | ⟨⟨e, he⟩, b⟩), _ | _⟩
    · simp [sideOfFace, faceOfSide, show i ≠ k from h]
    · simp [sideOfFace, faceOfSide, show i ≠ k from h]
    · simp [sideOfFace, faceOfSide]
    · simp [sideOfFace, faceOfSide]
    · simp [sideOfFace, faceOfSide, he]
    · simp [sideOfFace, faceOfSide, D.partner_partner, flipLayer_partner D,
        not_lt.2 he.le]
  right_inv := by
    rintro ⟨⟨v, b, i | k⟩, a⟩
    · simp only [faceOfSide]
      split_ifs with h he
      · rfl
      · obtain rfl : i = a := not_ne_iff.1 h
        rfl
      · obtain rfl : i = a := not_ne_iff.1 h
        simp [sideOfFace, D.partner_partner, flipLayer_partner D]
    · simp only [faceOfSide]
      split_ifs with h
      · rfl
      · obtain rfl : a = k := not_ne_iff.1 h
        rfl

/-- The gluing of each face. -/
def octPerm : OctFace D → Equiv.Perm (Fin 4)
  | Sum.inl (_, _, p) => pairSwap p.1.1 p.1.2
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (e, _)) => D.gluing e.1

/-- The exterior of the link: the glued tetrahedra, truncated at the strands. -/
abbrev Exterior : Type :=
  GluedSpace (octSide D) (octPerm D) OctTet.IsIdeal

/-- The octahedral triangulation of the exterior. -/
def octahedralTriangulation : GluedTetrahedra (Exterior D) where
  Tet := OctTet g
  Face := OctFace D
  side := octSide D
  perm := octPerm D
  perm_apex := by
    rintro (⟨v, b, p⟩ | ⟨v, k⟩ | ⟨e, b⟩)
    · exact pairSwap_right p.1.1 p.1.2
    · rfl
    · exact D.gluing_apply e.1
  ideal := OctTet.IsIdeal
  ideal_perm := by
    rintro (⟨v, b, p⟩ | ⟨v, k⟩ | ⟨e, b⟩) a ha
    · refine not_congr ?_
      show pairSwap p.1.1 p.1.2 a = p.1.2 ↔ a = p.1.1
      rw [(Equiv.injective _).eq_iff' (pairSwap_left p.1.1 p.1.2)]
    · exact Iff.rfl
    · refine not_congr ?_
      show D.gluing e.1 a = (D.partner e.1).2 ↔ a = e.1.2
      rw [← D.gluing_apply, (D.gluing e.1).injective.eq_iff]
  homeo := Homeomorph.refl _

end TuraevViro.ShadowLink

end
