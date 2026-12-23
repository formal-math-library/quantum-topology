/-
Triangulated surfaces whose boundary circles are closed by embedded discs.
-/
import Canon.CombinatorialMap.Basic
import Canon.Lemmas.StringNet.DiscWordMap
import Canon.SimplicialComplex.Ordered
import Canon.StringNet.ExtendedStateSpace
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The cell decomposition of an extended surface given by a triangulated surface with boundary

An extended surface with embedded discs is the closure of a surface with boundary: a disc is
glued to every boundary circle, with a marked point on the circle.  A triangulation of the
surface with a vertex at every marked point gives the closure a cell decomposition, whose
2-cells are the triangles and the discs.

## Main definitions

* `PreAbstractSimplicialComplex.Dart`: the ordered pairs of vertices that span an edge.
* `TuraevViro.DiscClosure K P v`: the cell decomposition of the closure.
* `TuraevViro.DiscClosure.toMap`, `orientation`, `base`: it as a combinatorial map with oriented
  edges and a first side of every 2-cell.
-/

namespace PreAbstractSimplicialComplex

variable {V : Type*} [LinearOrder V] (K : PreAbstractSimplicialComplex V)

/-- The darts of a complex: the ordered pairs of distinct vertices that span a face. -/
abbrev Dart : Type _ :=
  {p : V × V // p.1 ≠ p.2 ∧ {p.1, p.2} ∈ K.faces}

variable {K}

/-- The dart in the opposite direction. -/
def Dart.swap (d : K.Dart) : K.Dart :=
  ⟨(d.1.2, d.1.1), d.2.1.symm, Finset.pair_comm d.1.1 d.1.2 ▸ d.2.2⟩

/-- The edge of a dart, as an increasing pair. -/
def Dart.edge (d : K.Dart) : K.OrdEdge :=
  if h : d.1.1 < d.1.2 then ⟨d.1, h, d.2.2⟩
  else ⟨d.swap.1, lt_of_le_of_ne (not_lt.1 h) d.2.1.symm, d.swap.2.2⟩

theorem Dart.swap_swap (d : K.Dart) : d.swap.swap = d := rfl

/-- The exchange of the two directions of every edge. -/
def Dart.flip (K : PreAbstractSimplicialComplex V) : Equiv.Perm K.Dart :=
  Function.Involutive.toPerm Dart.swap Dart.swap_swap

theorem Dart.flip_apply (d : K.Dart) : Dart.flip K d = d.swap := rfl

theorem Dart.swap_ne (d : K.Dart) : d.swap ≠ d :=
  fun h => d.2.1 (congrArg (fun e : K.Dart => e.1.2) h)

theorem Dart.edge_eq_iff (d d' : K.Dart) : d.edge = d'.edge ↔ d' = d ∨ d' = d.swap := by
  obtain ⟨⟨a, b⟩, hab, _⟩ := d
  obtain ⟨⟨a', b'⟩, hab', _⟩ := d'
  simp only [ne_eq] at hab hab'
  unfold Dart.edge Dart.swap
  rcases lt_or_gt_of_ne hab with h | h <;> rcases lt_or_gt_of_ne hab' with h' | h'
  all_goals
    simp only [Subtype.ext_iff, Prod.ext_iff]
    constructor <;> rintro h'' <;> grind

theorem Dart.edge_surjective : Function.Surjective (Dart.edge : K.Dart → K.OrdEdge) :=
  fun e => ⟨⟨e.1, e.2.1.ne, e.2.2⟩, by simp [Dart.edge, e.2.1]; rfl⟩

/-- The darts `(x, y), (y, z), (z, x)` of an ordered triangle, or `(z, y), (y, x), (x, z)` when
`forward` is false. -/
def OrdTriangle.side (t : K.OrdTriangle) : Bool → Fin 3 → K.Dart
  | true, 0 => ⟨(t.1.1, t.1.2.1), t.2.1.ne, t.edge2.2.2⟩
  | true, 1 => ⟨(t.1.2.1, t.1.2.2), t.2.2.1.ne, t.edge0.2.2⟩
  | true, 2 => Dart.swap ⟨(t.1.1, t.1.2.2), (t.edge1).2.1.ne, t.edge1.2.2⟩
  | false, 0 => Dart.swap ⟨(t.1.2.1, t.1.2.2), t.2.2.1.ne, t.edge0.2.2⟩
  | false, 1 => Dart.swap ⟨(t.1.1, t.1.2.1), t.2.1.ne, t.edge2.2.2⟩
  | false, 2 => ⟨(t.1.1, t.1.2.2), (t.edge1).2.1.ne, t.edge1.2.2⟩

end PreAbstractSimplicialComplex

namespace TuraevViro

open PreAbstractSimplicialComplex

variable {n : ℕ} {ι : Type}

open Classical in
/-- A triangulated oriented surface with marked boundary circles, closed by discs, as a cell
decomposition of a closed oriented surface.  The surface is the complex `K`, with the set `P` of
the positively ordered triangles, and `v j` is the marked vertex of the circle `j`.  The data
are a rotation of the darts about their first vertices, and the 2-cell to the left of every
dart: an ordered triangle, or the disc glued to a circle.  A triangle `x < y < z` has the sides
`(x, y), (y, z), (z, x)` in this order when `(x, y, z)` is positive and `(z, y), (y, x), (x, z)`
otherwise; the disc `j` has a side that starts at `v j`.  Every vertex is on an edge, the complex
has dimension at most two, and the
vertices and 2-cells are the orbits of the rotation and of the face permutation.
The discs are closed discs embedded in the surface and pairwise disjoint: the sides of all the
discs start at distinct vertices, and each has a triangle opposite, so that the boundary of a
disc is a circle of `K` with no point in common with another one.

See more: kirillov-balsam-turaev-viro-extended-tqft p.22
See more: kirillov-balsam-turaev-viro-extended-tqft p.24
Convention: the cell decomposition of an extended surface in the special case of a triangulation outside the discs, the discs being cells and the marked points vertices; a 2-cell lies to the left of its sides. -/
structure DiscClosure (K : PreAbstractSimplicialComplex (Fin n)) (P : Set (Fin 3 → Fin n))
    (v : ι → Fin n) where
  /-- The next dart around the first vertex. -/
  rot : Equiv.Perm K.Dart
  /-- The 2-cell to the left of a dart. -/
  face : K.Dart → K.OrdTriangle ⊕ ι
  /-- The side of a disc that starts at the marked vertex. -/
  discBase : ι → K.Dart
  vert_surjective : ∀ x : Fin n, ∃ d : K.Dart, d.1.1 = x
  /-- The complex is two-dimensional: it has no simplex above the triangles. -/
  card_le_three : ∀ s ∈ K.faces, s.card ≤ 3
  vert_eq_iff : ∀ d d' : K.Dart, d.1.1 = d'.1.1 ↔ rot.SameCycle d d'
  face_eq_iff : ∀ d d' : K.Dart, face d = face d' ↔
    (rot⁻¹ * Dart.flip K).SameCycle d d'
  face_side : ∀ t : K.OrdTriangle,
    face (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) 0) = Sum.inl t
  next_side : ∀ (t : K.OrdTriangle) (i : Fin 3),
    (rot⁻¹ * Dart.flip K)
        (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i) =
      t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) (i + 1)
  face_discBase : ∀ j, face (discBase j) = Sum.inr j
  vert_discBase : ∀ j, (discBase j).1.1 = v j
  /-- The discs are embedded and disjoint: no vertex starts two sides of discs. -/
  disc_vertex_inj : ∀ (d d' : K.Dart) (j j' : ι), face d = Sum.inr j → face d' = Sum.inr j' →
    d.1.1 = d'.1.1 → d = d'
  /-- On the other side of every side of a disc lies a triangle. -/
  disc_opposite : ∀ (d : K.Dart) (j : ι), face d = Sum.inr j →
    ∃ t, face d.swap = Sum.inl t

namespace DiscClosure

variable {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  (S : DiscClosure K P v)

/-- The combinatorial map of the closed surface: the darts are the directed edges of the
complex, the other end of an edge its reverse, the vertices those of the complex, the edges its
increasing pairs and the faces its triangles and the discs.

See more: kirillov-balsam-turaev-viro-extended-tqft p.22 -/
def toMap : CombinatorialMapB K.Dart (Fin n) K.OrdEdge (K.OrdTriangle ⊕ ι) where
  rot := S.rot
  flip := Dart.flip K
  vert d := d.1.1
  edge := Dart.edge
  face := S.face
  flip_flip := Dart.swap_swap
  flip_ne := Dart.swap_ne
  vert_surjective := S.vert_surjective
  edge_surjective := Dart.edge_surjective
  face_surjective := by
    classical
    rintro (t | j)
    exacts [⟨_, S.face_side t⟩, ⟨_, S.face_discBase j⟩]
  vert_eq_iff := S.vert_eq_iff
  edge_eq_iff := Dart.edge_eq_iff
  face_eq_iff := S.face_eq_iff

/-- The orientation of the edges: the positive dart runs from the larger to the smaller
vertex. -/
def orientation : StringNet.Orientation S.toMap :=
  ⟨fun d => decide (d.1.2 < d.1.1), fun d => by
    rcases lt_or_gt_of_ne d.2.1 with h | h
    all_goals simp [toMap, Dart.flip_apply, Dart.swap, h, not_lt.2 h.le]⟩

open Classical in
/-- The first side of every 2-cell: the side `0` of a triangle, and the side of a disc that
starts at its marked vertex. -/
noncomputable def base : {b : K.OrdTriangle ⊕ ι → K.Dart // ∀ f, S.toMap.face (b f) = f} :=
  ⟨Sum.elim (fun t => t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) 0) S.discBase, by
    rintro (t | j)
    exacts [S.face_side t, S.face_discBase j]⟩

open Classical in
/-- The sides of a triangle are its three sides. -/
theorem walk_triangle (t : K.OrdTriangle) :
    StringNet.walk S.toMap (S.base.1 (Sum.inl t)) =
      [t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) 0,
        t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) 1,
        t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) 2] := by
  have h := S.next_side t
  set b := decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P) with hb
  have hne : t.side b 1 ≠ t.side b 0 := fun h' => by
    have hfst := congrArg (fun d : K.Dart => d.1.1) h'
    have hlt : t.1.1 < t.1.2.1 := t.2.1
    have hlt' : t.1.2.1 < t.1.2.2 := t.2.2.1
    rcases Bool.eq_false_or_eq_true b with hb' | hb' <;> rw [hb'] at hfst <;>
      simp only [OrdTriangle.side, Dart.swap] at hfst
    exacts [hlt.ne hfst.symm, hlt'.ne hfst]
  have hp : Function.minimalPeriod (S.toMap.rot⁻¹ * S.toMap.flip) (t.side b 0) = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine Function.minimalPeriod_eq_prime ?_ ?_
    · show (⇑(S.rot⁻¹ * Dart.flip K))^[3] _ = _
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_one, h, h, h]
      rfl
    · show ¬(S.rot⁻¹ * Dart.flip K) (t.side b 0) = t.side b 0
      rw [h]
      exact hne
  show List.iterate _ (t.side b 0) (Function.minimalPeriod _ (t.side b 0)) = _
  rw [hp]
  show [t.side b 0, (S.rot⁻¹ * Dart.flip K) (t.side b 0),
    (S.rot⁻¹ * Dart.flip K) ((S.rot⁻¹ * Dart.flip K) (t.side b 0))] = _
  rw [h, h]
  rfl

end DiscClosure

end TuraevViro
