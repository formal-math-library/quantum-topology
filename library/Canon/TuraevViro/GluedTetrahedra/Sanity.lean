/-
Tests of the triangulations by glued tetrahedra.
-/
import Canon.TuraevViro.GluedTetrahedra
import Canon.Lemmas.TuraevViro.GluedTetrahedra
import Canon.Lemmas.TuraevViro.EdgeClasses
import Canon.Lemmas.Topology.SimplexBall
import Canon.Manifold.Models.ClosedBallDouble
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Bool
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation

/-!
# Tests of the triangulations by glued tetrahedra

The examples are the doubled tetrahedron (two tetrahedra glued along all four sides by the
identity: a triangulation of the 3-sphere, or of a ball when vertices are cut off), the rotated
tetrahedron (one tetrahedron, two of whose sides are glued to the two others), the ideal
triangulation of the complement of the figure-eight knot by two tetrahedra, and the boundary of
the 4-simplex.  Their edges and vertices are counted.  The general tests say what a gluing
identifies, and that the order in which the two sides of a face are listed changes neither the
space nor the edges nor the vertices.

The space of a gluing is tested as well: it is compact; points with no vanishing barycentric
coordinate are glued to nothing; a point on a side is glued to the point with the same coordinates
on the partner side; the corner at an ideal vertex is cut off; the points at the vertices that are
not ideal correspond to the vertices of the triangulation.  A triangulated space is determined up
to homeomorphism by the gluing and is compact, so Euclidean space has no triangulation of this
kind; two tetrahedra glued along their whole boundaries triangulate the 3-sphere, and not two
disjoint 3-spheres; with one vertex ideal they triangulate the closed 3-ball, a partially ideal
triangulation.

Two groups of tests are about gluing maps that are not the identity.  The midpoints of the edges
of the tetrahedra are glued in the space exactly as the edges of the triangulation are, so the
edges are as many as these points.  The relabelled double is the doubled tetrahedron after the
vertices of its second tetrahedron have been renamed by a permutation, which becomes the gluing
map of every face: its space identifies exactly the points that have the same coordinates in the
old names, it is homeomorphic to the space of the doubled tetrahedron by the renaming, and without
ideal vertices it is the 3-sphere.

Three more gluings are counted.  The gluing of the figure-eight triangulation without ideal
vertices has two tetrahedra, four faces, two edges and one vertex.  The Gieseking gluing, an ideal
triangulation by one tetrahedron, has one edge.  An ideal triangulation by two tetrahedra in which
all twelve edges of the tetrahedra are glued together has one edge.
-/

namespace TuraevViro.GluedTetrahedra

variable {X : Type*} [TopologicalSpace X] (T : GluedTetrahedra X)

/-- The truncated tetrahedron carried by the tetrahedron `t` of a triangulation: the standard
tetrahedron with the corners at the ideal vertices of `t` cut off. -/
abbrev cell (t : T.Tet) : Set (Fin 4 → ℝ) :=
  truncatedTetrahedron (T.ideal t)

/-- One gluing step on the points of the truncated tetrahedra of a triangulation. -/
abbrev GlueStep (p q : Σ t : T.Tet, T.cell t) : Prop :=
  TuraevViro.GlueStep T.side T.perm T.ideal p q

/-- The space glued from the tetrahedra of a triangulation, of which `T.homeo` is a homeomorphism
onto the triangulated space. -/
abbrev realization : Type :=
  GluedSpace T.side T.perm T.ideal

end TuraevViro.GluedTetrahedra

namespace TuraevViro.GluedTetrahedraSanity

open GluedTetrahedra Set

variable {M : Type*} [TopologicalSpace M]

/-! ### The data of a gluing -/

/-- The two sides of the faces are all the sides of the tetrahedra: a gluing of `n` tetrahedra has
`2 n` faces. -/
theorem card_face (T : GluedTetrahedra M) : Fintype.card T.Face = 2 * Fintype.card T.Tet := by
  have h := Fintype.card_congr T.side
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h
  omega

/-- Three pairs of sides cannot be the faces of a gluing of a single tetrahedron. -/
theorem not_exists_card_tet_one_card_face_three :
    ¬ ∃ T : GluedTetrahedra M, Fintype.card T.Tet = 1 ∧ Fintype.card T.Face = 3 := by
  rintro ⟨T, h1, h3⟩
  have := card_face T
  omega

/-- Every side of every tetrahedron is one of the two sides of exactly one face. -/
theorem existsUnique_side (T : GluedTetrahedra M) (t : T.Tet) (a : Fin 4) :
    ∃! p : T.Face × Bool, T.side p = (t, a) :=
  T.side.bijective.existsUnique (t, a)

/-- The gluing map of a face takes the three vertices of its first side onto the three vertices of
its second side. -/
theorem image_perm_erase_apex (T : GluedTetrahedra M) (f : T.Face) :
    (Finset.univ.erase (T.side (f, false)).2).image (T.perm f) =
      Finset.univ.erase (T.side (f, true)).2 := by
  ext b
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [← T.perm_apex f]
    exact fun h => ha ((T.perm f).injective h)
  · intro hb
    refine ⟨(T.perm f).symm b, fun h => hb ?_, by simp⟩
    rw [← T.perm_apex f, ← h]
    simp

/-- Two sides opposite to different vertices are not glued by the identity of the vertices. -/
theorem perm_ne_one (T : GluedTetrahedra M) (f : T.Face)
    (h : (T.side (f, false)).2 ≠ (T.side (f, true)).2) : T.perm f ≠ 1 := by
  intro h1
  have := T.perm_apex f
  rw [h1] at this
  exact h this

/-- The gluing map of a face is determined by what it does on the three vertices of the first
side: the vertex opposite to the side has only one place left to go. -/
theorem perm_eq_of_eqOn (T : GluedTetrahedra M) (f : T.Face) (σ : Equiv.Perm (Fin 4))
    (h : ∀ b, b ≠ (T.side (f, false)).2 → σ b = T.perm f b) : σ = T.perm f := by
  have key : σ (T.side (f, false)).2 = T.perm f (T.side (f, false)).2 := by
    by_contra hne
    have hc : σ.symm (T.perm f (T.side (f, false)).2) ≠ (T.side (f, false)).2 :=
      fun hc => hne ((Equiv.symm_apply_eq σ).1 hc).symm
    have h2 := h _ hc
    rw [Equiv.apply_symm_apply] at h2
    exact hc ((T.perm f).injective h2).symm
  ext b
  by_cases hb : b = (T.side (f, false)).2
  · rw [hb, key]
  · rw [h b hb]

/-- Vertices of tetrahedra joined by a chain of gluings are ideal together. -/
theorem ideal_iff_of_eqvGen (T : GluedTetrahedra M) {x y : T.Tet × Fin 4}
    (h : Relation.EqvGen T.VertexStep x y) : T.ideal x.1 x.2 ↔ T.ideal y.1 y.2 := by
  induction h with
  | rel x y hxy =>
    obtain ⟨f, h1, h2, rfl⟩ := hxy
    rw [h1]
    exact (T.ideal_perm f x.2 h2).symm
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-! ### Edges and vertices of a gluing -/

/-- The edge of the triangulation carried by the edge `s` of the tetrahedron `t` is the class of
the pair `(t, s)` under the gluings of edges. -/
theorem edge_eq_mk (T : GluedTetrahedra M) (t : T.Tet) (s : TetEdge) :
    T.edge t s = Quot.mk T.EdgeStep (t, s) :=
  rfl

/-- Every edge of the triangulation is carried by an edge of a tetrahedron. -/
theorem edge_surjective (T : GluedTetrahedra M) (e : T.Edge) : ∃ t s, T.edge t s = e := by
  induction e using Quot.ind with
  | _ x => exact ⟨x.1, x.2, rfl⟩

/-- An edge of the first side of a face and its image under the gluing map, an edge of the second
side, carry the same edge of the triangulation. -/
theorem edge_eq_edge_of_glued (T : GluedTetrahedra M) (f : T.Face) (s s' : TetEdge)
    (hs : (T.side (f, false)).2 ∉ s.1) (hs' : s'.1 = s.1.image (T.perm f)) :
    T.edge (T.side (f, false)).1 s = T.edge (T.side (f, true)).1 s' :=
  Quot.sound ⟨f, rfl, hs, rfl, hs'⟩

/-- A vertex of the first side of a face and its image under the gluing map, when they are not
ideal, are the same vertex of the triangulation. -/
theorem vertex_eq_vertex_of_glued (T : GluedTetrahedra M) (f : T.Face) (b : Fin 4)
    (hb : b ≠ (T.side (f, false)).2) (h : ¬ T.ideal (T.side (f, false)).1 b)
    (h' : ¬ T.ideal (T.side (f, true)).1 (T.perm f b)) :
    (Quot.mk _ ⟨((T.side (f, false)).1, b), h⟩ : T.Vertex) =
      Quot.mk _ ⟨((T.side (f, true)).1, T.perm f b), h'⟩ :=
  Quot.sound ⟨f, rfl, hb, rfl⟩

/-- A triangulation has a vertex exactly when some vertex of some tetrahedron is not ideal. -/
theorem nonempty_vertex_iff (T : GluedTetrahedra M) :
    Nonempty T.Vertex ↔ ∃ t a, ¬ T.ideal t a := by
  constructor
  · rintro ⟨v⟩
    induction v using Quot.ind with
    | _ x => exact ⟨x.1.1, x.1.2, x.2⟩
  · rintro ⟨t, a, h⟩
    exact ⟨Quot.mk _ ⟨(t, a), h⟩⟩

/-- An ideal triangulation, all of whose vertices are cut off, has no vertices. -/
theorem isEmpty_vertex (T : GluedTetrahedra M) (h : ∀ t a, T.ideal t a) : IsEmpty T.Vertex :=
  ⟨fun v => Quot.ind (β := fun _ => False) (fun x => x.2 (h _ _)) v⟩

/-! ### The doubled tetrahedron -/

/-- The doubled tetrahedron: two tetrahedra, each side of the first glued to the same side of the
second by the identity of the vertices, as a triangulation of the space that they glue.  The
vertices `a` with `I a` are ideal in both tetrahedra. -/
abbrev doubled (I : Fin 4 → Prop) :
    GluedTetrahedra (GluedSpace (Equiv.prodComm (Fin 4) Bool) (fun _ => 1) fun _ => I) where
  Tet := Bool
  Face := Fin 4
  side := Equiv.prodComm (Fin 4) Bool
  perm _ := 1
  perm_apex _ := rfl
  ideal _ := I
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The doubled tetrahedron of these tests is the example `doubledTetrahedron` of the lemma
library, on which the tests of the colourings and of the state sums rest. -/
theorem doubled_eq_doubledTetrahedron (I : Fin 4 → Prop) : doubled I = doubledTetrahedron I :=
  rfl

/-- In the doubled tetrahedron, two edges of tetrahedra carry the same edge of the triangulation
exactly when they have the same two vertices. -/
theorem edge_doubled_eq_iff (I : Fin 4 → Prop) (t t' : Bool) (s s' : TetEdge) :
    (doubled I).edge t s = (doubled I).edge t' s' ↔ s = s' := by
  constructor
  · intro h
    have hf : ∀ x y : Bool × TetEdge, (doubled I).EdgeStep x y → x.2 = y.2 := by
      rintro x y ⟨f, -, -, -, h⟩
      refine Subtype.ext ?_
      rw [h]
      exact (Finset.image_id).symm
    exact congrArg (Quot.lift (fun x : Bool × TetEdge => x.2) hf) h
  · rintro rfl
    have key : (doubled I).edge false s = (doubled I).edge true s := by
      obtain ⟨f, hf⟩ : ∃ f : Fin 4, f ∉ s.1 := by
        by_contra hcon
        have h4 := Finset.card_le_card
          (fun a _ => by_contra fun ha => hcon ⟨a, ha⟩ : (Finset.univ : Finset (Fin 4)) ⊆ s.1)
        rw [s.2] at h4
        simp at h4
      exact Quot.sound ⟨f, rfl, hf, rfl, (Finset.image_id).symm⟩
    cases t <;> cases t'
    exacts [rfl, key, key.symm, rfl]

/-- The doubled tetrahedron has six edges, whichever vertices are ideal. -/
theorem card_edge_doubled (I : Fin 4 → Prop) : Nat.card (doubled I).Edge = 6 := by
  have e : (doubled I).Edge ≃ TetEdge :=
    { toFun := Quot.lift (fun x : Bool × TetEdge => x.2) (by
        rintro x y h
        exact (edge_doubled_eq_iff I x.1 y.1 x.2 y.2).1 (Quot.sound h))
      invFun := fun s => (doubled I).edge false s
      left_inv := by
        intro v
        induction v using Quot.ind with
        | _ x => exact (edge_doubled_eq_iff I false x.1 x.2 x.2).2 rfl
      right_inv := fun s => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

/-- The vertices of the doubled tetrahedron are its vertices that are not ideal. -/
theorem card_vertex_doubled (I : Fin 4 → Prop) :
    Nat.card (doubled I).Vertex = Nat.card {a : Fin 4 // ¬ I a} := by
  have hne : ∀ a : Fin 4, a ≠ a + 1 := by decide
  refine Nat.card_congr
    { toFun := Quot.lift (fun x : {x : Bool × Fin 4 // ¬ I x.2} => ⟨x.1.2, x.2⟩) ?_
      invFun := fun a => Quot.mk _ ⟨(false, a.1), a.2⟩
      left_inv := ?_
      right_inv := fun a => rfl }
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨f, -, -, h⟩
    exact Subtype.ext (congrArg Prod.snd h).symm
  · intro v
    induction v using Quot.ind with
    | _ x =>
      obtain ⟨⟨t, a⟩, ha⟩ := x
      cases t
      · rfl
      · exact Quot.sound ⟨a + 1, rfl, hne a, rfl⟩

/-- Without ideal vertices the doubled tetrahedron has four vertices. -/
theorem card_vertex_doubled_of_forall_not :
    Nat.card (doubled fun _ => False).Vertex = 4 := by
  rw [card_vertex_doubled]
  simp

/-- With the vertex `0` ideal, a partially ideal triangulation of a ball, the doubled tetrahedron
has three vertices: the ideal one is not counted. -/
theorem card_vertex_doubled_eq_zero : Nat.card (doubled fun a => a = 0).Vertex = 3 := by
  rw [card_vertex_doubled, Nat.card_eq_fintype_card]
  decide

/-- The doubled tetrahedron without ideal vertices has the Euler characteristic of a closed
3-manifold: vertices minus edges plus faces minus tetrahedra is `4 - 6 + 4 - 2 = 0`. -/
theorem euler_doubled :
    (Nat.card (doubled fun _ => False).Vertex : ℤ)
        - Nat.card (doubled fun _ => False).Edge +
      Fintype.card (doubled fun _ => False).Face - Fintype.card (doubled fun
          _ => False).Tet = 0 := by
  rw [card_vertex_doubled_of_forall_not, card_edge_doubled]
  rfl

/-! ### The rotated tetrahedron -/

/-- The sides of the two faces of the rotated tetrahedron: the first face has the sides opposite
to the vertices `0` and `1`, the second the sides opposite to `2` and `3`. -/
def rotatedSide : Fin 2 × Bool ≃ Unit × Fin 4 where
  toFun p := ((), match p with
    | (0, false) => 0
    | (0, true) => 1
    | (1, false) => 2
    | (1, true) => 3)
  invFun q := match q.2 with
    | 0 => (0, false)
    | 1 => (0, true)
    | 2 => (1, false)
    | 3 => (1, true)
  left_inv := by decide
  right_inv := by decide

/-- The rotated tetrahedron: one tetrahedron without ideal vertices, two of whose sides are glued
to the two others: the side opposite to `0` to the side opposite to `1`, and the side opposite to
`2` to the side opposite to `3`, both times by the rotation `0 ↦ 1 ↦ 2 ↦ 3 ↦ 0` of the vertices,
as a triangulation of the space that it glues.  Its gluing maps are not involutions. -/
abbrev rotated :
    GluedTetrahedra (GluedSpace rotatedSide (fun _ => Equiv.addRight 1) fun _ _ => False) where
  Tet := Unit
  Face := Fin 2
  side := rotatedSide
  perm _ := Equiv.addRight 1
  perm_apex := by decide
  ideal _ _ := False
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The rotated tetrahedron of these tests is the example `rotatedTetrahedron` of the lemma
library, on which the tests of the colourings and of the state sums rest. -/
theorem rotated_eq_rotatedTetrahedron : rotated = rotatedTetrahedron :=
  rfl

/-- In the rotated tetrahedron, two edges of the tetrahedron carry the same edge of the
triangulation exactly when both or neither of them are among the two diagonals `{0, 2}` and
`{1, 3}`: the four edges `{0, 1}`, `{1, 2}`, `{2, 3}`, `{0, 3}` are glued to one edge, and the
two diagonals to another. -/
theorem edge_rotated_eq_iff (s s' : TetEdge) :
    rotated.edge () s = rotated.edge () s' ↔
      (s.1 = {0, 2} ∨ s.1 = {1, 3} ↔ s'.1 = {0, 2} ∨ s'.1 = {1, 3}) := by
  have h : rotated.edge () s = rotated.edge () s' ↔
      rotatedTetrahedron.isDiagonal s = rotatedTetrahedron.isDiagonal s' :=
    ⟨fun h => congrArg rotatedTetrahedron.edgeEquiv h,
      fun h => rotatedTetrahedron.edgeEquiv.injective h⟩
  rw [h]
  simp only [rotatedTetrahedron.isDiagonal, decide_eq_decide]

/-- The rotated tetrahedron has two edges. -/
theorem card_edge_rotated : Nat.card rotated.Edge = 2 :=
  rotatedTetrahedron.card_edge

/-- The four vertices of the rotated tetrahedron are glued to one vertex. -/
theorem card_vertex_rotated : Nat.card rotated.Vertex = 1 :=
  rotatedTetrahedron.card_vertex

/-- The rotated tetrahedron has the Euler characteristic of a closed 3-manifold: vertices minus
edges plus faces minus tetrahedra is `1 - 2 + 2 - 1 = 0`. -/
theorem euler_rotated :
    (Nat.card rotated.Vertex : ℤ) - Nat.card rotated.Edge + Fintype.card rotated.Face -
      Fintype.card rotated.Tet = 0 := by
  rw [card_vertex_rotated, card_edge_rotated]
  rfl

/-! ### The figure-eight knot complement -/

/-- The gluing maps of the four faces of the figure-eight triangulation. -/
def figureEightPerm (f : Fin 4) : Equiv.Perm (Fin 4) where
  toFun := ![![0, 1, 3, 2], ![1, 2, 3, 0], ![2, 3, 1, 0], ![2, 1, 0, 3]] f
  invFun := ![![0, 1, 3, 2], ![3, 0, 1, 2], ![3, 2, 0, 1], ![2, 1, 0, 3]] f
  left_inv := by revert f; decide
  right_inv := by revert f; decide

/-- The sides of the four faces of the figure-eight triangulation: the first side of the face `f`
is the side of the first tetrahedron opposite to its vertex `f`, and the second side is the side
of the second tetrahedron opposite to the image of `f` under the gluing map. -/
def figureEightSide : Fin 4 × Bool ≃ Bool × Fin 4 where
  toFun p := (p.2, if p.2 then figureEightPerm p.1 p.1 else p.1)
  invFun q := (if q.1 then ![0, 2, 1, 3] q.2 else q.2, q.1)
  left_inv := by decide
  right_inv := by decide

/-- The ideal triangulation of the complement of the figure-eight knot by two tetrahedra, as a
triangulation of the space that they glue: each of the four sides of the first tetrahedron is glued
to a side of the second one, and all vertices are ideal.  It has two edges, each carried by six
edges of the tetrahedra, and no vertex. -/
abbrev figureEight :
    GluedTetrahedra (GluedSpace figureEightSide figureEightPerm fun _ _ => True) where
  Tet := Bool
  Face := Fin 4
  side := figureEightSide
  perm := figureEightPerm
  perm_apex _ := rfl
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- One step of a walk along the gluings of the figure-eight triangulation, from an edge of a
tetrahedron to an edge of the other tetrahedron glued to it: from the first tetrahedron across the
first face whose first side contains the edge, from the second tetrahedron back across the last
face whose second side contains the edge. -/
def figureEightWalk (x : Bool × TetEdge) : Bool × TetEdge :=
  if x.1 then
    (false, ⟨x.2.1.image (figureEightPerm (if 3 ∉ x.2.1 then 3 else if 1 ∉ x.2.1 then 2 else
        1)).symm,
      (Finset.card_image_of_injective _ (Equiv.injective _)).trans x.2.2⟩)
  else
    (true, ⟨x.2.1.image (figureEightPerm (if 0 ∉ x.2.1 then 0 else if 1 ∉ x.2.1 then 1 else 2)),
      (Finset.card_image_of_injective _ (Equiv.injective _)).trans x.2.2⟩)

/-- A step of the walk does not change the edge of the figure-eight triangulation. -/
theorem edge_figureEightWalk (x : Bool × TetEdge) :
    figureEight.edge (figureEightWalk x).1 (figureEightWalk x).2 = figureEight.edge x.1 x.2 := by
  have h : ∀ x : Bool × TetEdge,
      (∃ f : Fin 4, x.1 = (figureEightSide (f, false)).1 ∧ (figureEightSide (f, false)).2 ∉ x.2.1 ∧
        (figureEightWalk x).1 = (figureEightSide (f, true)).1 ∧
          (figureEightWalk x).2.1 = x.2.1.image (figureEightPerm f)) ∨
      ∃ f : Fin 4, (figureEightWalk x).1 = (figureEightSide (f, false)).1 ∧
        (figureEightSide (f, false)).2 ∉ (figureEightWalk x).2.1 ∧
          x.1 = (figureEightSide (f, true)).1 ∧
            x.2.1 = (figureEightWalk x).2.1.image (figureEightPerm f) := by
    decide +kernel
  rcases h x with h | h
  · exact (Quot.sound h).symm
  · exact Quot.sound h

/-- The edges of the figure-eight triangulation: two edges of tetrahedra carry the same edge of
the triangulation exactly when both or neither of them are among the six listed ones. -/
theorem edge_figureEight_eq_iff (t t' : Bool) (s s' : TetEdge) :
    figureEight.edge t s = figureEight.edge t' s' ↔
      ((t, s.1) ∈ ({(false, {0, 1}), (false, {1, 3}), (false, {2, 3}), (true, {0, 3}),
          (true, {1, 2}), (true, {2, 3})} : Finset (Bool × Finset (Fin 4))) ↔
        (t', s'.1) ∈ ({(false, {0, 1}), (false, {1, 3}), (false, {2, 3}), (true, {0, 3}),
          (true, {1, 2}), (true, {2, 3})} : Finset (Bool × Finset (Fin 4)))) := by
  constructor
  · intro h
    have hc : ∀ x y : Bool × TetEdge, figureEight.EdgeStep x y →
        decide ((x.1, x.2.1) ∈ ({(false, {0, 1}), (false, {1, 3}), (false, {2, 3}), (true, {0, 3}),
          (true, {1, 2}), (true, {2, 3})} : Finset (Bool × Finset (Fin 4)))) =
        decide ((y.1, y.2.1) ∈ ({(false, {0, 1}), (false, {1, 3}), (false, {2, 3}), (true, {0, 3}),
          (true, {1, 2}), (true, {2, 3})} : Finset (Bool × Finset (Fin 4)))) := by
      unfold GluedTetrahedra.EdgeStep
      decide +kernel
    exact decide_eq_decide.1 (congrArg (Quot.lift _ hc) h)
  · intro h
    have hreach : ∀ x : Bool × TetEdge, ∃ k : Fin 5, figureEightWalk^[k] x =
        if (x.1, x.2.1) ∈ ({(false, {0, 1}), (false, {1, 3}), (false, {2, 3}), (true, {0, 3}),
          (true, {1, 2}), (true, {2, 3})} : Finset (Bool × Finset (Fin 4)))
        then (false, ⟨{0, 1}, rfl⟩) else (false, ⟨{0, 2}, rfl⟩) := by
      decide +kernel
    have hwalk : ∀ (k : ℕ) (x : Bool × TetEdge),
        figureEight.edge (figureEightWalk^[k] x).1 (figureEightWalk^[k] x).2 =
          figureEight.edge x.1 x.2 := by
      intro k
      induction k with
      | zero => exact fun x => rfl
      | succ k ih =>
        intro x
        rw [Function.iterate_succ_apply, ih, edge_figureEightWalk]
    obtain ⟨k, hk⟩ := hreach (t, s)
    obtain ⟨k', hk'⟩ := hreach (t', s')
    have e1 := hwalk k (t, s)
    have e2 := hwalk k' (t', s')
    rw [hk] at e1
    rw [hk'] at e2
    rw [← e1, ← e2]
    by_cases hm : (t, s.1) ∈ ({(false, {0, 1}), (false, {1, 3}), (false, {2, 3}), (true, {0, 3}),
          (true, {1, 2}), (true, {2, 3})} : Finset (Bool × Finset (Fin 4)))
    · rw [if_pos hm, if_pos (h.1 hm)]
    · rw [if_neg hm, if_neg (fun h' => hm (h.2 h'))]

/-- The figure-eight triangulation has two different edges. -/
theorem edge_figureEight_ne :
    figureEight.edge false ⟨{0, 1}, rfl⟩ ≠ figureEight.edge false ⟨{0, 2}, rfl⟩ := by
  rw [Ne, edge_figureEight_eq_iff]
  decide

/-- The figure-eight triangulation has exactly two edges. -/
theorem card_edge_figureEight : Nat.card figureEight.Edge = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨figureEight.edge false ⟨{0, 1}, rfl⟩, figureEight.edge false ⟨{0, 2}, rfl⟩,
    edge_figureEight_ne, Set.eq_univ_of_forall fun v => ?_⟩
  induction v using Quot.ind with
  | _ x =>
    have key := edge_figureEight_eq_iff x.1 false x.2
    by_cases hm : figureEight.edge x.1 x.2 = figureEight.edge false ⟨{0, 1}, rfl⟩
    · exact Or.inl hm
    · exact Or.inr ((key ⟨{0, 2}, rfl⟩).2
        ⟨fun hx => absurd ((key ⟨{0, 1}, rfl⟩).2 ⟨fun _ => by decide, fun _ => hx⟩) hm,
          fun h => absurd h (by decide)⟩)

/-- Each of the two edges of the figure-eight triangulation is carried by six edges of the
tetrahedra: six tetrahedra meet around it. -/
theorem card_edge_figureEight_fiber (s : TetEdge) :
    Nat.card {x : Bool × TetEdge // figureEight.edge x.1 x.2 = figureEight.edge false s} = 6 := by
  simp only [edge_figureEight_eq_iff]
  rw [Nat.card_eq_fintype_card]
  revert s
  decide +kernel

/-- The figure-eight triangulation, an ideal triangulation, has no vertices. -/
theorem isEmpty_vertex_figureEight : IsEmpty figureEight.Vertex :=
  isEmpty_vertex figureEight fun _ _ => trivial

/-- The figure-eight triangulation has the Euler characteristic of a compact 3-manifold whose
boundary is a torus: minus edges plus faces minus tetrahedra is `- 2 + 4 - 2 = 0`. -/
theorem euler_figureEight :
    (Fintype.card figureEight.Face : ℤ) - Nat.card figureEight.Edge -
      Fintype.card figureEight.Tet = 0 := by
  rw [card_edge_figureEight]
  rfl

/-! ### The boundary of the 4-simplex -/

/-- The place of the vertex `v` of the 4-simplex among the four vertices other than `t`, listed in
increasing order. -/
def simplexIndex (t v : Fin 5) : Fin 4 :=
  if h : v < t then ⟨v, lt_of_lt_of_le h (Nat.le_of_lt_succ t.isLt)⟩
  else ⟨v - 1, by have := v.isLt; omega⟩

/-- The sides of the faces of the boundary of the 4-simplex: the face `(i, j)` with `i < j` is the
triangle that contains neither of the vertices `i` and `j` of the simplex; its first side is the
side of the tetrahedron `i` opposite to `j`, its second side the side of the tetrahedron `j`
opposite to `i`. -/
def simplexBoundarySide : {p : Fin 5 × Fin 5 // p.1 < p.2} × Bool ≃ Fin 5 × Fin 4 where
  toFun p := if p.2 then (p.1.1.2, simplexIndex p.1.1.2 p.1.1.1)
    else (p.1.1.1, simplexIndex p.1.1.1 p.1.1.2)
  invFun q := if h : q.1 < q.1.succAbove q.2 then (⟨(q.1, q.1.succAbove q.2), h⟩, false)
    else (⟨(q.1.succAbove q.2, q.1), lt_of_le_of_ne (not_lt.1 h) (Fin.succAbove_ne _ _)⟩, true)
  left_inv := by decide
  right_inv := by decide

/-- The gluing map from the tetrahedron `i` to the tetrahedron `j` of the boundary of the
4-simplex: a vertex of the simplex other than `i` and `j` goes to itself, and `j` goes to `i`. -/
def simplexBoundaryPerm (i j : Fin 5) : Equiv.Perm (Fin 4) where
  toFun b := simplexIndex j (Equiv.swap i j (i.succAbove b))
  invFun b := simplexIndex i (Equiv.swap i j (j.succAbove b))
  left_inv := by revert i j; decide
  right_inv := by revert i j; decide

/-- The boundary of the 4-simplex with the vertices `0, …, 4`, a simplicial complex, as a
triangulation of the space that its tetrahedra glue: the tetrahedron `t` has the four vertices
other than `t`, its vertex `a` being the vertex `t.succAbove a` of the simplex, and two tetrahedra
are glued along the triangle that they share, by the identity of its vertices.  It has five
vertices, ten edges, ten faces and five tetrahedra. -/
abbrev simplexBoundaryB :
    GluedTetrahedra (GluedSpace simplexBoundarySide (fun f => simplexBoundaryPerm f.1.1 f.1.2)
      fun _ _ => False) where
  Tet := Fin 5
  Face := {p : Fin 5 × Fin 5 // p.1 < p.2}
  side := simplexBoundarySide
  perm f := simplexBoundaryPerm f.1.1 f.1.2
  perm_apex := by decide
  ideal _ _ := False
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- In the boundary of the 4-simplex, two vertices of tetrahedra that are the same vertex of the
simplex are equal or glued in one step. -/
theorem vertexStep_simplexBoundary : ∀ x y : Fin 5 × Fin 4,
    x.1.succAbove x.2 = y.1.succAbove y.2 →
      x = y ∨ simplexBoundaryB.VertexStep x y ∨ simplexBoundaryB.VertexStep y x := by
  unfold GluedTetrahedra.VertexStep
  decide +kernel

/-- In the boundary of the 4-simplex, two vertices of tetrahedra are the same vertex of the
triangulation exactly when they are the same vertex of the simplex. -/
theorem vertex_simplexBoundary_eq_iff (x y : Fin 5 × Fin 4) :
    (Quot.mk _ ⟨x, not_false⟩ : simplexBoundaryB.Vertex) = Quot.mk _ ⟨y, not_false⟩ ↔
      x.1.succAbove x.2 = y.1.succAbove y.2 := by
  have h1 : ∀ x y : Fin 5 × Fin 4, simplexBoundaryB.VertexStep x y →
      x.1.succAbove x.2 = y.1.succAbove y.2 := by
    unfold GluedTetrahedra.VertexStep
    decide +kernel
  constructor
  · intro h
    exact congrArg (Quot.lift (fun z : {x : Fin 5 × Fin 4 // ¬ False} => z.1.1.succAbove z.1.2)
      (fun a b hab => h1 a.1 b.1 hab)) h
  · intro h
    rcases vertexStep_simplexBoundary x y h with rfl | h | h
    · rfl
    · exact Quot.sound h
    · exact Eq.symm (Quot.sound h)

/-- The boundary of the 4-simplex has five vertices. -/
theorem card_vertex_simplexBoundary : Nat.card simplexBoundaryB.Vertex = 5 := by
  have h1 : ∀ x y : {x : Fin 5 × Fin 4 // ¬ False}, simplexBoundaryB.VertexStep x.1 y.1 →
      x.1.1.succAbove x.1.2 = y.1.1.succAbove y.1.2 := fun x y h =>
    (vertex_simplexBoundary_eq_iff x.1 y.1).1 (Quot.sound h)
  have hsurj : ∀ v : Fin 5, ∃ x : Fin 5 × Fin 4, x.1.succAbove x.2 = v := by decide
  have hbij : Function.Bijective (Quot.lift (fun z : {x : Fin 5 × Fin 4 // ¬ False} =>
      z.1.1.succAbove z.1.2) h1 : simplexBoundaryB.Vertex → Fin 5) := by
    constructor
    · intro a b
      induction a using Quot.ind with
      | _ x =>
        induction b using Quot.ind with
        | _ y => exact (vertex_simplexBoundary_eq_iff x.1 y.1).2
    · intro v
      obtain ⟨x, hx⟩ := hsurj v
      exact ⟨Quot.mk _ ⟨x, not_false⟩, hx⟩
  exact (Nat.card_congr (Equiv.ofBijective _ hbij)).trans
    (by rw [Nat.card_eq_fintype_card, Fintype.card_fin])

/-- In the boundary of the 4-simplex the two vertices opposite to a face, in the two tetrahedra on
its two sides, are different vertices of the triangulation: a gluing identifies the vertices of
the glued sides only. -/
theorem vertex_simplexBoundary_side_ne (f : simplexBoundaryB.Face) :
    (Quot.mk _ ⟨simplexBoundaryB.side (f, false), not_false⟩ : simplexBoundaryB.Vertex) ≠
      Quot.mk _ ⟨simplexBoundaryB.side (f, true), not_false⟩ := by
  rw [Ne, vertex_simplexBoundary_eq_iff]
  revert f
  decide

/-- The boundary of the 4-simplex with the vertex `0` of the simplex ideal is a partially ideal
triangulation with four vertices.  The vertices opposite to a face are not glued and need not be
ideal together: of those opposite to a face of the tetrahedron `0`, which has no ideal vertex, the
other one is ideal. -/
theorem exists_triangulation_simplexBoundary_ideal :
    ∃ T : GluedTetrahedra (GluedSpace simplexBoundarySide
        (fun f => simplexBoundaryPerm f.1.1 f.1.2) fun t a => t.succAbove a = 0),
      Nat.card T.Vertex = 4 ∧ ∃ f : T.Face, T.ideal (T.side (f, true)).1 (T.side (f, true)).2 ∧
        ¬ T.ideal (T.side (f, false)).1 (T.side (f, false)).2 := by
  let T : GluedTetrahedra (GluedSpace simplexBoundarySide
      (fun f => simplexBoundaryPerm f.1.1 f.1.2) fun t a => t.succAbove a = 0) :=
    { Tet := Fin 5
      Face := {p : Fin 5 × Fin 5 // p.1 < p.2}
      side := simplexBoundarySide
      perm f := simplexBoundaryPerm f.1.1 f.1.2
      perm_apex := by decide
      ideal t a := t.succAbove a = 0
      ideal_perm := by decide
      homeo := Homeomorph.refl _ }
  refine ⟨T, ?_, ⟨(0, 1), by decide⟩, by decide, by decide⟩
  let g : T.Vertex → {v : Fin 5 // v ≠ 0} := Quot.lift
    (fun x : {x : Fin 5 × Fin 4 // ¬ x.1.succAbove x.2 = 0} => ⟨x.1.1.succAbove x.1.2, x.2⟩)
    fun x y h => Subtype.ext ((vertex_simplexBoundary_eq_iff x.1 y.1).1 (Quot.sound h))
  have hg : Function.Bijective g := by
    refine ⟨?_, fun ⟨v, hv⟩ => ?_⟩
    · rintro ⟨x⟩ ⟨y⟩ h
      rcases vertexStep_simplexBoundary x.1 y.1 (congrArg Subtype.val h) with h | h | h
      · exact congrArg _ (Subtype.ext h)
      · exact Quot.sound h
      · exact Eq.symm (Quot.sound h)
    · obtain ⟨a, ha⟩ : ∃ a : Fin 5 × Fin 4, a.1.succAbove a.2 = v := by revert v; decide
      exact ⟨Quot.mk _ ⟨a, fun h => hv (ha.symm.trans h)⟩, Subtype.ext ha⟩
  rw [Nat.card_congr (Equiv.ofBijective g hg), Nat.card_eq_fintype_card]
  rfl

/-- In the boundary of the 4-simplex, two edges of tetrahedra carry the same edge of the
triangulation exactly when they join the same two vertices of the simplex. -/
theorem edge_simplexBoundary_eq_iff (t t' : Fin 5) (s s' : TetEdge) :
    simplexBoundaryB.edge t s = simplexBoundaryB.edge t' s' ↔
      s.1.image t.succAbove = s'.1.image t'.succAbove := by
  have h1 : ∀ x y : Fin 5 × TetEdge, simplexBoundaryB.EdgeStep x y →
      x.2.1.image x.1.succAbove = y.2.1.image y.1.succAbove := by
    unfold GluedTetrahedra.EdgeStep
    decide +kernel
  have h2 : ∀ x y : Fin 5 × TetEdge, x.2.1.image x.1.succAbove = y.2.1.image y.1.succAbove →
      x = y ∨ simplexBoundaryB.EdgeStep x y ∨ simplexBoundaryB.EdgeStep y x := by
    unfold GluedTetrahedra.EdgeStep
    set_option synthInstance.maxSize 1024 in
    decide +kernel
  constructor
  · intro h
    exact congrArg (Quot.lift (fun z : Fin 5 × TetEdge => z.2.1.image z.1.succAbove) h1) h
  · intro h
    rcases h2 (t, s) (t', s') h with h | h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl
    · exact Quot.sound h
    · exact Eq.symm (Quot.sound h)

/-- The boundary of the 4-simplex has ten edges. -/
theorem card_edge_simplexBoundary : Nat.card simplexBoundaryB.Edge = 10 := by
  have h1 : ∀ x y : Fin 5 × TetEdge, simplexBoundaryB.EdgeStep x y →
      (⟨x.2.1.image x.1.succAbove, (Finset.card_image_of_injective _
        (Fin.succAbove_right_injective)).trans x.2.2⟩ : {s : Finset (Fin 5) // s.card = 2}) =
      ⟨y.2.1.image y.1.succAbove, (Finset.card_image_of_injective _
        (Fin.succAbove_right_injective)).trans y.2.2⟩ := fun x y h =>
    Subtype.ext ((edge_simplexBoundary_eq_iff x.1 y.1 x.2 y.2).1 (Quot.sound h))
  have hsurj : ∀ s : {s : Finset (Fin 5) // s.card = 2}, ∃ x : Fin 5 × TetEdge,
      x.2.1.image x.1.succAbove = s.1 := by decide +kernel
  have hbij : Function.Bijective (Quot.lift (fun x : Fin 5 × TetEdge =>
      (⟨x.2.1.image x.1.succAbove, (Finset.card_image_of_injective _
        (Fin.succAbove_right_injective)).trans x.2.2⟩ : {s : Finset (Fin 5) // s.card = 2})) h1 :
      simplexBoundaryB.Edge → {s : Finset (Fin 5) // s.card = 2}) := by
    constructor
    · intro a b
      induction a using Quot.ind with
      | _ x =>
        induction b using Quot.ind with
        | _ y =>
          exact fun h => (edge_simplexBoundary_eq_iff x.1 y.1 x.2 y.2).2 (congrArg Subtype.val h)
    · intro s
      obtain ⟨x, hx⟩ := hsurj s
      exact ⟨Quot.mk _ x, Subtype.ext hx⟩
  refine (Nat.card_congr (Equiv.ofBijective _ hbij)).trans ?_
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- The boundary of the 4-simplex has the Euler characteristic of a closed 3-manifold: vertices
minus edges plus faces minus tetrahedra is `5 - 10 + 10 - 5 = 0`. -/
theorem euler_simplexBoundary :
    (Nat.card simplexBoundaryB.Vertex : ℤ) - Nat.card simplexBoundaryB.Edge +
      Fintype.card simplexBoundaryB.Face - Fintype.card simplexBoundaryB.Tet = 0 := by
  rw [card_vertex_simplexBoundary, card_edge_simplexBoundary]
  rfl

/-! ### The order of the two sides of a face -/

/-- The sides of the faces of a triangulation, the two sides of every face being listed in the
other order. -/
def reverseSide (T : GluedTetrahedra M) :
    T.Face × Bool ≃ T.Tet × Fin 4 :=
  (Equiv.prodCongr (Equiv.refl T.Face) Equiv.boolNot).trans T.side

/-- Listing the two sides of the faces in the other order, and replacing every gluing map by its
inverse, turns every gluing step on the points of the tetrahedra around. -/
theorem glueStep_reverse (T : GluedTetrahedra M) (p q : Σ t : T.Tet, T.cell t) :
    GlueStep (reverseSide T) (fun f => (T.perm f).symm) T.ideal p q ↔ T.GlueStep q p := by
  constructor
  · rintro ⟨f, h1, h2, h3, h4⟩
    refine ⟨f, h3, ?_, h1, ?_⟩
    · have h := congrFun h4 (T.side (f, false)).2
      rw [h]
      change (p.2 : Fin 4 → ℝ) (T.perm f (T.side (f, false)).2) = 0
      rw [T.perm_apex f]
      exact h2
    · funext b
      have h := congrFun h4 ((T.perm f).symm b)
      rw [Function.comp_apply, h]
      change _ = (p.2 : Fin 4 → ℝ) (T.perm f ((T.perm f).symm b))
      rw [Equiv.apply_symm_apply]
  · rintro ⟨f, h1, h2, h3, h4⟩
    refine ⟨f, h3, ?_, h1, ?_⟩
    · have h := congrFun h4 (T.side (f, true)).2
      change (p.2 : Fin 4 → ℝ) (T.side (f, true)).2 = 0
      rw [h, Function.comp_apply, ← T.perm_apex f, Equiv.symm_apply_apply]
      exact h2
    · funext b
      have h := congrFun h4 (T.perm f b)
      rw [Function.comp_apply, Equiv.symm_apply_apply] at h
      exact h.symm

/-- The space glued from the tetrahedra does not depend on the order in which the two sides of
the faces are listed: the gluing with the sides in the other order gives the same space. -/
def gluedSpaceReverse (T : GluedTetrahedra M) :
    GluedSpace (reverseSide T) (fun f => (T.perm f).symm) T.ideal ≃ₜ T.realization where
  toFun := Quot.lift (fun p => Quot.mk _ p) fun p q h =>
    (Quot.sound ((glueStep_reverse T p q).1 h)).symm
  invFun := Quot.lift (fun p => Quot.mk _ p) fun p q h =>
    (Quot.sound ((glueStep_reverse T q p).2 h)).symm
  left_inv v := by
    induction v using Quot.ind with
    | _ x => rfl
  right_inv v := by
    induction v using Quot.ind with
    | _ x => rfl
  continuous_toFun := continuous_quot_lift _ continuous_quot_mk
  continuous_invFun := continuous_quot_lift _ continuous_quot_mk

/-- The same triangulation of the same space with the two sides of every face listed in the other
order, every gluing map being replaced by its inverse. -/
def reverse (T : GluedTetrahedra M) : GluedTetrahedra M where
  Tet := T.Tet
  Face := T.Face
  side := reverseSide T
  perm f := (T.perm f).symm
  perm_apex f := (Equiv.symm_apply_eq _).2 (T.perm_apex f).symm
  ideal := T.ideal
  ideal_perm f b hb := by
    have hb' : (T.perm f).symm b ≠ (T.side (f, false)).2 := fun h =>
      hb ((Equiv.symm_apply_eq _).1 h ▸ T.perm_apex f)
    have h := T.ideal_perm f ((T.perm f).symm b) hb'
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  homeo := (gluedSpaceReverse T).trans T.homeo

/-- Listing the two sides of the faces in the other order turns every gluing step on the edges of
the tetrahedra around. -/
theorem edgeStep_reverse (T : GluedTetrahedra M) (x y : T.Tet × TetEdge) :
    (reverse T).EdgeStep x y ↔ T.EdgeStep y x := by
  have key : ∀ (σ : Equiv.Perm (Fin 4)) (a : Fin 4) (u v : Finset (Fin 4)),
      σ a ∉ u → v = u.image σ.symm → a ∉ v ∧ u = v.image σ := by
    rintro σ a u v ha rfl
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨c, hc, hc'⟩ := Finset.mem_image.1 h
      exact ha ((Equiv.symm_apply_eq _).1 hc' ▸ hc)
    · rw [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]
  constructor
  · rintro ⟨f, h1, h2, h3, h4⟩
    have h2' : T.perm f (T.side (f, false)).2 ∉ x.2.1 := by
      rw [T.perm_apex f]
      exact h2
    obtain ⟨k1, k2⟩ := key (T.perm f) _ _ _ h2' h4
    exact ⟨f, h3, k1, h1, k2⟩
  · rintro ⟨f, h1, h2, h3, h4⟩
    have h2' : (T.perm f).symm (T.side (f, true)).2 ∉ y.2.1 := by
      rw [← T.perm_apex f, Equiv.symm_apply_apply]
      exact h2
    obtain ⟨k1, k2⟩ := key (T.perm f).symm _ _ _ h2' h4
    exact ⟨f, h3, k1, h1, k2⟩

/-- Listing the two sides of the faces in the other order turns every gluing step on the vertices
of the tetrahedra around. -/
theorem vertexStep_reverse (T : GluedTetrahedra M) (x y : T.Tet × Fin 4) :
    (reverse T).VertexStep x y ↔ T.VertexStep y x := by
  constructor
  · rintro ⟨f, h1, h2, rfl⟩
    refine ⟨f, rfl, fun h => h2 ?_, Prod.ext h1 (Equiv.apply_symm_apply _ _).symm⟩
    exact ((Equiv.symm_apply_eq _).1 h).trans (T.perm_apex f)
  · rintro ⟨f, h1, h2, rfl⟩
    refine ⟨f, rfl, fun h => h2 ?_, Prod.ext h1 (Equiv.symm_apply_apply _ _).symm⟩
    exact (T.perm f).injective (h.trans (T.perm_apex f).symm)

/-- The edges of a triangulation do not depend on the order in which the two sides of its faces
are listed: the gluing with the sides in the other order has the same edges. -/
theorem exists_equiv_edge_reverse (T : GluedTetrahedra M) :
    ∃ e : (reverse T).Edge ≃ T.Edge, ∀ t s, e ((reverse T).edge t s) = T.edge t s := by
  refine ⟨{ toFun := Quot.lift (fun x => T.edge x.1 x.2) ?_
            invFun := Quot.lift (fun x => (reverse T).edge x.1 x.2) ?_
            left_inv := ?_
            right_inv := ?_ }, fun _ _ => rfl⟩
  · intro x y h
    exact Eq.symm (Quot.sound ((edgeStep_reverse T x y).1 h))
  · intro x y h
    exact Eq.symm (Quot.sound ((edgeStep_reverse T y x).2 h))
  · intro v
    induction v using Quot.ind with
    | _ x => rfl
  · intro v
    induction v using Quot.ind with
    | _ x => rfl

/-- The vertices of a triangulation do not depend on the order in which the two sides of its
faces are listed: the gluing with the sides in the other order has the same vertices. -/
theorem exists_equiv_vertex_reverse (T : GluedTetrahedra M) :
    ∃ e : (reverse T).Vertex ≃ T.Vertex, ∀ (x : T.Tet × Fin 4) (h : ¬ T.ideal x.1 x.2),
      e (Quot.mk _ ⟨x, h⟩) = Quot.mk _ ⟨x, h⟩ := by
  refine ⟨{ toFun := Quot.lift (fun x => (Quot.mk _ x : T.Vertex)) ?_
            invFun := Quot.lift (fun x => (Quot.mk _ x : (reverse T).Vertex)) ?_
            left_inv := ?_
            right_inv := ?_ }, fun _ _ => rfl⟩
  · intro x y h
    exact Eq.symm (Quot.sound ((vertexStep_reverse T x.1 y.1).1 h))
  · intro x y h
    exact Eq.symm (Quot.sound ((vertexStep_reverse T y.1 x.1).2 h))
  · intro v
    induction v using Quot.ind with
    | _ x => rfl
  · intro v
    induction v using Quot.ind with
    | _ x => rfl

/-! ### The space of a gluing -/

section Space

variable (T : GluedTetrahedra M)

/-- The triangulation `T'`, of a possibly different space, has the same tetrahedra, faces, sides,
gluing maps and ideal vertices as the triangulation `T`. -/
def SameGluing {M' : Type*} [TopologicalSpace M'] (T' : GluedTetrahedra M') : Prop :=
  T.Tet = T'.Tet ∧ T.Face = T'.Face ∧ HEq T.side T'.side ∧ HEq T.perm T'.perm ∧
    HEq T.ideal T'.ideal

/-- The truncated tetrahedra are closed subsets of the standard tetrahedron. -/
theorem isClosed_cell (t : T.Tet) : IsClosed (T.cell t) := by
  have : T.cell t = stdSimplex ℝ (Fin 4) ∩ ⋂ a, ⋂ (_ : T.ideal t a), {x | x a ≤ 2 / 3} := by
    ext x
    simp [truncatedTetrahedron]
  rw [this]
  exact (isClosed_stdSimplex ℝ (Fin 4)).inter
    (isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_le (continuous_apply a)
      continuous_const)

/-- The space of a triangulation is compact. -/
theorem compactSpace_realization : CompactSpace T.realization := by
  have : ∀ t, CompactSpace (T.cell t) := fun t =>
    isCompact_iff_compactSpace.1
      ((isCompact_stdSimplex ℝ (Fin 4)).of_isClosed_subset (isClosed_cell T t) fun _ hx => hx.1)
  exact inferInstanceAs (CompactSpace (Quot T.GlueStep))

/-- The barycentre of every tetrahedron survives the truncation. -/
theorem barycentre_mem_cell (t : T.Tet) : (fun _ => 1 / 4 : Fin 4 → ℝ) ∈ T.cell t := by
  refine ⟨⟨fun _ => by norm_num, by simp⟩, fun a _ => by norm_num⟩

/-- The corner at an ideal vertex is cut off: the vertex itself is not a point of the truncated
tetrahedron. -/
theorem single_not_mem_cell_of_ideal {t : T.Tet} {a : Fin 4} (h : T.ideal t a) :
    (Pi.single a 1 : Fin 4 → ℝ) ∉ T.cell t := by
  intro hx
  have := hx.2 a h
  rw [Pi.single_eq_same] at this
  norm_num at this

/-- A vertex that is not ideal is a point of its tetrahedron. -/
theorem single_mem_cell_of_not_ideal {t : T.Tet} {a : Fin 4} (h : ¬ T.ideal t a) :
    (Pi.single a 1 : Fin 4 → ℝ) ∈ T.cell t := by
  refine ⟨single_mem_stdSimplex ℝ a, fun b hb => ?_⟩
  have hba : b ≠ a := fun hba => h (hba ▸ hb)
  rw [Pi.single_eq_of_ne hba]
  norm_num

/-- Without ideal vertices nothing is cut off: the tetrahedron is the whole standard
tetrahedron. -/
theorem cell_eq_stdSimplex {t : T.Tet} (h : ∀ a, ¬ T.ideal t a) :
    T.cell t = stdSimplex ℝ (Fin 4) := by
  ext x
  exact ⟨fun hx => hx.1, fun hx => ⟨hx, fun a ha => absurd ha (h a)⟩⟩

/-- A point of the standard tetrahedron is cut off from the tetrahedron `t` exactly when its
coordinate at some ideal vertex exceeds `2 / 3`, and that vertex is then unique: the corners cut
off at different ideal vertices do not meet. -/
theorem existsUnique_corner_of_notMem_cell {t : T.Tet} {x : Fin 4 → ℝ}
    (hx : x ∈ stdSimplex ℝ (Fin 4)) (h : x ∉ T.cell t) : ∃! a, T.ideal t a ∧ 2 / 3 < x a := by
  have h' : ∃ a, T.ideal t a ∧ 2 / 3 < x a := by
    by_contra hne
    exact h ⟨hx, fun a ha => not_lt.1 fun hlt => hne ⟨a, ha, hlt⟩⟩
  obtain ⟨a, ha, hxa⟩ := h'
  refine ⟨a, ⟨ha, hxa⟩, fun b hb => ?_⟩
  by_contra hba
  have hsum : x a + x b ≤ ∑ i, x i := by
    rw [← Finset.sum_pair (f := x) (Ne.symm hba)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hx.1 i
  rw [hx.2] at hsum
  linarith [hb.2]

/-- A point none of whose barycentric coordinates vanishes (a point in the interior of a
tetrahedron or of a truncation triangle) is glued to no other point. -/
theorem mk_eq_mk_iff_of_pos (p q : Σ t : T.Tet, T.cell t)
    (hp : ∀ a, 0 < (p.2 : Fin 4 → ℝ) a) :
    (Quot.mk T.GlueStep p : T.realization) = Quot.mk T.GlueStep q ↔ p = q := by
  refine QuotInvariant.mk_eq_mk_iff_of_isolated (fun b hb => ?_) (fun b hb => ?_)
  · obtain ⟨f, -, h0, -, -⟩ := hb
    exact (hp _).ne' h0
  · obtain ⟨f, -, h0, -, h⟩ := hb
    have := congrFun h (T.perm f (T.side (f, false)).2)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
    exact (hp _).ne' (this.trans h0)

/-- Gluing along a face: a point `x` of the first side of a face `f` is identified with the
point of the second side whose coordinate at the vertex `perm f b` is `x b`. -/
theorem mk_eq_mk_of_side (f : T.Face) (x : Fin 4 → ℝ) (hx : x ∈ T.cell (T.side (f, false)).1)
    (h0 : x (T.side (f, false)).2 = 0) :
    ∃ hy : x ∘ (T.perm f).symm ∈ T.cell (T.side (f, true)).1,
      (Quot.mk T.GlueStep ⟨(T.side (f, false)).1, ⟨x, hx⟩⟩ : T.realization) =
        Quot.mk T.GlueStep ⟨(T.side (f, true)).1, ⟨x ∘ (T.perm f).symm, hy⟩⟩ := by
  have hy : x ∘ (T.perm f).symm ∈ T.cell (T.side (f, true)).1 := by
    refine ⟨⟨fun b => hx.1.1 _, ?_⟩, fun b hb => ?_⟩
    · rw [← hx.1.2]
      exact Equiv.sum_comp (T.perm f).symm x
    · by_cases hc : (T.perm f).symm b = (T.side (f, false)).2
      · simp only [Function.comp_apply, hc, h0]
        norm_num
      · have := (T.ideal_perm f _ hc).1 (by simpa using hb)
        exact hx.2 _ this
  exact ⟨hy, Quot.sound ⟨f, rfl, h0, rfl, rfl⟩⟩

/-- Composing the vertex `b` with the inverse of a permutation of the vertices gives the image
vertex. -/
theorem single_comp_symm (σ : Equiv.Perm (Fin 4)) (b : Fin 4) :
    (Pi.single b 1 : Fin 4 → ℝ) ∘ σ.symm = Pi.single (σ b) 1 := by
  funext c
  by_cases hc : c = σ b
  · subst hc
    simp
  · have hc' : σ.symm c ≠ b := fun h => hc (by rw [← h]; simp)
    simp [Pi.single_eq_of_ne hc, Pi.single_eq_of_ne hc']

/-- The corner points of the space of a triangulation, the images of the vertices of the
tetrahedra that survive the truncation, are as many as the vertices of the triangulation that
are not ideal: the number `|V|` of the state sum counts points of the space. -/
theorem card_vertex_points :
    Nat.card {z : T.realization | ∃ (t : T.Tet) (a : Fin 4)
      (h : (Pi.single a 1 : Fin 4 → ℝ) ∈ T.cell t),
        z = Quot.mk T.GlueStep ⟨t, ⟨Pi.single a 1, h⟩⟩} = Nat.card T.Vertex := by
  let φ : {x : T.Tet × Fin 4 // ¬ T.ideal x.1 x.2} → T.realization := fun x =>
    Quot.mk T.GlueStep ⟨x.1.1, ⟨Pi.single x.1.2 1, single_mem_cell_of_not_ideal T x.2⟩⟩
  have hφ : ∀ x y : {x : T.Tet × Fin 4 // ¬ T.ideal x.1 x.2},
      T.VertexStep x.1 y.1 → φ x = φ y := by
    rintro ⟨⟨t, b⟩, hb⟩ ⟨⟨t', b'⟩, hb'⟩ ⟨f, ht, hne, hy⟩
    simp only at ht hne hy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
    subst ht
    exact Quot.sound ⟨f, rfl, Pi.single_eq_of_ne hne.symm _, rfl, (single_comp_symm _ _).symm⟩
  let g : (Σ t : T.Tet, T.cell t) → Set T.Vertex := fun p =>
    {v | ∃ (b : Fin 4) (hb : ¬ T.ideal p.1 b), (p.2 : Fin 4 → ℝ) b = 1 ∧
      v = Quot.mk _ ⟨(p.1, b), hb⟩}
  have hg : ∀ p q, T.GlueStep p q → g p = g q := by
    rintro ⟨t, x, hx⟩ ⟨t', y, hy⟩ ⟨f, ht, h0, ht', hxy⟩
    simp only at ht h0 ht' hxy
    subst ht ht' hxy
    ext v
    constructor
    · rintro ⟨b, hb, hb1, rfl⟩
      change x b = 1 at hb1
      have hne : b ≠ (T.side (f, false)).2 := by
        rintro rfl
        rw [h0] at hb1
        norm_num at hb1
      exact ⟨T.perm f b, (T.ideal_perm f b hne).not.2 hb, by simpa using hb1,
        Quot.sound ⟨f, rfl, hne, rfl⟩⟩
    · rintro ⟨b', hb', hb1, rfl⟩
      change x ((T.perm f).symm b') = 1 at hb1
      have hbb : T.perm f ((T.perm f).symm b') = b' := Equiv.apply_symm_apply _ _
      have hne : (T.perm f).symm b' ≠ (T.side (f, false)).2 := by
        intro h
        rw [h, h0] at hb1
        norm_num at hb1
      have hb : ¬ T.ideal (T.side (f, false)).1 ((T.perm f).symm b') := by
        rw [← hbb] at hb'
        exact (T.ideal_perm f _ hne).not.1 hb'
      refine ⟨(T.perm f).symm b', hb, hb1, Eq.symm (Quot.sound ⟨f, rfl, hne, ?_⟩)⟩
      simp only [hbb]
  have hinj : Function.Injective (Quot.lift φ hφ) := by
    rintro ⟨⟨t, b⟩, hb⟩ ⟨⟨t', b'⟩, hb'⟩ h
    have h1 : g ⟨t, ⟨Pi.single b 1, single_mem_cell_of_not_ideal T hb⟩⟩ =
        g ⟨t', ⟨Pi.single b' 1, single_mem_cell_of_not_ideal T hb'⟩⟩ :=
      QuotInvariant.apply_eq_of_mk_eq hg h
    have h2 : (Quot.mk _ ⟨(t, b), hb⟩ : T.Vertex) ∈
        g ⟨t, ⟨Pi.single b 1, single_mem_cell_of_not_ideal T hb⟩⟩ :=
      ⟨b, hb, Pi.single_eq_same b 1, rfl⟩
    rw [h1] at h2
    obtain ⟨c, hc, hc1, hv⟩ := h2
    have hcb : c = b' := by
      by_contra hne
      simp only at hc1
      rw [Pi.single_eq_of_ne hne] at hc1
      norm_num at hc1
    subst hcb
    exact hv
  refine (Nat.card_congr (Equiv.ofBijective (fun v : T.Vertex => (⟨Quot.lift φ hφ v, ?_⟩ :
    {z : T.realization | ∃ (t : T.Tet) (a : Fin 4) (h : (Pi.single a 1 : Fin 4 → ℝ) ∈ T.cell t),
        z = Quot.mk T.GlueStep ⟨t, ⟨Pi.single a 1, h⟩⟩})) ⟨?_, ?_⟩)).symm
  · obtain ⟨⟨t, b⟩, hb⟩ := v
    exact ⟨t, b, single_mem_cell_of_not_ideal T hb, rfl⟩
  · intro v w h
    exact hinj (congrArg Subtype.val h)
  · rintro ⟨z, t, a, h, rfl⟩
    have ha : ¬ T.ideal t a := fun ha => single_not_mem_cell_of_ideal T ha h
    exact ⟨Quot.mk _ ⟨(t, a), ha⟩, rfl⟩

/-- A triangulation of a space is a triangulation of every homeomorphic space, by the same
gluing. -/
theorem exists_sameGluing_of_homeomorph {M' : Type*} [TopologicalSpace M'] (e : M ≃ₜ M') :
    ∃ T' : GluedTetrahedra M', SameGluing T T' :=
  ⟨{ T with homeo := T.homeo.trans e }, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- The space triangulated by a gluing is determined up to homeomorphism. -/
theorem nonempty_homeomorph_of_sameGluing {M' : Type*} [TopologicalSpace M']
    (T' : GluedTetrahedra M') (h : SameGluing T T') : Nonempty (M ≃ₜ M') := by
  revert h
  obtain ⟨Tet, Face, side, perm, -, ideal, -, homeo⟩ := T
  obtain ⟨Tet', Face', side', perm', -, ideal', -, homeo'⟩ := T'
  rintro ⟨hT, hF, h1, h2, h3⟩
  dsimp only at hT hF h1 h2 h3
  subst hT hF
  obtain rfl := eq_of_heq h1
  obtain rfl := eq_of_heq h2
  obtain rfl := eq_of_heq h3
  exact ⟨homeo.symm.trans homeo'⟩

/-- A triangulated space is compact. -/
theorem compactSpace_of_triangulation (T : GluedTetrahedra M) : CompactSpace M :=
  haveI := compactSpace_realization T
  T.homeo.compactSpace

/-- Euclidean space is not compact: it has no triangulation by finitely many glued tetrahedra. -/
theorem isEmpty_euclideanSpace : IsEmpty (GluedTetrahedra (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨fun T => ?_⟩
  have := compactSpace_of_triangulation T
  exact noncompact_univ (EuclideanSpace ℝ (Fin 3)) isCompact_univ

/-- A space triangulated without tetrahedra is empty. -/
theorem isEmpty_of_isEmpty_tet [IsEmpty T.Tet] : IsEmpty M := by
  have : IsEmpty T.realization :=
    ⟨fun z => Quot.ind (β := fun _ => False) (fun p => isEmptyElim p.1) z⟩
  exact T.homeo.symm.isEmpty

/-- A space triangulated with at least one tetrahedron is not empty. -/
theorem nonempty_of_nonempty_tet [Nonempty T.Tet] : Nonempty M := by
  obtain ⟨t⟩ := ‹Nonempty T.Tet›
  exact ⟨T.homeo (Quot.mk _ ⟨t, ⟨_, barycentre_mem_cell T t⟩⟩)⟩

end Space

/-- In a doubled tetrahedron, whatever its ideal vertices, the two truncated tetrahedra are glued
exactly along the sides of the tetrahedron: two points are identified when they have the same
barycentric coordinates and either lie in the same tetrahedron or have a vanishing coordinate.
The triangles left by the cuts are glued to nothing. -/
theorem doubledTetrahedron_mk_eq_mk_iff (I : Fin 4 → Prop) (b b' : Bool) (x y : Fin 4 → ℝ)
    (hx : x ∈ (doubled I).cell b) (hy : y ∈ (doubled I).cell b') :
    (Quot.mk (doubled I).GlueStep ⟨b, ⟨x, hx⟩⟩ : (doubled I).realization) =
      Quot.mk _ ⟨b', ⟨y, hy⟩⟩ ↔ x = y ∧ (b = b' ∨ ∃ a, x a = 0) := by
  constructor
  · intro h
    have hxy : x = y := QuotInvariant.apply_eq_of_mk_eq
      (f := fun p : Σ t : (doubled I).Tet, (doubled I).cell t =>
        (p.2 : Fin 4 → ℝ))
      (by
        rintro ⟨t, u, hu⟩ ⟨t', v, hv⟩ ⟨f, -, -, -, huv⟩
        exact huv.symm) h
    refine ⟨hxy, ?_⟩
    by_contra hne
    push Not at hne
    have hpos : ∀ a, 0 < x a := fun a => lt_of_le_of_ne (hx.1.1 a) (hne.2 a).symm
    have := (mk_eq_mk_iff_of_pos (doubled I) ⟨b, ⟨x, hx⟩⟩ ⟨b', ⟨y, hy⟩⟩ hpos).1 h
    exact hne.1 (congrArg Sigma.fst this)
  · rintro ⟨rfl, rfl | ⟨a, ha⟩⟩
    · rfl
    · cases b <;> cases b'
      · rfl
      · exact Quot.sound ⟨a, rfl, ha, rfl, rfl⟩
      · exact (Quot.sound ⟨a, rfl, ha, rfl, rfl⟩).symm
      · rfl

/-- The doubled tetrahedron without ideal vertices is a triangulation of the 3-sphere: each
tetrahedron is a closed 3-ball and fills one closed hemisphere. -/
theorem nonempty_realization_doubledTetrahedron_homeomorph_sphere :
    Nonempty ((doubled fun _ => False).realization ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨φ, hφc, hφi, hφr, hφn⟩ := SimplexBall.exists_map_closedBall 3
  have hmem : ∀ x : stdSimplex ℝ (Fin 4), φ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3))
      1 :=
    fun x => hφr ▸ mem_range_self x
  let φ' : stdSimplex ℝ (Fin 4) → Manifold.ClosedBall 3 := fun x => ⟨φ x, hmem x⟩
  have hφ'c : Continuous φ' := hφc.subtype_mk _
  let ε : Bool → ℤˣ := fun b => if b then -1 else 1
  let F : (Σ t : (doubled fun _ => False).Tet,
      (doubled fun _ => False).cell t) →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun p => Manifold.ClosedBall.hemisphere (ε p.1) (φ' ⟨p.2.1, p.2.2.1⟩)
  have hFiff : ∀ (b b' : Bool) (x y : Fin 4 → ℝ)
      (hx : x ∈ (doubled fun _ => False).cell b)
      (hy : y ∈ (doubled fun _ => False).cell b'),
      F ⟨b, ⟨x, hx⟩⟩ = F ⟨b', ⟨y, hy⟩⟩ ↔ x = y ∧ (b = b' ∨ ∃ a, x a = 0) := by
    intro b b' x y hx hy
    rw [Manifold.ClosedBall.hemisphere_eq_iff]
    have h1 : φ' ⟨x, hx.1⟩ = φ' ⟨y, hy.1⟩ ↔ x = y :=
      ⟨fun h => congrArg Subtype.val (hφi (congrArg Subtype.val h)), fun h => by subst h; rfl⟩
    have h2 : ε b = ε b' ↔ b = b' := by
      cases b <;> cases b' <;> simp [ε]
    rw [h1, h2]
    exact and_congr_right fun _ => or_congr_right (hφn ⟨x, hx.1⟩)
  have hF : ∀ p q, (doubled fun _ => False).GlueStep p q → F p = F q := by
    rintro ⟨b, x, hx⟩ ⟨b', y, hy⟩ h
    exact (hFiff b b' x y hx hy).2
      ((doubledTetrahedron_mk_eq_mk_iff _ b b' x y hx hy).1 (Quot.sound h))
  have hFc : Continuous F := by
    refine continuous_sigma fun b => ?_
    exact (Manifold.ClosedBall.continuous_hemisphere (ε b)).comp
      (hφ'c.comp ((continuous_subtype_val).subtype_mk _))
  have hinj : Function.Injective (Quot.lift F hF) := by
    rintro ⟨b, x, hx⟩ ⟨b', y, hy⟩ h
    exact (doubledTetrahedron_mk_eq_mk_iff _ b b' x y hx hy).2 ((hFiff b b' x y hx hy).1 h)
  have hsurj : Function.Surjective (Quot.lift F hF) := by
    intro z
    have hz : z ∈ range (Manifold.ClosedBall.hemisphere (n := 3) 1) ∪
        range (Manifold.ClosedBall.hemisphere (n := 3) (-1)) :=
      Manifold.ClosedBall.range_hemisphere_union ▸ mem_univ z
    have hφs : ∀ w : Manifold.ClosedBall 3, ∃ x : stdSimplex ℝ (Fin 4), φ' x = w := by
      intro w
      obtain ⟨x, hx⟩ : w.val ∈ range φ := hφr ▸ w.2
      exact ⟨x, Subtype.ext hx⟩
    rcases hz with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · obtain ⟨x, rfl⟩ := hφs w
      exact ⟨Quot.mk _ ⟨false, ⟨x.1, ⟨x.2, fun a ha => ha.elim⟩⟩⟩, rfl⟩
    · obtain ⟨x, rfl⟩ := hφs w
      exact ⟨Quot.mk _ ⟨true, ⟨x.1, ⟨x.2, fun a ha => ha.elim⟩⟩⟩, rfl⟩
  have := compactSpace_realization (doubled fun _ => False)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩)
    (continuous_quot_lift hF hFc)⟩

/-- The 3-sphere has a triangulation by two tetrahedra, glued along their whole boundaries: it has
four faces, six edges and four vertices. -/
theorem exists_triangulation_sphere :
    ∃ T : GluedTetrahedra (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      SameGluing (doubled fun _ => False) T ∧ Fintype.card T.Tet = 2 ∧
        Fintype.card T.Face = 4 ∧ Nat.card T.Edge = 6 ∧ Nat.card T.Vertex = 4 := by
  obtain ⟨e⟩ := nonempty_realization_doubledTetrahedron_homeomorph_sphere
  exact ⟨{ doubled fun _ => False with homeo := e },
    ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩, rfl, rfl, card_edge_doubled fun _ => False,
    card_vertex_doubled_of_forall_not⟩

/-- The doubled tetrahedron triangulates the 3-sphere and no other space: for instance not two
disjoint 3-spheres. -/
theorem not_exists_triangulation_two_spheres :
    ¬ ∃ T : GluedTetrahedra (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      SameGluing (doubled fun _ => False) T := by
  rintro ⟨T, hT⟩
  obtain ⟨e₀⟩ := nonempty_realization_doubledTetrahedron_homeomorph_sphere
  obtain ⟨e₁⟩ := nonempty_homeomorph_of_sameGluing _ T hT
  have e := e₀.symm.trans e₁
  have hconn : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1
      (isConnected_sphere (by
        simpa using Module.lt_rank_of_lt_finrank (R := ℝ) (M := EuclideanSpace ℝ (Fin 4))
          (n := 1) (by simp)) (0 : EuclideanSpace ℝ (Fin 4)) zero_le_one)
  have hconn' : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := e.surjective.connectedSpace e.continuous
  obtain ⟨x⟩ := hconn.toNonempty
  have hpre := hconn'.toPreconnectedSpace.isPreconnected_univ
  obtain ⟨p, -, ⟨a, rfl⟩, b, hb⟩ := hpre (range Sum.inl) (range Sum.inr) isOpen_range_inl
    isOpen_range_inr (by intro p _; cases p <;> simp) ⟨Sum.inl x, by simp⟩ ⟨Sum.inr x, by simp⟩
  exact Sum.inr_ne_inl hb

/-! ### A ball with an ideal vertex -/

/-- The midpoint of every edge of a tetrahedron survives the truncation, even when both ends of
the edge are ideal: the corners cut off at two vertices do not meet. -/
theorem midpoint_mem_cell (T : GluedTetrahedra M) (t : T.Tet) {a b : Fin 4} (hab : a ≠ b) :
    (Pi.single a (1 / 2) + Pi.single b (1 / 2) : Fin 4 → ℝ) ∈ T.cell t := by
  refine ⟨⟨fun c => ?_, ?_⟩, fun c _ => ?_⟩
  · simp only [Pi.add_apply]
    exact add_nonneg (by by_cases h : c = a <;> simp [h]) (by by_cases h : c = b <;> simp [h])
  · simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      if_true]
    norm_num
  · simp only [Pi.add_apply, Pi.single_apply]
    by_cases h1 : c = a
    · rw [if_pos h1, if_neg fun h2 => hab (h1.symm.trans h2)]
      norm_num
    · by_cases h2 : c = b
      · rw [if_neg h1, if_pos h2]
        norm_num
      · rw [if_neg h1, if_neg h2]
        norm_num

/-- No point of a truncated tetrahedron lies on the triangles cut at two different vertices:
the truncation triangles `x a = 2 / 3` of a tetrahedron are disjoint. -/
theorem not_truncation_and_truncation (T : GluedTetrahedra M) (t : T.Tet) (x : T.cell t)
    {a b : Fin 4} (hab : a ≠ b) : ¬ ((x : Fin 4 → ℝ) a = 2 / 3 ∧ (x : Fin 4 → ℝ) b = 2 / 3) := by
  rintro ⟨ha, hb⟩
  have hsum := x.2.1.2
  have hle : (x : Fin 4 → ℝ) a + (x : Fin 4 → ℝ) b ≤ ∑ c, (x : Fin 4 → ℝ) c := by
    rw [← Finset.sum_pair hab]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ => x.2.1.1 c
  rw [hsum, ha, hb] at hle
  norm_num at hle

/-- The doubled tetrahedron with the vertex `0` ideal is a triangulation of the closed 3-ball, the
3-sphere minus an open ball around the ideal vertex, and the two triangles left by the cuts make up
the boundary sphere: some homeomorphism from the glued space onto the closed unit ball of `ℝ³`
sends exactly the points of the cuts `x 0 = 2 / 3` to the unit sphere. -/
theorem exists_realization_doubled_homeomorph_closedBall :
    ∃ e : (doubled fun a => a = 0).realization ≃ₜ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ (b : Bool) (x : (doubled fun a => a = 0).cell b),
        ‖(e (Quot.mk _ ⟨b, x⟩) : EuclideanSpace ℝ (Fin 3))‖ = 1 ↔ (x : Fin 4 → ℝ) 0 = 2 / 3 := by
  obtain ⟨Φ, hΦc, hΦr, hΦi, hΦs⟩ := SimplexBall.exists_map_truncated_double
  let c : ∀ b : Bool, (doubled fun a => a = 0).cell b →
      SimplexBall.truncatedSimplex := fun b x => ⟨x.1, x.2.1, x.2.2 0 rfl⟩
  let F : (Σ t : (doubled fun a => a = 0).Tet,
      (doubled fun a => a = 0).cell t) →
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun p => ⟨Φ (c p.1 p.2) p.1, (hΦr _).2 ⟨_, _, rfl⟩⟩
  have hFiff : ∀ (b b' : Bool) (x y : Fin 4 → ℝ)
      (hx : x ∈ (doubled fun a => a = 0).cell b)
      (hy : y ∈ (doubled fun a => a = 0).cell b'),
      F ⟨b, ⟨x, hx⟩⟩ = F ⟨b', ⟨y, hy⟩⟩ ↔ x = y ∧ (b = b' ∨ ∃ a, x a = 0) := by
    intro b b' x y hx hy
    rw [Subtype.ext_iff]
    exact (hΦi _ _ _ _).trans (and_congr_left fun _ => Subtype.ext_iff)
  have hF : ∀ p q, (doubled fun a => a = 0).GlueStep p q → F p = F q := by
    rintro ⟨b, x, hx⟩ ⟨b', y, hy⟩ h
    exact (hFiff b b' x y hx hy).2
      ((doubledTetrahedron_mk_eq_mk_iff _ b b' x y hx hy).1 (Quot.sound h))
  have hFc : Continuous F := by
    refine continuous_sigma fun b => ?_
    exact ((hΦc b).comp ((continuous_subtype_val).subtype_mk _)).subtype_mk _
  have hinj : Function.Injective (Quot.lift F hF) := by
    rintro ⟨b, x, hx⟩ ⟨b', y, hy⟩ h
    exact (doubledTetrahedron_mk_eq_mk_iff _ b b' x y hx hy).2 ((hFiff b b' x y hx hy).1 h)
  have hsurj : Function.Surjective (Quot.lift F hF) := by
    rintro ⟨v, hv⟩
    obtain ⟨x, b, rfl⟩ := (hΦr v).1 hv
    exact ⟨Quot.mk _ ⟨b, ⟨x.1, x.2.1, fun a ha => ha ▸ x.2.2⟩⟩, rfl⟩
  have := compactSpace_realization (doubled fun a => a = 0)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩)
    (continuous_quot_lift hF hFc), fun b x => hΦs (c b x) b⟩

/-- The closed 3-ball has a partially ideal triangulation by two tetrahedra, glued along their
whole boundaries, with one vertex of each tetrahedron ideal: it has six edges and three vertices,
the ideal vertex not being counted, and the triangles left by the cuts at the ideal vertex
triangulate the boundary sphere, as its homeomorphism sends exactly their points to the sphere. -/
theorem exists_triangulation_closedBall :
    ∃ T : GluedTetrahedra (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1),
      SameGluing (doubled fun a => a = 0) T ∧ Nat.card T.Edge = 6 ∧
        Nat.card T.Vertex = 3 ∧ (∀ t a, T.ideal t a ↔ a = 0) ∧
          ∀ (t : T.Tet) (x : T.cell t),
            ‖(T.homeo (Quot.mk _ ⟨t, x⟩) : EuclideanSpace ℝ (Fin 3))‖ = 1 ↔
              (x : Fin 4 → ℝ) 0 = 2 / 3 := by
  obtain ⟨e, he⟩ := exists_realization_doubled_homeomorph_closedBall
  exact ⟨{ doubled fun a => a = 0 with homeo := e },
    ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩, card_edge_doubled fun a => a = 0,
    card_vertex_doubled_eq_zero, fun _ _ => Iff.rfl, he⟩

/-! ### Edges as points of the space -/

/-- The midpoint of the edge `s` of a tetrahedron, in barycentric coordinates: `1 / 2` at the two
ends of the edge and `0` at the other two vertices. -/
noncomputable def edgeMidpoint (s : TetEdge) : Fin 4 → ℝ := fun a => if a ∈ s.1 then 1 / 2 else 0

/-- The midpoint of an edge is a point of the truncated tetrahedron, whichever vertices are
ideal. -/
theorem edgeMidpoint_mem_cell (T : GluedTetrahedra M) (t : T.Tet) (s : TetEdge) :
    edgeMidpoint s ∈ T.cell t := by
  refine ⟨⟨fun a => ?_, ?_⟩, fun a _ => ?_⟩
  · unfold edgeMidpoint
    split_ifs <;> norm_num
  · have h : ∑ a, edgeMidpoint s a = ∑ a ∈ s.1, (1 / 2 : ℝ) := by
      unfold edgeMidpoint
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h, Finset.sum_const, s.2]
    norm_num
  · unfold edgeMidpoint
    split_ifs <;> norm_num

/-- The midpoints of two edges of a tetrahedron are the same point only for the same edge. -/
theorem edgeMidpoint_injective : Function.Injective edgeMidpoint := by
  intro s s' h
  refine Subtype.ext (Finset.ext fun a => ?_)
  have ha := congrFun h a
  unfold edgeMidpoint at ha
  by_cases h1 : a ∈ s.1 <;> by_cases h2 : a ∈ s'.1 <;> simp [h1, h2] at ha ⊢

/-- Carrying the midpoint of an edge along a bijection of the vertices gives the midpoint of the
image edge. -/
theorem edgeMidpoint_comp_symm (σ : Equiv.Perm (Fin 4)) (s s' : TetEdge)
    (h : s'.1 = s.1.image σ) : edgeMidpoint s ∘ σ.symm = edgeMidpoint s' := by
  funext a
  have : σ.symm a ∈ s.1 ↔ a ∈ s'.1 := by
    rw [h, Finset.mem_image]
    exact ⟨fun ha => ⟨_, ha, σ.apply_symm_apply a⟩, fun ⟨c, hc, hca⟩ => by
      rw [← hca, σ.symm_apply_apply]; exact hc⟩
  simp only [Function.comp_apply, edgeMidpoint, this]

/-- The edges of a triangulation are edges of the triangulated space: two edges of tetrahedra
carry the same edge of the triangulation exactly when their midpoints are the same point of the
glued space.  The gluing of the points of a side and the gluing of its edges follow the same
map of the vertices. -/
theorem edge_eq_edge_iff_mk_edgeMidpoint_eq (T : GluedTetrahedra M) (t t' : T.Tet)
    (s s' : TetEdge) :
    T.edge t s = T.edge t' s' ↔
      (Quot.mk T.GlueStep ⟨t, ⟨edgeMidpoint s, edgeMidpoint_mem_cell T t s⟩⟩ : T.realization) =
        Quot.mk T.GlueStep ⟨t', ⟨edgeMidpoint s', edgeMidpoint_mem_cell T t' s'⟩⟩ := by
  constructor
  · intro h
    refine QuotInvariant.apply_eq_of_mk_eq (r := T.EdgeStep)
      (f := fun x : T.Tet × TetEdge => (Quot.mk T.GlueStep
        ⟨x.1, ⟨edgeMidpoint x.2, edgeMidpoint_mem_cell T x.1 x.2⟩⟩ : T.realization)) ?_ h
    rintro ⟨u, r⟩ ⟨u', r'⟩ ⟨f, hu, hr, hu', hr'⟩
    simp only at hu hr hu' hr'
    subst hu hu'
    refine Quot.sound ⟨f, rfl, ?_, rfl, (edgeMidpoint_comp_symm _ _ _ hr').symm⟩
    simp [edgeMidpoint, hr]
  · intro h
    let g : (Σ t : T.Tet, T.cell t) → Set T.Edge := fun p =>
      {e | ∃ r : TetEdge, (p.2 : Fin 4 → ℝ) = edgeMidpoint r ∧ e = T.edge p.1 r}
    have hg : ∀ p q, T.GlueStep p q → g p = g q := by
      rintro ⟨u, x, hx⟩ ⟨u', y, hy⟩ ⟨f, hu, h0, hu', hxy⟩
      simp only at hu h0 hu' hxy
      subst hu hu' hxy
      ext e
      constructor
      · rintro ⟨r, hr, rfl⟩
        change x = edgeMidpoint r at hr
        subst hr
        have hr0 : (T.side (f, false)).2 ∉ r.1 := by
          intro hmem
          simp [edgeMidpoint, hmem] at h0
        let r' : TetEdge := ⟨r.1.image (T.perm f),
          (Finset.card_image_of_injective _ (T.perm f).injective).trans r.2⟩
        exact ⟨r', edgeMidpoint_comp_symm _ r r' rfl, Quot.sound ⟨f, rfl, hr0, rfl, rfl⟩⟩
      · rintro ⟨r', hr', rfl⟩
        change x ∘ (T.perm f).symm = edgeMidpoint r' at hr'
        let r : TetEdge := ⟨r'.1.image (T.perm f).symm,
          (Finset.card_image_of_injective _ (T.perm f).symm.injective).trans r'.2⟩
        have hrr : r'.1 = r.1.image (T.perm f) := by
          simp only [r, Finset.image_image, Equiv.self_comp_symm, Finset.image_id]
        have hx' : x = edgeMidpoint r := by
          have h1 := edgeMidpoint_comp_symm (T.perm f).symm r' r rfl
          rw [← hr'] at h1
          rw [← h1]
          funext a
          simp
        have hr0 : (T.side (f, false)).2 ∉ r.1 := by
          intro hmem
          rw [hx'] at h0
          simp [edgeMidpoint, hmem] at h0
        exact ⟨r, hx', Eq.symm (Quot.sound ⟨f, rfl, hr0, rfl, hrr⟩)⟩
    have h1 := QuotInvariant.apply_eq_of_mk_eq hg h
    have h2 : T.edge t s ∈ g ⟨t, ⟨edgeMidpoint s, edgeMidpoint_mem_cell T t s⟩⟩ := ⟨s, rfl, rfl⟩
    rw [h1] at h2
    obtain ⟨r, hr, he⟩ := h2
    rw [he, edgeMidpoint_injective hr]

/-- The midpoints of the edges of the tetrahedra are as many points of the glued space as the
triangulation has edges: the edges counted by the state sum are edges of the space. -/
theorem card_edge_points (T : GluedTetrahedra M) :
    Nat.card {z : T.realization | ∃ (t : T.Tet) (s : TetEdge),
      z = Quot.mk T.GlueStep ⟨t, ⟨edgeMidpoint s, edgeMidpoint_mem_cell T t s⟩⟩} =
        Nat.card T.Edge := by
  let φ : T.Tet × TetEdge → T.realization := fun x =>
    Quot.mk T.GlueStep ⟨x.1, ⟨edgeMidpoint x.2, edgeMidpoint_mem_cell T x.1 x.2⟩⟩
  have hφ : ∀ x y : T.Tet × TetEdge, T.EdgeStep x y → φ x = φ y := fun x y h =>
    (edge_eq_edge_iff_mk_edgeMidpoint_eq T x.1 y.1 x.2 y.2).1 (Quot.sound h)
  refine (Nat.card_congr (Equiv.ofBijective (fun e : T.Edge => (⟨Quot.lift φ hφ e, ?_⟩ :
    {z : T.realization | ∃ (t : T.Tet) (s : TetEdge),
      z = Quot.mk T.GlueStep ⟨t, ⟨edgeMidpoint s, edgeMidpoint_mem_cell T t s⟩⟩})) ⟨?_, ?_⟩)).symm
  · induction e using Quot.ind with
    | _ x => exact ⟨x.1, x.2, rfl⟩
  · intro e e' h
    induction e using Quot.ind with
    | _ x =>
      induction e' using Quot.ind with
      | _ y =>
        exact (edge_eq_edge_iff_mk_edgeMidpoint_eq T x.1 y.1 x.2 y.2).2 (congrArg Subtype.val h)
  · rintro ⟨z, t, s, rfl⟩
    exact ⟨T.edge t s, rfl⟩

/-! ### The doubled tetrahedron with the second tetrahedron relabelled -/

/-- The sides of the four faces of the relabelled double: the first side of the face `f` is the
side of the first tetrahedron opposite to its vertex `f`, the second side is the side of the
second tetrahedron opposite to its vertex `σ f`. -/
def relabelledSide (σ : Equiv.Perm (Fin 4)) : Fin 4 × Bool ≃ Bool × Fin 4 where
  toFun p := (p.2, if p.2 then σ p.1 else p.1)
  invFun q := (if q.1 then σ.symm q.2 else q.2, q.1)
  left_inv := by
    rintro ⟨f, b⟩
    cases b <;> simp
  right_inv := by
    rintro ⟨b, a⟩
    cases b <;> simp

/-- The relabelled double: the doubled tetrahedron after the vertex `a` of the second tetrahedron
has been given the name `σ a`.  Each side of the first tetrahedron is glued to a side of the
second one, every time by the map `σ` of the vertices, and the vertices of the first tetrahedron
in `I` are ideal together with the vertices of the second one to which they are glued.  For
`σ = 1` this is the doubled tetrahedron; in general the gluing maps are neither the identity nor
involutions. -/
abbrev relabelled (σ : Equiv.Perm (Fin 4)) (I : Fin 4 → Prop) :
    GluedTetrahedra (GluedSpace (relabelledSide σ) (fun _ => σ)
      fun t a => I (if t then σ.symm a else a)) where
  Tet := Bool
  Face := Fin 4
  side := relabelledSide σ
  perm _ := σ
  perm_apex _ := rfl
  ideal t a := I (if t then σ.symm a else a)
  ideal_perm f b _ := by
    change I (σ.symm (σ b)) ↔ I b
    rw [Equiv.symm_apply_apply]
  homeo := Homeomorph.refl _

/-- The barycentric coordinates of a point of the relabelled double with respect to the old names
of the vertices: those of a point of the second tetrahedron are read through `σ`. -/
def relabel (σ : Equiv.Perm (Fin 4)) (b : Bool) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  if b then x ∘ σ else x

/-- In the old names of the vertices, the truncated tetrahedra of the relabelled double are
those of the doubled tetrahedron. -/
theorem relabel_mem_cell_iff (σ : Equiv.Perm (Fin 4)) (I : Fin 4 → Prop) (b : Bool)
    (x : Fin 4 → ℝ) :
    relabel σ b x ∈ (doubled I).cell b ↔ x ∈ (relabelled σ I).cell b := by
  cases b
  · exact Iff.rfl
  · change (x ∘ σ ∈ stdSimplex ℝ (Fin 4) ∧ ∀ a, I a → (x ∘ σ) a ≤ 2 / 3) ↔
      (x ∈ stdSimplex ℝ (Fin 4) ∧ ∀ a, I (σ.symm a) → x a ≤ 2 / 3)
    have h1 : x ∘ σ ∈ stdSimplex ℝ (Fin 4) ↔ x ∈ stdSimplex ℝ (Fin 4) := by
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨fun a => ?_, ?_⟩
        · simpa using h0 (σ.symm a)
        · rw [← h1]
          exact (Equiv.sum_comp σ x).symm
      · rintro ⟨h0, h1⟩
        exact ⟨fun a => h0 (σ a), (Equiv.sum_comp σ x).trans h1⟩
    have h2 : (∀ a, I a → (x ∘ σ) a ≤ 2 / 3) ↔ ∀ a, I (σ.symm a) → x a ≤ 2 / 3 := by
      constructor
      · intro h a ha
        simpa using h (σ.symm a) ha
      · intro h a ha
        exact h (σ a) (by simpa using ha)
    exact and_congr h1 h2

/-- The relabelled double glues two points exactly when the doubled tetrahedron glues the points
with the same coordinates in the old names of the vertices: they have the same coordinates there
and either lie in the same tetrahedron or have a vanishing coordinate.  So the point `x` of a side
of the first tetrahedron is glued to the point `y` of the second with `y (σ a) = x a`, and to no
other. -/
theorem relabelled_mk_eq_mk_iff (σ : Equiv.Perm (Fin 4)) (I : Fin 4 → Prop) (b b' : Bool)
    (x y : Fin 4 → ℝ) (hx : x ∈ (relabelled σ I).cell b) (hy : y ∈ (relabelled σ I).cell b') :
    (Quot.mk (relabelled σ I).GlueStep ⟨b, ⟨x, hx⟩⟩ : (relabelled σ I).realization) =
      Quot.mk _ ⟨b', ⟨y, hy⟩⟩ ↔
        relabel σ b x = relabel σ b' y ∧ (b = b' ∨ ∃ a, x a = 0) := by
  have hstep : ∀ p q : Σ t : (relabelled σ I).Tet, (relabelled σ I).cell t,
      (relabelled σ I).GlueStep p q →
        relabel σ p.1 (p.2 : Fin 4 → ℝ) = relabel σ q.1 (q.2 : Fin 4 → ℝ) := by
    rintro ⟨t, u, hu⟩ ⟨t', v, hv⟩ ⟨f, ht, -, ht', huv⟩
    change t = false at ht
    change t' = true at ht'
    subst ht ht'
    change v = u ∘ σ.symm at huv
    subst huv
    funext a
    simp [relabel]
  have hinj : ∀ (c : Bool) (u v : Fin 4 → ℝ), relabel σ c u = relabel σ c v → u = v := by
    intro c u v h
    cases c
    · exact h
    · funext a
      simpa [relabel] using congrFun h (σ.symm a)
  constructor
  · intro h
    refine ⟨QuotInvariant.apply_eq_of_mk_eq
      (f := fun p : Σ t : (relabelled σ I).Tet, (relabelled σ I).cell t =>
        relabel σ p.1 (p.2 : Fin 4 → ℝ)) hstep h, ?_⟩
    by_contra hne
    push Not at hne
    have hpos : ∀ a, 0 < x a := fun a => lt_of_le_of_ne (hx.1.1 a) (hne.2 a).symm
    have := (mk_eq_mk_iff_of_pos (relabelled σ I) ⟨b, ⟨x, hx⟩⟩ ⟨b', ⟨y, hy⟩⟩ hpos).1 h
    exact hne.1 (congrArg Sigma.fst this)
  · rintro ⟨hxy, hb | ⟨a, ha⟩⟩
    · subst hb
      obtain rfl := hinj b x y hxy
      rfl
    · have key : ∀ (u v : Fin 4 → ℝ) (hu : u ∈ (relabelled σ I).cell false)
          (hv : v ∈ (relabelled σ I).cell true) (c : Fin 4), u c = 0 → u = v ∘ σ →
          (Quot.mk (relabelled σ I).GlueStep ⟨false, ⟨u, hu⟩⟩ : (relabelled σ I).realization) =
            Quot.mk _ ⟨true, ⟨v, hv⟩⟩ := by
        intro u v hu hv c hc huv
        refine Quot.sound ⟨c, rfl, hc, rfl, ?_⟩
        change v = u ∘ σ.symm
        rw [huv]
        funext d
        simp
      cases b <;> cases b'
      · obtain rfl := hinj false x y hxy
        rfl
      · exact key x y hx hy a ha hxy
      · refine (key y x hy hx (σ.symm a) ?_ hxy.symm).symm
        have := congrFun hxy (σ.symm a)
        simp only [relabel, if_true, Function.comp_apply, Equiv.apply_symm_apply] at this
        simpa [relabel] using this.symm.trans ha
      · obtain rfl := hinj true x y hxy
        rfl

/-- Relabelling the vertices of the second tetrahedron does not change the space: the space of
the relabelled double is homeomorphic to the space of the doubled tetrahedron, by a map that
keeps the tetrahedra and the coordinates of the points in the old names of the vertices. -/
theorem exists_realization_relabelled_homeomorph_doubled (σ : Equiv.Perm (Fin 4))
    (I : Fin 4 → Prop) :
    ∃ e : (relabelled σ I).realization ≃ₜ (doubled I).realization,
      ∀ (b : Bool) (x : (relabelled σ I).cell b),
        e (Quot.mk _ ⟨b, x⟩) = Quot.mk _ ⟨b, ⟨relabel σ b (x : Fin 4 → ℝ),
          (relabel_mem_cell_iff σ I b _).2 x.2⟩⟩ := by
  have hback : ∀ (b : Bool) (y : Fin 4 → ℝ),
      relabel σ b (if b then y ∘ σ.symm else y) = y := by
    intro b y
    cases b
    · rfl
    · funext a
      simp [relabel]
  have hmem : ∀ (b : Bool) (y : (doubled I).cell b),
      (if b then (y : Fin 4 → ℝ) ∘ σ.symm else y) ∈ (relabelled σ I).cell b := fun b y =>
    (relabel_mem_cell_iff σ I b _).1 (by rw [hback]; exact y.2)
  let F : (Σ t : (relabelled σ I).Tet, (relabelled σ I).cell t) → (doubled I).realization :=
    fun p => Quot.mk _ ⟨p.1, ⟨relabel σ p.1 (p.2 : Fin 4 → ℝ),
      (relabel_mem_cell_iff σ I p.1 _).2 p.2.2⟩⟩
  let G : (Σ t : (doubled I).Tet, (doubled I).cell t) → (relabelled σ I).realization :=
    fun p => Quot.mk _ ⟨p.1, ⟨_, hmem p.1 p.2⟩⟩
  have hzero : ∀ (b : Bool) (x : Fin 4 → ℝ), (∃ a, relabel σ b x a = 0) ↔ ∃ a, x a = 0 := by
    intro b x
    cases b
    · exact Iff.rfl
    · exact ⟨fun ⟨a, ha⟩ => ⟨σ a, ha⟩, fun ⟨a, ha⟩ => ⟨σ.symm a, by simpa [relabel] using ha⟩⟩
  have hF : ∀ p q, (relabelled σ I).GlueStep p q → F p = F q := by
    rintro ⟨b, x, hx⟩ ⟨b', y, hy⟩ h
    refine (doubledTetrahedron_mk_eq_mk_iff I b b' _ _ _ _).2 ?_
    obtain ⟨h1, h2⟩ := (relabelled_mk_eq_mk_iff σ I b b' x y hx hy).1 (Quot.sound h)
    exact ⟨h1, h2.imp_right (hzero b x).2⟩
  have hG : ∀ p q, (doubled I).GlueStep p q → G p = G q := by
    rintro ⟨b, x, hx⟩ ⟨b', y, hy⟩ h
    refine (relabelled_mk_eq_mk_iff σ I b b' _ _ _ _).2 ?_
    obtain ⟨h1, h2⟩ := (doubledTetrahedron_mk_eq_mk_iff I b b' x y hx hy).1 (Quot.sound h)
    rw [hback, hback]
    refine ⟨h1, h2.imp_right fun h0 => ?_⟩
    rw [← hzero b, hback]
    exact h0
  have hFc : Continuous F := by
    refine continuous_sigma fun b => ?_
    have hc : Continuous fun x : (relabelled σ I).cell b => relabel σ b (x : Fin 4 → ℝ) := by
      cases b
      · exact continuous_subtype_val
      · exact continuous_pi fun a => (continuous_apply (σ a)).comp continuous_subtype_val
    exact (continuous_quot_mk (r := (doubled I).GlueStep)).comp
      ((continuous_sigmaMk (σ := fun t : Bool => (doubled I).cell t) (i := b)).comp
        (hc.subtype_mk fun x => (relabel_mem_cell_iff σ I b _).2 x.2))
  have hGc : Continuous G := by
    refine continuous_sigma fun b => ?_
    have hc : Continuous fun y : (doubled I).cell b =>
        (if b then (y : Fin 4 → ℝ) ∘ σ.symm else y) := by
      cases b
      · exact continuous_subtype_val
      · exact continuous_pi fun a => (continuous_apply (σ.symm a)).comp continuous_subtype_val
    exact (continuous_quot_mk (r := (relabelled σ I).GlueStep)).comp
      ((continuous_sigmaMk (σ := fun t : Bool => (relabelled σ I).cell t) (i := b)).comp
        (hc.subtype_mk (hmem b)))
  refine ⟨{ toFun := Quot.lift F hF
            invFun := Quot.lift G hG
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := continuous_quot_lift hF hFc
            continuous_invFun := continuous_quot_lift hG hGc }, fun b x => rfl⟩
  · rintro ⟨b, x, hx⟩
    change (Quot.mk _ ⟨b, ⟨if b then relabel σ b x ∘ σ.symm else relabel σ b x, _⟩⟩ :
      (relabelled σ I).realization) = Quot.mk _ ⟨b, ⟨x, hx⟩⟩
    congr 3
    cases b
    · rfl
    · funext a
      simp [relabel]
  · rintro ⟨b, y, hy⟩
    change (Quot.mk _ ⟨b, ⟨relabel σ b (if b then y ∘ σ.symm else y), _⟩⟩ :
      (doubled I).realization) = Quot.mk _ ⟨b, ⟨y, hy⟩⟩
    congr 3
    exact hback b y

/-- The relabelled double without ideal vertices is a triangulation of the 3-sphere, whatever
the map `σ`: a gluing by maps of the vertices that are not the identity, whose space is
identified. -/
theorem nonempty_realization_relabelled_homeomorph_sphere (σ : Equiv.Perm (Fin 4)) :
    Nonempty ((relabelled σ fun _ => False).realization ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨e₀⟩ := nonempty_realization_doubledTetrahedron_homeomorph_sphere
  obtain ⟨e, -⟩ := exists_realization_relabelled_homeomorph_doubled σ fun _ => False
  exact ⟨e.trans e₀⟩

/-! ### The figure-eight gluing without truncation -/

/-- The gluing of the figure-eight triangulation with no vertex ideal: the same two tetrahedra
and the same four gluing maps, but no corner is cut off, as a triangulation of the space that
it glues.  All eight vertices of the tetrahedra are glued to one vertex. -/
abbrev figureEightClosed :
    GluedTetrahedra (GluedSpace figureEightSide figureEightPerm fun _ _ => False) where
  Tet := Bool
  Face := Fin 4
  side := figureEightSide
  perm := figureEightPerm
  perm_apex _ := rfl
  ideal _ _ := False
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The vertex of the untruncated figure-eight gluing carried by a vertex of a tetrahedron. -/
def figureEightClosedVertex (x : Bool × Fin 4) : figureEightClosed.Vertex :=
  Quot.mk _ ⟨x, fun h => h⟩

/-- Each vertex of the first tetrahedron is glued to a vertex of the second one across some
face, and the vertices of the second tetrahedron so reached are listed. -/
theorem figureEightClosedVertex_eq (x : Bool × Fin 4) :
    figureEightClosedVertex x = figureEightClosedVertex (false, 0) := by
  have step : ∀ (f : Fin 4) (b : Fin 4), b ≠ f →
      figureEightClosedVertex (false, b) = figureEightClosedVertex (true, figureEightPerm f b) :=
    fun f b hb => Quot.sound ⟨f, rfl, hb, rfl⟩
  have h11 := step 0 1 (by decide)
  have h01 := step 1 0 (by decide)
  have h02 := step 2 0 (by decide)
  have h30 := step 1 3 (by decide)
  have h32 := step 0 3 (by decide)
  have h20 := step 3 2 (by decide)
  have h23 := step 0 2 (by decide)
  have h13 := step 2 1 (by decide)
  change figureEightClosedVertex (false, 1) = figureEightClosedVertex (true, 1) at h11
  change figureEightClosedVertex (false, 0) = figureEightClosedVertex (true, 1) at h01
  change figureEightClosedVertex (false, 0) = figureEightClosedVertex (true, 2) at h02
  change figureEightClosedVertex (false, 3) = figureEightClosedVertex (true, 0) at h30
  change figureEightClosedVertex (false, 3) = figureEightClosedVertex (true, 2) at h32
  change figureEightClosedVertex (false, 2) = figureEightClosedVertex (true, 0) at h20
  change figureEightClosedVertex (false, 2) = figureEightClosedVertex (true, 3) at h23
  change figureEightClosedVertex (false, 1) = figureEightClosedVertex (true, 3) at h13
  obtain ⟨t, a⟩ := x
  have h3 : figureEightClosedVertex (false, 3) = figureEightClosedVertex (false, 0) :=
    h32.trans h02.symm
  have h2 : figureEightClosedVertex (false, 2) = figureEightClosedVertex (false, 0) :=
    h20.trans (h30.symm.trans h3)
  have h1 : figureEightClosedVertex (false, 1) = figureEightClosedVertex (false, 0) :=
    h11.trans h01.symm
  cases t
  · fin_cases a
    · rfl
    · exact h1
    · exact h2
    · exact h3
  · fin_cases a
    · exact h30.symm.trans h3
    · exact h01.symm
    · exact h02.symm
    · exact h23.symm.trans h2

/-- The untruncated figure-eight gluing has exactly one vertex: the value of the source for
the gluing of two tetrahedra with two edges. -/
theorem card_vertex_figureEightClosed : Nat.card figureEightClosed.Vertex = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun v w => ?_⟩, ⟨figureEightClosedVertex (false, 0)⟩⟩
  induction v using Quot.ind with
  | _ x =>
    induction w using Quot.ind with
    | _ y =>
      exact (figureEightClosedVertex_eq x.1).trans (figureEightClosedVertex_eq y.1).symm

/-- The edges of a gluing do not depend on which vertices are ideal: the untruncated
figure-eight gluing has the two edges of the figure-eight triangulation. -/
theorem card_edge_figureEightClosed : Nat.card figureEightClosed.Edge = 2 :=
  card_edge_figureEight

/-- The untruncated figure-eight gluing has two tetrahedra, four faces, two edges and one
vertex, so that vertices minus edges plus faces minus tetrahedra is `1 - 2 + 4 - 2 = 1`: its
space is not a closed 3-manifold, whose Euler characteristic is `0`. -/
theorem euler_figureEightClosed :
    Fintype.card figureEightClosed.Tet = 2 ∧ Fintype.card figureEightClosed.Face = 4 ∧
      (Nat.card figureEightClosed.Vertex : ℤ) - Nat.card figureEightClosed.Edge +
        Fintype.card figureEightClosed.Face - Fintype.card figureEightClosed.Tet = 1 := by
  rw [card_vertex_figureEightClosed, card_edge_figureEightClosed]
  exact ⟨rfl, rfl, rfl⟩

/-! ### The Gieseking gluing -/

/-- The gluing maps of the two faces of the Gieseking gluing: `0 ↦ 3, 1 ↦ 1, 2 ↦ 0, 3 ↦ 2` and
`0 ↦ 3, 1 ↦ 0, 2 ↦ 2, 3 ↦ 1`. -/
def giesekingPerm (f : Fin 2) : Equiv.Perm (Fin 4) where
  toFun := ![![3, 1, 0, 2], ![3, 0, 2, 1]] f
  invFun := ![![2, 1, 3, 0], ![1, 3, 2, 0]] f
  left_inv := by revert f; decide
  right_inv := by revert f; decide

/-- The sides of the two faces of the Gieseking gluing: the first face has the sides opposite
to the vertices `3` and `2`, the second the sides opposite to `1` and `0`. -/
def giesekingSide : Fin 2 × Bool ≃ Unit × Fin 4 where
  toFun p := ((), match p with
    | (0, false) => 3
    | (0, true) => 2
    | (1, false) => 1
    | (1, true) => 0)
  invFun q := match q.2 with
    | 3 => (0, false)
    | 2 => (0, true)
    | 1 => (1, false)
    | 0 => (1, true)
  left_inv := by decide
  right_inv := by decide

/-- The Gieseking gluing: one tetrahedron with all vertices ideal, whose side `0 1 2` is glued
to the side `3 1 0` and whose side `0 2 3` is glued to the side `3 2 1`, the vertices in this
order, as a triangulation of the space that it glues.  It is the ideal triangulation of the
Gieseking manifold by one tetrahedron. -/
abbrev gieseking :
    GluedTetrahedra (GluedSpace giesekingSide giesekingPerm fun _ _ => True) where
  Tet := Unit
  Face := Fin 2
  side := giesekingSide
  perm := giesekingPerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- In the Gieseking gluing all six edges of the tetrahedron carry the same edge of the
triangulation. -/
theorem edge_gieseking_eq (s : TetEdge) :
    gieseking.edge () s = gieseking.edge () ⟨{0, 1}, rfl⟩ := by
  have step : ∀ (f : Fin 2) (s s' : TetEdge), (giesekingSide (f, false)).2 ∉ s.1 →
      s'.1 = s.1.image (giesekingPerm f) → gieseking.edge () s = gieseking.edge () s' :=
    fun f s s' h h' => Quot.sound ⟨f, rfl, h, rfl, h'⟩
  have h1 : gieseking.edge () ⟨{1, 2}, rfl⟩ = gieseking.edge () ⟨{0, 1}, rfl⟩ :=
    step 0 _ _ (by decide) (by decide)
  have h2 : gieseking.edge () ⟨{0, 1}, rfl⟩ = gieseking.edge () ⟨{1, 3}, rfl⟩ :=
    step 0 _ _ (by decide) (by decide)
  have h3 : gieseking.edge () ⟨{0, 3}, rfl⟩ = gieseking.edge () ⟨{1, 3}, rfl⟩ :=
    step 1 _ _ (by decide) (by decide)
  have h4 : gieseking.edge () ⟨{0, 2}, rfl⟩ = gieseking.edge () ⟨{0, 3}, rfl⟩ :=
    step 0 _ _ (by decide) (by decide)
  have h5 : gieseking.edge () ⟨{0, 2}, rfl⟩ = gieseking.edge () ⟨{2, 3}, rfl⟩ :=
    step 1 _ _ (by decide) (by decide)
  have hs : s = ⟨{0, 1}, rfl⟩ ∨ s = ⟨{0, 2}, rfl⟩ ∨ s = ⟨{0, 3}, rfl⟩ ∨ s = ⟨{1, 2}, rfl⟩ ∨
      s = ⟨{1, 3}, rfl⟩ ∨ s = ⟨{2, 3}, rfl⟩ := by
    revert s
    decide
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact h4.trans (h3.trans h2.symm)
  · exact h3.trans h2.symm
  · exact h1
  · exact h2.symm
  · exact h5.symm.trans (h4.trans (h3.trans h2.symm))

/-- The Gieseking gluing has exactly one edge: one tetrahedron, one edge. -/
theorem card_edge_gieseking : Nat.card gieseking.Edge = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun v w => ?_⟩, ⟨gieseking.edge () ⟨{0, 1}, rfl⟩⟩⟩
  induction v using Quot.ind with
  | _ x =>
    induction w using Quot.ind with
    | _ y => exact (edge_gieseking_eq x.2).trans (edge_gieseking_eq y.2).symm

/-- The Gieseking gluing, an ideal triangulation, has no vertices. -/
theorem isEmpty_vertex_gieseking : IsEmpty gieseking.Vertex :=
  isEmpty_vertex gieseking fun _ _ => trivial

/-- The Gieseking gluing has one tetrahedron, two faces and one edge, so that minus edges plus
faces minus tetrahedra is `- 1 + 2 - 1 = 0`, as for a compact 3-manifold whose boundary is a
torus or a Klein bottle. -/
theorem euler_gieseking :
    Fintype.card gieseking.Tet = 1 ∧ Fintype.card gieseking.Face = 2 ∧
      (Fintype.card gieseking.Face : ℤ) - Nat.card gieseking.Edge -
        Fintype.card gieseking.Tet = 0 := by
  rw [card_edge_gieseking]
  exact ⟨rfl, rfl, rfl⟩

/-! ### Two tetrahedra with one edge -/

/-- The gluing maps of the four faces of the gluing of two tetrahedra with one edge: the
identity, and for the faces `1`, `2`, `3` the rotations `0 ↦ 2 ↦ 3 ↦ 0`, `0 ↦ 1 ↦ 3 ↦ 0` and
`0 ↦ 1 ↦ 2 ↦ 0` about the vertex with the name of the face. -/
def oneEdgePerm (f : Fin 4) : Equiv.Perm (Fin 4) where
  toFun := ![![0, 1, 2, 3], ![2, 1, 3, 0], ![1, 3, 2, 0], ![1, 2, 0, 3]] f
  invFun := ![![0, 1, 2, 3], ![3, 1, 0, 2], ![3, 0, 2, 1], ![2, 0, 1, 3]] f
  left_inv := by revert f; decide
  right_inv := by revert f; decide

/-- An ideal triangulation by two tetrahedra with one edge, as a triangulation of the space
that it glues: the side of the first tetrahedron opposite to the vertex `f` is glued to the
side of the second tetrahedron opposite to its vertex `f`, by the identity for `f = 0` and by a
rotation of the three vertices of the side for the other three, and all vertices are ideal.
All twelve edges of the two tetrahedra are glued to one edge. -/
abbrev oneEdge :
    GluedTetrahedra (GluedSpace (Equiv.prodComm (Fin 4) Bool) oneEdgePerm fun _ _ => True) where
  Tet := Bool
  Face := Fin 4
  side := Equiv.prodComm (Fin 4) Bool
  perm := oneEdgePerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- In the gluing of two tetrahedra with one edge, every edge of a tetrahedron carries the same
edge of the triangulation. -/
theorem edge_oneEdge_eq (t : Bool) (s : TetEdge) :
    oneEdge.edge t s = oneEdge.edge false ⟨{0, 1}, rfl⟩ := by
  have step : ∀ (f : Fin 4) (s s' : TetEdge), f ∉ s.1 → s'.1 = s.1.image (oneEdgePerm f) →
      oneEdge.edge false s = oneEdge.edge true s' :=
    fun f s s' h h' => Quot.sound ⟨f, rfl, h, rfl, h'⟩
  have ht13 : oneEdge.edge true ⟨{1, 3}, rfl⟩ = oneEdge.edge false ⟨{0, 1}, rfl⟩ :=
    (step 2 ⟨{0, 1}, rfl⟩ ⟨{1, 3}, rfl⟩ (by decide) (by decide)).symm
  have ht12 : oneEdge.edge true ⟨{1, 2}, rfl⟩ = oneEdge.edge false ⟨{0, 1}, rfl⟩ :=
    (step 3 ⟨{0, 1}, rfl⟩ ⟨{1, 2}, rfl⟩ (by decide) (by decide)).symm
  have hf13 : oneEdge.edge false ⟨{1, 3}, rfl⟩ = oneEdge.edge false ⟨{0, 1}, rfl⟩ :=
    (step 0 ⟨{1, 3}, rfl⟩ ⟨{1, 3}, rfl⟩ (by decide) (by decide)).trans ht13
  have hf12 : oneEdge.edge false ⟨{1, 2}, rfl⟩ = oneEdge.edge false ⟨{0, 1}, rfl⟩ :=
    (step 0 ⟨{1, 2}, rfl⟩ ⟨{1, 2}, rfl⟩ (by decide) (by decide)).trans ht12
  have ht03 : oneEdge.edge true ⟨{0, 3}, rfl⟩ = oneEdge.edge false ⟨{0, 1}, rfl⟩ :=
    (step 2 ⟨{1, 3}, rfl⟩ ⟨{0, 3}, rfl⟩ (by decide) (by decide)).symm.trans hf13
  have ht02 : oneEdge.edge true ⟨{0, 2}, rfl⟩ = oneEdge.edge false ⟨{0, 1}, rfl⟩ :=
    (step 3 ⟨{1, 2}, rfl⟩ ⟨{0, 2}, rfl⟩ (by decide) (by decide)).symm.trans hf12
  have hf23 : oneEdge.edge false ⟨{2, 3}, rfl⟩ = oneEdge.edge false ⟨{0, 1}, rfl⟩ :=
    (step 1 ⟨{2, 3}, rfl⟩ ⟨{0, 3}, rfl⟩ (by decide) (by decide)).trans ht03
  have hf03 : oneEdge.edge false ⟨{0, 3}, rfl⟩ = oneEdge.edge false ⟨{0, 1}, rfl⟩ :=
    (step 1 ⟨{0, 3}, rfl⟩ ⟨{0, 2}, rfl⟩ (by decide) (by decide)).trans ht02
  have ht23 : oneEdge.edge true ⟨{2, 3}, rfl⟩ = oneEdge.edge false ⟨{0, 1}, rfl⟩ :=
    (step 0 ⟨{2, 3}, rfl⟩ ⟨{2, 3}, rfl⟩ (by decide) (by decide)).symm.trans hf23
  have ht01 : oneEdge.edge true ⟨{0, 1}, rfl⟩ = oneEdge.edge false ⟨{0, 1}, rfl⟩ :=
    (step 2 ⟨{0, 3}, rfl⟩ ⟨{0, 1}, rfl⟩ (by decide) (by decide)).symm.trans hf03
  have hf02 : oneEdge.edge false ⟨{0, 2}, rfl⟩ = oneEdge.edge false ⟨{0, 1}, rfl⟩ :=
    (step 1 ⟨{0, 2}, rfl⟩ ⟨{2, 3}, rfl⟩ (by decide) (by decide)).trans ht23
  have hs : s = ⟨{0, 1}, rfl⟩ ∨ s = ⟨{0, 2}, rfl⟩ ∨ s = ⟨{0, 3}, rfl⟩ ∨ s = ⟨{1, 2}, rfl⟩ ∨
      s = ⟨{1, 3}, rfl⟩ ∨ s = ⟨{2, 3}, rfl⟩ := by
    revert s
    decide
  cases t
  · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact hf02
    · exact hf03
    · exact hf12
    · exact hf13
    · exact hf23
  · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ht01
    · exact ht02
    · exact ht03
    · exact ht12
    · exact ht13
    · exact ht23

/-- The gluing of two tetrahedra with one edge has exactly one edge. -/
theorem card_edge_oneEdge : Nat.card oneEdge.Edge = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun v w => ?_⟩, ⟨oneEdge.edge false ⟨{0, 1}, rfl⟩⟩⟩
  induction v using Quot.ind with
  | _ x =>
    induction w using Quot.ind with
    | _ y => exact (edge_oneEdge_eq x.1 x.2).trans (edge_oneEdge_eq y.1 y.2).symm

/-- The gluing of two tetrahedra with one edge, an ideal triangulation, has no vertices. -/
theorem isEmpty_vertex_oneEdge : IsEmpty oneEdge.Vertex :=
  isEmpty_vertex oneEdge fun _ _ => trivial

/-- The gluing of two tetrahedra with one edge has two tetrahedra, four faces and one edge, so
that edges minus faces plus tetrahedra is `1 - 4 + 2 = - 1`, the Euler characteristic of a
compact 3-manifold whose boundary is a surface of genus two. -/
theorem euler_oneEdge :
    Fintype.card oneEdge.Tet = 2 ∧ Fintype.card oneEdge.Face = 4 ∧
      (Nat.card oneEdge.Edge : ℤ) - Fintype.card oneEdge.Face + Fintype.card oneEdge.Tet =
        -1 := by
  rw [card_edge_oneEdge]
  exact ⟨rfl, rfl, rfl⟩

end TuraevViro.GluedTetrahedraSanity
