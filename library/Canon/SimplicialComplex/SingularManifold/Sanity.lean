/-
Tests for links, singular 3-manifolds and orientations of simplicial complexes.
-/
import Canon.SimplicialComplex.SingularManifold
import Canon.Lemmas.SimplicialComplex.Examples
import Canon.Lemmas.SimplicialComplex.SingularManifold
import Canon.Lemmas.SimplicialComplex.OrientedFaces
import Canon.Lemmas.SimplicialComplex.PLHomeomorphic
import Canon.Lemmas.SimplicialComplex.SurfaceEuler
import Canon.Lemmas.SimplicialComplex.Gluing
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Tests for links, singular 3-manifolds and orientations

The running example is the boundary of the 4-simplex with vertices `Fin 5`, a triangulated
3-sphere: the complex `skeleton (Fin 5) 3` of all nonempty sets of at most four vertices, with
the orientation `simplexBoundaryOrientation 4` in which the ordering `(σ 1, σ 2, σ 3, σ 4)` of a
tetrahedron is positive when the permutation `σ` is even.  Further examples are two such spheres
with a common vertex, the join of two triangle boundaries (a 3-sphere in which an edge has a
square as its link) and the orange with `p` segments around an edge.

The definition of a singular manifold asks nothing of the links of vertices.  The section on the
Euler number says what this allows: the Euler number of a singular manifold is the sum of
`1 - χ(link v) / 2` over its vertices, so it vanishes when all vertex links have the Euler number
of a 2-sphere, while isolated points and a vertex common to two spheres change it.  For connected
vertex links the criterion of the source holds: a connected vertex link has Euler number at most
two, so the Euler number is not negative and is zero exactly when all vertex links have the
Euler number of a 2-sphere.

The section on gluing does the same for the other remark of the source: among finite complexes,
the singular manifolds whose vertex links are non-empty and connected are exactly the complexes
glued from tetrahedra along their triangles; a set of points and two spheres with a common vertex
are singular manifolds that are not glued in this way.

The section on ordered simplices gives the orientations of the source back: on a singular manifold
that is a simplicial complex in its sense, they are the signs `+` and `-` of the tetrahedra for
which each triangle has both signs exactly once.
-/

namespace PreAbstractSimplicialComplex.SingularManifoldSanity

open Equiv

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-! ### Links -/

/-- The link of `s` consists of the faces of the star of `s` that do not meet `s`. -/
theorem link_star (K : PreAbstractSimplicialComplex V) (s t : Finset V) :
    t ∈ (K.link s).faces ↔ t.Nonempty ∧ Disjoint t s ∧ ∃ u ∈ K.faces, s ⊆ u ∧ t ⊆ u :=
  mem_faces_link_iff_exists

/-- The link of the empty set is the whole complex. -/
theorem link_empty (K : PreAbstractSimplicialComplex V) : K.link ∅ = K :=
  PreAbstractSimplicialComplex.link_empty K

/-- The link of a nonempty set that is not a face is empty. -/
theorem link_non_face (K : PreAbstractSimplicialComplex V) (s : Finset V) (hs : s.Nonempty)
    (h : s ∉ K.faces) : K.link s = ⊥ :=
  link_eq_bot hs h

/-- A link is a subcomplex. -/
theorem link_subcomplex (K : PreAbstractSimplicialComplex V) (s : Finset V) : K.link s ≤ K :=
  link_le K s

/-- No face of the link of `s` contains a point of `s`. -/
theorem link_avoids (K : PreAbstractSimplicialComplex V) (s t : Finset V) (x : V) (hx : x ∈ s)
    (ht : t ∈ (K.link s).faces) : x ∉ t :=
  fun hxt => Finset.disjoint_left.mp ht.2.1 hxt hx

/-- Links grow with the complex. -/
theorem link_monotone (K L : PreAbstractSimplicialComplex V) (h : K ≤ L) (s : Finset V) :
    K.link s ≤ L.link s :=
  link_mono h s

/-- The link of `t` in the link of `s` is the link of `s ∪ t`. -/
theorem link_of_link (K : PreAbstractSimplicialComplex V) (s t : Finset V) (h : Disjoint s t) :
    (K.link s).link t = K.link (s ∪ t) :=
  link_link K h

/-- Links in a union of two complexes. -/
theorem link_union (K L : PreAbstractSimplicialComplex V) (s : Finset V) :
    (K ⊔ L).link s = K.link s ⊔ L.link s :=
  link_sup K L s

/-- Links are carried along by an injective renaming of the vertices. -/
theorem link_renaming (K : PreAbstractSimplicialComplex V) (f : V → W)
    (hf : Function.Injective f) (s : Finset V) :
    (K.map f).link (s.image f) = (K.link s).map f :=
  link_map K hf s

/-- The vertices of the link of `s` are the points that span a face with `s`. -/
theorem link_vertices (K : PreAbstractSimplicialComplex V) (s : Finset V) (v : V) :
    v ∈ (K.link s).vertices ↔ v ∉ s ∧ insert v s ∈ K.faces :=
  mem_vertices_link

/-- In the full simplex the link of `s` is the full simplex on the other vertices. -/
theorem link_full_simplex (s t : Finset V) :
    t ∈ ((⊤ : PreAbstractSimplicialComplex V).link s).faces ↔ t.Nonempty ∧ Disjoint t s :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.1.mono Finset.subset_union_left⟩⟩

/-- In the boundary of the 4-simplex the link of a vertex is the boundary of the opposite
tetrahedron: all sets of one, two or three of the other four vertices. -/
theorem link_vertex_simplex_boundary (v : Fin 5) (t : Finset (Fin 5)) :
    t ∈ ((skeleton (Fin 5) 3).link {v}).faces ↔ t.Nonempty ∧ v ∉ t ∧ t.card ≤ 3 := by
  rw [mem_faces_link_skeleton, Finset.card_singleton, Finset.disjoint_singleton_right]
  exact and_congr_right fun _ => and_congr_right fun _ => by constructor <;> intro h <;> omega

/-- In the boundary of the 4-simplex the link of the edge `{3, 4}` is the boundary of the
triangle `{0, 1, 2}`. -/
theorem link_edge_simplex_boundary (t : Finset (Fin 5)) :
    t ∈ ((skeleton (Fin 5) 3).link {3, 4}).faces ↔
      t = {0} ∨ t = {1} ∨ t = {2} ∨ t = {0, 1} ∨ t = {0, 2} ∨ t = {1, 2} := by
  rw [mem_faces_link_skeleton]
  revert t
  decide

/-- In the boundary of the 4-simplex the link of the triangle `{2, 3, 4}` consists of the two
vertices `0` and `1`. -/
theorem link_triangle_simplex_boundary (t : Finset (Fin 5)) :
    t ∈ ((skeleton (Fin 5) 3).link {2, 3, 4}).faces ↔ t = {0} ∨ t = {1} := by
  rw [mem_faces_link_skeleton]
  revert t
  decide

/-- In the boundary of the 4-simplex the link of a tetrahedron is empty. -/
theorem link_tetrahedron_simplex_boundary (s : Finset (Fin 5)) (hs : s.card = 4) :
    (skeleton (Fin 5) 3).link s = ⊥ := by
  ext t
  change t ∈ ((skeleton (Fin 5) 3).link s).faces ↔ False
  rw [mem_faces_link_skeleton, hs]
  refine iff_false_intro fun h => ?_
  have := h.1.card_pos
  omega

/-- The star of a face is the join of the face with its link: the faces containing a face `s`
are `s` itself and the unions of `s` with the faces of its link. -/
theorem star_eq_join (K : PreAbstractSimplicialComplex V) (s u : Finset V) (hs : s ∈ K.faces) :
    u ∈ K.faces ∧ s ⊆ u ↔ u = s ∨ ∃ t ∈ (K.link s).faces, u = s ∪ t := by
  constructor
  · rintro ⟨hu, hsu⟩
    by_cases h : u \ s = ∅
    · exact Or.inl (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h) hsu)
    · refine Or.inr ⟨u \ s, ⟨Finset.nonempty_iff_ne_empty.mpr h, Finset.sdiff_disjoint, ?_⟩, ?_⟩
      · rwa [Finset.sdiff_union_of_subset hsu]
      · rw [Finset.union_sdiff_of_subset hsu]
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨hs, Finset.Subset.refl _⟩
    · exact ⟨by rw [Finset.union_comm]; exact ht.2.2, Finset.subset_union_left⟩

/-- The orange with `p` segments: the tetrahedra `N S Eᵢ Eᵢ₊₁` around the edge `N S`, the index
`i` running through `ZMod p`.  There is a complex with these tetrahedra and their faces, and in
it the link of the edge `N S` is the polygon through `E₀, …, E_{p-1}`, a circle for `p ≥ 3`. -/
theorem link_orange (p : ℕ) :
    ∃ K : PreAbstractSimplicialComplex (Fin 2 ⊕ ZMod p),
      (∀ t, t ∈ K.faces ↔ t.Nonempty ∧
        ∃ i : ZMod p, t ⊆ {Sum.inl 0, Sum.inl 1, Sum.inr i, Sum.inr (i + 1)}) ∧
      (∀ t, t ∈ (K.link {Sum.inl 0, Sum.inl 1}).faces ↔
        ∃ i : ZMod p, t = {Sum.inr i} ∨ t = {Sum.inr i, Sum.inr (i + 1)}) ∧
      (3 ≤ p → (K.link {Sum.inl 0, Sum.inl 1}).IsCircle) := by
  let K : PreAbstractSimplicialComplex (Fin 2 ⊕ ZMod p) :=
    { faces := {t | t.Nonempty ∧
        ∃ i : ZMod p, t ⊆ {Sum.inl 0, Sum.inl 1, Sum.inr i, Sum.inr (i + 1)}}
      isRelLowerSet_faces := fun {t} ht =>
        ⟨ht.1, fun u hut hu => ⟨hu, ht.2.imp fun i hi => hut.trans hi⟩⟩ }
  have hlink : ∀ t, t ∈ (K.link {Sum.inl 0, Sum.inl 1}).faces ↔
      ∃ i : ZMod p, t = {Sum.inr i} ∨ t = {Sum.inr i, Sum.inr (i + 1)} := by
    intro t
    constructor
    · rintro ⟨hne, hdisj, -, i, hi⟩
      have hsub : t ⊆ {Sum.inr i, Sum.inr (i + 1)} := by
        intro x hx
        have hx' := hi (Finset.mem_union_left _ hx)
        have hx0 : x ≠ Sum.inl 0 := fun h =>
          Finset.disjoint_left.mp hdisj hx (by simp [h])
        have hx1 : x ≠ Sum.inl 1 := fun h =>
          Finset.disjoint_left.mp hdisj hx (by simp [h])
        simpa [hx0, hx1] using hx'
      have hmem : ∀ x ∈ t, x = Sum.inr i ∨ x = Sum.inr (i + 1) := fun x hx => by
        simpa using hsub hx
      by_cases ha : (Sum.inr i : Fin 2 ⊕ ZMod p) ∈ t <;>
        by_cases hb : (Sum.inr (i + 1) : Fin 2 ⊕ ZMod p) ∈ t
      · refine ⟨i, Or.inr (Finset.Subset.antisymm hsub ?_)⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ha
        · exact Finset.mem_singleton.mp hx ▸ hb
      · refine ⟨i, Or.inl (Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr ha))⟩
        intro x hx
        rcases hmem x hx with rfl | rfl
        · exact Finset.mem_singleton_self _
        · exact absurd hx hb
      · refine ⟨i + 1, Or.inl (Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hb))⟩
        intro x hx
        rcases hmem x hx with rfl | rfl
        · exact absurd hx ha
        · exact Finset.mem_singleton_self _
      · obtain ⟨x, hx⟩ := hne
        rcases hmem x hx with rfl | rfl
        · exact absurd hx ha
        · exact absurd hx hb
    · rintro ⟨i, rfl | rfl⟩
      · refine ⟨Finset.singleton_nonempty _, by simp, by simp, i, ?_⟩
        intro x hx
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
        tauto
      · refine ⟨Finset.insert_nonempty _ _, by simp, by simp, i, ?_⟩
        intro x hx
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
        tauto
  refine ⟨K, fun t => Iff.rfl, hlink, fun hp => ⟨p, Sum.inr, hp, Sum.inr_injective, ?_⟩⟩
  ext t
  exact hlink t

/-! ### Circles and pairs of points -/

/-- A polygon with at least three corners is a circle. -/
theorem polygon_isCircle (n : ℕ) (hn : 3 ≤ n) : (polygon n).IsCircle :=
  isCircle_polygon hn

/-- The boundary of a triangle is a circle. -/
theorem triangle_boundary_isCircle : (skeleton (Fin 3) 1).IsCircle :=
  isCircle_of_faces_eq (x := 0) (y := 1) (z := 2) (by decide) (by decide) (by decide) (by
    ext t
    change t.Nonempty ∧ t.card ≤ 1 + 1 ↔ t.Nonempty ∧ t ⊆ {0, 1, 2} ∧ t.card ≤ 2
    revert t
    decide)

/-- An injective renaming of a circle is a circle. -/
theorem circle_renaming (L : PreAbstractSimplicialComplex V) (h : L.IsCircle) (f : V → W)
    (hf : Function.Injective f) : (L.map f).IsCircle :=
  h.map hf

/-- A circle has no triangle. -/
theorem circle_card_le_two (L : PreAbstractSimplicialComplex V) (h : L.IsCircle)
    (t : Finset V) (ht : t ∈ L.faces) : t.card ≤ 2 :=
  h.card_le_two ht

/-- A circle has finitely many faces. -/
theorem circle_finite (L : PreAbstractSimplicialComplex V) (h : L.IsCircle) : L.faces.Finite :=
  h.finite_faces

/-- A circle has at least three vertices. -/
theorem circle_three_vertices (L : PreAbstractSimplicialComplex V) (h : L.IsCircle) :
    ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ∈ L.vertices ∧ y ∈ L.vertices ∧ z ∈ L.vertices :=
  h.exists_three_vertices

/-- Each vertex of a circle has exactly two neighbours. -/
theorem circle_two_neighbours (L : PreAbstractSimplicialComplex V) (h : L.IsCircle) (v : V)
    (hv : v ∈ L.vertices) :
    ∃ a b : V, a ≠ b ∧ ∀ w : V, (w ≠ v ∧ {v, w} ∈ L.faces) ↔ (w = a ∨ w = b) :=
  h.exists_two_neighbours hv

/-- A circle is connected. -/
theorem circle_connected (L : PreAbstractSimplicialComplex V) (h : L.IsCircle) (S : Set V)
    (h0 : ∃ v ∈ L.vertices, v ∈ S) (hstep : ∀ a b : V, {a, b} ∈ L.faces → a ∈ S → b ∈ S)
    (v : V) (hv : v ∈ L.vertices) : v ∈ S :=
  h.mem_of_forall_edge S h0 hstep hv

/-- The complex without faces is not a circle. -/
theorem bot_not_isCircle : ¬ (⊥ : PreAbstractSimplicialComplex V).IsCircle := fun h => by
  obtain ⟨t, ht, -⟩ := h.exists_edge
  exact ht

/-- A segment, with its two end points, is not a circle. -/
theorem segment_not_isCircle : ¬ (skeleton (Fin 2) 1).IsCircle := fun h => by
  obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := h.exists_three_vertices
  revert x y z
  decide

/-- The full triangle is not a circle. -/
theorem full_triangle_not_isCircle : ¬ (skeleton (Fin 3) 2).IsCircle := fun h => by
  have := h.card_le_two (t := Finset.univ) ⟨Finset.univ_nonempty, by decide⟩
  revert this
  decide

/-- Two disjoint triangles do not form a circle. -/
theorem two_triangles_not_isCircle :
    ¬ ((polygon 3).map (Sum.inl : ZMod 3 → ZMod 3 ⊕ ZMod 3) ⊔
      (polygon 3).map (Sum.inr : ZMod 3 → ZMod 3 ⊕ ZMod 3)).IsCircle := fun h => by
  have hl : ∀ i : ZMod 3, ({Sum.inl i} : Finset (ZMod 3 ⊕ ZMod 3)) ∈
      ((polygon 3).map (Sum.inl : ZMod 3 → ZMod 3 ⊕ ZMod 3)).faces := fun i =>
    ⟨{i}, ⟨i, Or.inl rfl⟩, Finset.image_singleton _ _⟩
  have hr : ({Sum.inr 0} : Finset (ZMod 3 ⊕ ZMod 3)) ∈
      ((polygon 3).map (Sum.inr : ZMod 3 → ZMod 3 ⊕ ZMod 3)).faces :=
    ⟨{0}, ⟨0, Or.inl rfl⟩, Finset.image_singleton _ _⟩
  have key := h.mem_of_forall_edge (Set.range Sum.inl) ⟨Sum.inl 0, Or.inl (hl 0), 0, rfl⟩ ?_
    (v := Sum.inr 0) (Or.inr hr)
  · obtain ⟨i, hi⟩ := key
    exact Sum.inl_ne_inr hi
  · rintro a b (⟨e, -, he⟩ | ⟨e, -, he⟩) ⟨i, rfl⟩
    · replace he : e.image Sum.inl = {Sum.inl i, b} := he
      have hb : b ∈ e.image Sum.inl := by
        rw [he]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb
      exact ⟨j, rfl⟩
    · replace he : e.image Sum.inr = {Sum.inl i, b} := he
      have ha : Sum.inl i ∈ e.image (Sum.inr : ZMod 3 → ZMod 3 ⊕ ZMod 3) := by
        rw [he]
        exact Finset.mem_insert_self _ _
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp ha
      exact absurd hj Sum.inr_ne_inl

/-- Two points do not form a circle. -/
theorem two_points_not_isCircle (L : PreAbstractSimplicialComplex V) (h : L.IsTwoPoints) :
    ¬ L.IsCircle :=
  h.not_isCircle

omit [DecidableEq V] in
/-- Two points: two distinct vertices and no other face. -/
theorem two_points_iff (L : PreAbstractSimplicialComplex V) :
    L.IsTwoPoints ↔ ∃ a b : V, a ≠ b ∧ ∀ t : Finset V, t ∈ L.faces ↔ t = {a} ∨ t = {b} :=
  isTwoPoints_iff

/-- The vertices of a segment form two points. -/
theorem segment_vertices_isTwoPoints : (skeleton (Fin 2) 0).IsTwoPoints :=
  isTwoPoints_iff.mpr ⟨0, 1, by decide, by
    intro t
    change t.Nonempty ∧ t.card ≤ 0 + 1 ↔ _
    revert t
    decide⟩

/-- One point is not two points, and neither are three points or a segment. -/
theorem not_isTwoPoints :
    ¬ (skeleton (Fin 1) 0).IsTwoPoints ∧ ¬ (skeleton (Fin 3) 0).IsTwoPoints ∧
      ¬ (skeleton (Fin 2) 1).IsTwoPoints := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, b, hab, -⟩ := h
    exact hab (Subsingleton.elim a b)
  · obtain ⟨a, b, hab, h⟩ := isTwoPoints_iff.mp h
    have h' : ∀ t : Finset (Fin 3), t.Nonempty ∧ t.card ≤ 0 + 1 ↔ t = {a} ∨ t = {b} := h
    clear h
    revert a b
    decide
  · have := h.card_eq_one (t := Finset.univ) ⟨Finset.univ_nonempty, by decide⟩
    revert this
    decide

/-! ### Singular manifolds -/

/-- The boundary of the 4-simplex is a singular manifold. -/
theorem simplex_boundary_isSingularManifold : (skeleton (Fin 5) 3).IsSingularManifold :=
  isSingularManifold_skeleton (by decide)

/-- An injective renaming of a singular manifold is a singular manifold. -/
theorem singularManifold_renaming (K : PreAbstractSimplicialComplex V)
    (h : K.IsSingularManifold) (f : V → W) (hf : Function.Injective f) :
    (K.map f).IsSingularManifold :=
  h.map hf

/-- The union of two singular manifolds without a common edge is a singular manifold. -/
theorem singularManifold_union (K L : PreAbstractSimplicialComplex V)
    (hK : K.IsSingularManifold) (hL : L.IsSingularManifold)
    (h : ∀ s ∈ K.faces, s ∈ L.faces → s.card ≤ 1) : (K ⊔ L).IsSingularManifold :=
  hK.sup hL h

/-- Two boundaries of 4-simplices with one vertex in common: the first has the vertices
`0, …, 4` and the second the vertices `4, …, 8`. -/
def twoSpheres : PreAbstractSimplicialComplex (Fin 9) :=
  (skeleton (Fin 5) 3).map (Fin.castLE (by decide) : Fin 5 → Fin 9) ⊔
    (skeleton (Fin 5) 3).map (Fin.natAdd 4 : Fin 5 → Fin 9)

/-- The faces of the two spheres with a common vertex: the sets of one to four vertices that lie
among `0, …, 4` or among `4, …, 8`. -/
theorem mem_faces_twoSpheres (t : Finset (Fin 9)) :
    t ∈ twoSpheres.faces ↔
      t.Nonempty ∧ t.card ≤ 4 ∧ ((∀ x ∈ t, x ≤ 4) ∨ ∀ x ∈ t, 4 ≤ x) := by
  have h1 : ∀ x : Fin 9, x ∈ Set.range (Fin.castLE (by decide) : Fin 5 → Fin 9) ↔ x ≤ 4 := by
    decide
  have h2 : ∀ x : Fin 9, x ∈ Set.range (Fin.natAdd 4 : Fin 5 → Fin 9) ↔ 4 ≤ x := by decide
  change t ∈ ((skeleton (Fin 5) 3).map (Fin.castLE (by decide) : Fin 5 → Fin 9)).faces ∨
    t ∈ ((skeleton (Fin 5) 3).map (Fin.natAdd 4 : Fin 5 → Fin 9)).faces ↔ _
  rw [mem_faces_map_skeleton (Fin.castLE_injective _),
    mem_faces_map_skeleton (Fin.natAdd_injective 5 4)]
  simp only [h1, h2]
  tauto

/-- Two 3-spheres with one vertex in common form a singular manifold: the common vertex `4` is
a singular point. -/
theorem two_spheres_at_vertex_isSingularManifold : twoSpheres.IsSingularManifold := by
  refine ((isSingularManifold_skeleton (by decide)).map (Fin.castLE_injective _)).sup
    ((isSingularManifold_skeleton (by decide)).map (Fin.natAdd_injective 5 4)) ?_
  intro s hs1 hs2
  rw [mem_faces_map_skeleton (Fin.castLE_injective _)] at hs1
  rw [mem_faces_map_skeleton (Fin.natAdd_injective 5 4)] at hs2
  have h1 : ∀ x : Fin 9, x ∈ Set.range (Fin.castLE (by decide) : Fin 5 → Fin 9) → x ≤ 4 := by
    decide
  have h2 : ∀ x : Fin 9, x ∈ Set.range (Fin.natAdd 4 : Fin 5 → Fin 9) → 4 ≤ x := by decide
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  have ha4 : a = 4 := le_antisymm (h1 a (hs1.2.2 a ha)) (h2 a (hs2.2.2 a ha))
  have hb4 : b = 4 := le_antisymm (h1 b (hs1.2.2 b hb)) (h2 b (hs2.2.2 b hb))
  rw [ha4, hb4]

/-- A singular 3-manifold with an edge whose link is a square: the join of the boundaries of the
triangles `{0, 1, 2}` and `{3, 4, 5}`, a triangulated 3-sphere with nine tetrahedra.  Its faces
are the nonempty sets that contain neither triangle, and the link of the edge `{0, 3}` is the
square with corners `1, 4, 2, 5`. -/
theorem join_of_triangles_isSingularManifold :
    ∃ K : PreAbstractSimplicialComplex (Fin 6),
      (∀ t, t ∈ K.faces ↔ t.Nonempty ∧ ¬ {0, 1, 2} ⊆ t ∧ ¬ {3, 4, 5} ⊆ t) ∧
      K.IsSingularManifold ∧
      ∀ t, t ∈ (K.link {0, 3}).faces ↔
        t = {1} ∨ t = {4} ∨ t = {2} ∨ t = {5} ∨ t = {1, 4} ∨ t = {4, 2} ∨ t = {2, 5} ∨
          t = {5, 1} := by
  have hfaces : ∀ t : Finset (Fin 6),
      t ∈ (((skeleton (Fin 5) 3).map Fin.castSucc).stellarSubdivisionB {0, 1, 2} 5).faces ↔
        t.Nonempty ∧ ¬ {0, 1, 2} ⊆ t ∧ ¬ {3, 4, 5} ⊆ t := by
    intro t
    change (t ∈ ((skeleton (Fin 5) 3).map Fin.castSucc).faces ∧ _) ∨
      (_ ∧ _ ∧ _ ∈ ((skeleton (Fin 5) 3).map Fin.castSucc).faces) ↔ _
    rw [mem_faces_map_castSucc_skeleton, mem_faces_map_castSucc_skeleton]
    revert t
    decide
  have hsphere : ((skeleton (Fin 5) 3).map Fin.castSucc).IsSingularManifold :=
    (isSingularManifold_skeleton (by decide)).map (Fin.castSucc_injective 5)
  have h5 : (5 : Fin 6) ∉ ((skeleton (Fin 5) 3).map Fin.castSucc).vertices := fun h =>
    (mem_faces_map_castSucc_skeleton.mp h).2.2 (Finset.mem_singleton_self _)
  refine ⟨_, hfaces, hsphere.stellarSubdivisionB
    (mem_faces_map_castSucc_skeleton.mpr (by decide)) h5, fun t => ?_⟩
  rw [mem_faces_link, hfaces]
  revert t
  decide

/-- In a singular manifold each triangle lies in exactly two tetrahedra. -/
theorem triangle_in_two_tetrahedra (K : PreAbstractSimplicialComplex V)
    (h : K.IsSingularManifold) (s : Finset V) (hs : s ∈ K.faces) (h3 : s.card = 3) :
    {t | t ∈ K.faces ∧ s ⊆ t ∧ t.card = 4}.ncard = 2 :=
  h.ncard_tetrahedra hs h3

/-- In a singular manifold each edge lies in a tetrahedron. -/
theorem edge_in_tetrahedron (K : PreAbstractSimplicialComplex V) (h : K.IsSingularManifold)
    (s : Finset V) (hs : s ∈ K.faces) (h2 : s.card = 2) :
    ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4 :=
  h.exists_tetrahedron hs h2

/-- In a singular manifold each edge lies in at least three triangles. -/
theorem edge_in_three_triangles (K : PreAbstractSimplicialComplex V)
    (h : K.IsSingularManifold) (s : Finset V) (hs : s ∈ K.faces) (h2 : s.card = 2) :
    ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ (x ∉ s ∧ insert x s ∈ K.faces) ∧
      (y ∉ s ∧ insert y s ∈ K.faces) ∧ (z ∉ s ∧ insert z s ∈ K.faces) :=
  h.exists_three_triangles hs h2

/-- In a singular manifold the link of a vertex is a closed surface: in it the link of a vertex
is a circle and the link of an edge consists of two points. -/
theorem vertex_link_surface (K : PreAbstractSimplicialComplex V) (h : K.IsSingularManifold)
    (v : V) (e : Finset V) (he : e ∈ (K.link {v}).faces) :
    (e.card = 1 → ((K.link {v}).link e).IsCircle) ∧
      (e.card = 2 → ((K.link {v}).link e).IsTwoPoints) :=
  h.link_vertex he

/-- The full tetrahedron is not a singular manifold. -/
theorem full_tetrahedron_not_isSingularManifold : ¬ (skeleton (Fin 4) 3).IsSingularManifold :=
  not_isSingularManifold_skeleton_of_card_eq_four (by decide)

/-- The boundary of a tetrahedron, a 2-sphere, is not a singular manifold. -/
theorem tetrahedron_boundary_not_isSingularManifold :
    ¬ (skeleton (Fin 4) 2).IsSingularManifold :=
  not_isSingularManifold_of_card_le_three ⟨{0, 1}, ⟨by decide, by decide⟩, by decide⟩
    fun _ hs => hs.2

/-- A complex of dimension at most two with an edge is not a singular manifold. -/
theorem dimension_two_not_isSingularManifold (K : PreAbstractSimplicialComplex V)
    (hedge : ∃ s ∈ K.faces, s.card = 2) (h3 : ∀ s ∈ K.faces, s.card ≤ 3) :
    ¬ K.IsSingularManifold :=
  not_isSingularManifold_of_card_le_three hedge h3

/-- The full 4-simplex is not a singular manifold. -/
theorem full_simplex_not_isSingularManifold :
    ¬ (⊤ : PreAbstractSimplicialComplex (Fin 5)).IsSingularManifold :=
  not_isSingularManifold_of_four_lt_card (s := Finset.univ) Finset.univ_nonempty (by decide)

/-- Two 3-spheres with an edge in common, the nonempty sets of at most four vertices among
`0, 1, 2, 3, 4` or among `0, 1, 5, 6, 7`, are not a singular manifold, although every triangle
lies on two tetrahedra: the link of the common edge `{0, 1}` consists of two circles. -/
theorem two_spheres_at_edge_not_isSingularManifold :
    ∃ K : PreAbstractSimplicialComplex (Fin 8),
      (∀ t : Finset (Fin 8), t ∈ K.faces ↔
        t.Nonempty ∧ t.card ≤ 4 ∧ (t ⊆ {0, 1, 2, 3, 4} ∨ t ⊆ {0, 1, 5, 6, 7})) ∧
      ¬ K.IsSingularManifold := by
  let K : PreAbstractSimplicialComplex (Fin 8) :=
    { faces := {t | t.Nonempty ∧ t.card ≤ 4 ∧ (t ⊆ {0, 1, 2, 3, 4} ∨ t ⊆ {0, 1, 5, 6, 7})}
      isRelLowerSet_faces := by
        intro t ht
        exact ⟨ht.1, fun u hut hu => ⟨hu, (Finset.card_le_card hut).trans ht.2.1,
          ht.2.2.imp (Finset.Subset.trans hut) (Finset.Subset.trans hut)⟩⟩ }
  have hK : ∀ t : Finset (Fin 8), t ∈ K.faces ↔
      t.Nonempty ∧ t.card ≤ 4 ∧ (t ⊆ {0, 1, 2, 3, 4} ∨ t ⊆ {0, 1, 5, 6, 7}) := fun t => Iff.rfl
  refine ⟨K, hK, fun h => ?_⟩
  have hlink : ∀ t : Finset (Fin 8), t ∈ (K.link {0, 1}).faces ↔ t.Nonempty ∧ Disjoint t {0, 1} ∧
      (t ∪ {0, 1}).card ≤ 4 ∧
      (t ∪ {0, 1} ⊆ {0, 1, 2, 3, 4} ∨ t ∪ {0, 1} ⊆ {0, 1, 5, 6, 7}) := fun t => by
    change t.Nonempty ∧ Disjoint t {0, 1} ∧ t ∪ {0, 1} ∈ K.faces ↔ _
    rw [hK]
    exact ⟨fun ⟨a, b, _, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ =>
      ⟨a, b, a.mono Finset.subset_union_left, c⟩⟩
  have hedge : ({0, 1} : Finset (Fin 8)) ∈ K.faces := (hK _).2 (by decide)
  have hcircle : (K.link {0, 1}).IsCircle := h.2.2.1 _ hedge (by decide)
  have key := hcircle.mem_of_forall_edge {x | x = 2 ∨ x = 3 ∨ x = 4}
    ⟨2, (hlink {2}).2 (by decide), Or.inl rfl⟩ ?_ (v := 5) ((hlink {5}).2 (by decide))
  · revert key
    decide
  · intro a b hab
    rw [hlink] at hab
    revert a b
    decide

/-- An infinite set of points is not a singular manifold. -/
theorem infinite_not_isSingularManifold : ¬ (skeleton ℕ 0).IsSingularManifold := by
  refine not_isSingularManifold_of_infinite fun hfin => ?_
  have hsub : Set.range (fun n : ℕ => ({n} : Finset ℕ)) ⊆ (skeleton ℕ 0).faces := by
    rintro _ ⟨n, rfl⟩
    exact ⟨Finset.singleton_nonempty n, by simp⟩
  exact Set.infinite_range_of_injective Finset.singleton_injective (hfin.subset hsub)

/-- A finite set of points is a singular manifold: the definition constrains edges and
triangles only. -/
theorem finite_points_isSingularManifold : (skeleton (Fin 7) 0).IsSingularManifold :=
  isSingularManifold_skeleton_zero

/-! ### The Euler number -/

/-- The Euler number of a complex with finitely many faces: the number of its faces with an odd
number of vertices, which have even dimension, minus the number of its faces with an even
number of vertices. -/
noncomputable def eulerNumber (K : PreAbstractSimplicialComplex V) : ℤ :=
  ∑ᶠ s ∈ K.faces, (-1 : ℤ) ^ (s.card + 1)

/-- In a singular manifold there are twice as many triangles as tetrahedra. -/
theorem triangles_twice_tetrahedra (K : PreAbstractSimplicialComplex V)
    (h : K.IsSingularManifold) :
    {s | s ∈ K.faces ∧ s.card = 3}.ncard = 2 * {s | s ∈ K.faces ∧ s.card = 4}.ncard :=
  h.ncard_triangles

/-- The Euler number of a singular manifold and those of the links of its vertices: twice the
Euler number of the complex plus the Euler numbers of the vertex links is twice the number of
vertices, that is, `χ(K)` is the sum of `1 - χ(link v) / 2` over the vertices `v`. -/
theorem euler_number_vertex_links (K : PreAbstractSimplicialComplex V)
    (h : K.IsSingularManifold) :
    2 * eulerNumber K + ∑ᶠ v ∈ K.vertices, eulerNumber (K.link {v}) =
      2 * (K.vertices.ncard : ℤ) :=
  h.two_mul_euler_add_sum_link

/-- A singular manifold in which the link of every vertex has Euler number two, as a 2-sphere
has, has Euler number zero. -/
theorem euler_number_eq_zero (K : PreAbstractSimplicialComplex V) (h : K.IsSingularManifold)
    (hv : ∀ v ∈ K.vertices, eulerNumber (K.link {v}) = 2) : eulerNumber K = 0 :=
  h.euler_eq_zero hv

/-- The boundary of the 4-simplex has Euler number zero, and the link of each of its vertices,
the boundary of a tetrahedron, has Euler number two. -/
theorem simplex_boundary_euler_number :
    eulerNumber (skeleton (Fin 5) 3) = 0 ∧
      ∀ v : Fin 5, eulerNumber ((skeleton (Fin 5) 3).link {v}) = 2 := by
  refine ⟨?_, fun v => ?_⟩
  · rw [eulerNumber, finsum_faces_eq_sum _ (fun t => t.Nonempty ∧ t.card ≤ 3 + 1) fun t => Iff.rfl]
    decide
  · rw [eulerNumber, finsum_faces_eq_sum _ (fun t => t.Nonempty ∧ v ∉ t ∧ t.card ≤ 3)
      (link_vertex_simplex_boundary v)]
    revert v
    decide

/-- Seven points without edges have Euler number seven, and the links of their vertices are
empty. -/
theorem finite_points_euler_number :
    eulerNumber (skeleton (Fin 7) 0) = 7 ∧ ∀ v : Fin 7, (skeleton (Fin 7) 0).link {v} = ⊥ := by
  refine ⟨?_, fun v => ?_⟩
  · rw [eulerNumber, finsum_faces_eq_sum _ (fun t => t.Nonempty ∧ t.card ≤ 0 + 1) fun t => Iff.rfl]
    decide
  · ext t
    change t ∈ ((skeleton (Fin 7) 0).link {v}).faces ↔ False
    rw [mem_faces_link_skeleton, Finset.card_singleton]
    refine iff_false_intro fun h => ?_
    have := h.1.card_pos
    omega

/-- Two 3-spheres with one vertex in common have Euler number `-1`: the link of the common
vertex consists of two 2-spheres and has Euler number four. -/
theorem two_spheres_at_vertex_euler_number :
    eulerNumber twoSpheres = -1 ∧ eulerNumber (twoSpheres.link {4}) = 4 := by
  constructor
  · rw [eulerNumber, finsum_faces_eq_sum _ _ mem_faces_twoSpheres]
    decide
  · rw [eulerNumber, finsum_faces_eq_sum _
      (fun t => (t.Nonempty ∧ t.card ≤ 4 ∧ ((∀ x ∈ t, x ≤ 4) ∨ ∀ x ∈ t, 4 ≤ x)) ∧ 4 ∉ t ∧
        ((insert 4 t).Nonempty ∧ (insert 4 t).card ≤ 4 ∧
          ((∀ x ∈ insert 4 t, x ≤ 4) ∨ ∀ x ∈ insert 4 t, 4 ≤ x)))
      fun t => by rw [mem_faces_link_singleton, mem_faces_twoSpheres, mem_faces_twoSpheres]]
    decide

/-- Euler number zero does not single out the closed manifolds among the singular manifolds of
the definition: two 3-spheres with a common vertex together with one more point form a singular
manifold of Euler number zero, in which the link of the common vertex has Euler number four. -/
theorem exists_euler_number_zero_singular_vertex :
    ∃ K : PreAbstractSimplicialComplex (Fin 10), K.IsSingularManifold ∧ eulerNumber K = 0 ∧
      ∃ v ∈ K.vertices, eulerNumber (K.link {v}) = 4 := by
  let A : PreAbstractSimplicialComplex (Fin 10) := twoSpheres.map Fin.castSucc
  let B : PreAbstractSimplicialComplex (Fin 10) :=
    (skeleton (Fin 1) 0).map (fun _ => Fin.last 9)
  have hA : A.IsSingularManifold :=
    two_spheres_at_vertex_isSingularManifold.map (Fin.castSucc_injective 9)
  have hinj : Function.Injective (fun _ : Fin 1 => Fin.last 9) :=
    fun a b _ => Subsingleton.elim a b
  have hB : B.IsSingularManifold := isSingularManifold_skeleton_zero.map hinj
  have hBfaces : ∀ t, t ∈ B.faces ↔ t = {Fin.last 9} := by
    intro t
    rw [mem_faces_map_skeleton hinj]
    constructor
    · rintro ⟨hne, -, hr⟩
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun x hx => ?_⟩
      · obtain ⟨x, hx⟩ := hne
        obtain ⟨y, rfl⟩ := hr x hx
        exact hx
      · obtain ⟨y, rfl⟩ := hr x hx
        rfl
    · rintro rfl
      exact ⟨Finset.singleton_nonempty _, by simp,
        fun x hx => ⟨0, (Finset.mem_singleton.mp hx).symm⟩⟩
  have hAlast : ∀ t ∈ A.faces, Fin.last 9 ∉ t := by
    rintro t ⟨u, -, rfl⟩ h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    exact Fin.castSucc_ne_last i hi
  have hdisj : ∀ t ∈ A.faces, t ∉ B.faces := by
    intro t ht htB
    rw [hBfaces] at htB
    exact hAlast t ht (htB ▸ Finset.mem_singleton_self _)
  refine ⟨A ⊔ B, hA.sup hB fun s hs hs' => absurd hs' (hdisj s hs), ?_, Fin.castSucc 4, ?_, ?_⟩
  · have hinf : (A ⊓ B).faces = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht => hdisj t ht.1 ht.2
    have key := finsum_faces_sup_add_inf A B hA.1 hB.1
    rw [hinf, finsum_mem_empty, add_zero, finsum_faces_map _ (Fin.castSucc_injective 9),
      finsum_faces_map _ hinj,
      finsum_faces_eq_sum (skeleton (Fin 1) 0) (fun t => t.Nonempty ∧ t.card ≤ 0 + 1)
        fun t => Iff.rfl] at key
    have h1 := two_spheres_at_vertex_euler_number.1
    rw [eulerNumber] at h1 ⊢
    rw [key, h1]
    decide
  · refine Or.inl ⟨{4}, ?_, rfl⟩
    rw [mem_faces_twoSpheres]
    decide
  · have hnot : ({Fin.castSucc 4} : Finset (Fin 10)) ∉ B.faces := by
      rw [hBfaces]
      decide
    have hlink : (A ⊔ B).link {Fin.castSucc 4} = (twoSpheres.link {4}).map Fin.castSucc := by
      rw [link_sup_of_not_mem (Finset.singleton_nonempty _) hnot,
        ← link_map twoSpheres (Fin.castSucc_injective 9), Finset.image_singleton]
    rw [hlink, eulerNumber, finsum_faces_map _ (Fin.castSucc_injective 9)]
    exact two_spheres_at_vertex_euler_number.2

/-- In a singular manifold a connected link of a vertex, a connected closed surface, has Euler
number at most two: here connected means that any two vertices of the link are joined by a
chain of edges of the link. -/
theorem euler_number_link_le_two (K : PreAbstractSimplicialComplex V) (h : K.IsSingularManifold)
    (v : V) (hconn : ∀ a b, a ∈ (K.link {v}).vertices → b ∈ (K.link {v}).vertices →
      Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ (K.link {v}).faces) a b) :
    eulerNumber (K.link {v}) ≤ 2 :=
  h.finsum_faces_link_le_two v hconn

/-- The criterion of the source for singular manifolds whose vertex links are connected: the
Euler number is not negative, and it is zero if and only if the link of every vertex has Euler
number two, as a 2-sphere has. -/
theorem euler_number_eq_zero_iff (K : PreAbstractSimplicialComplex V) (h : K.IsSingularManifold)
    (hconn : ∀ v ∈ K.vertices, ∀ a b, a ∈ (K.link {v}).vertices → b ∈ (K.link {v}).vertices →
      Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ (K.link {v}).faces) a b) :
    0 ≤ eulerNumber K ∧ (eulerNumber K = 0 ↔ ∀ v ∈ K.vertices, eulerNumber (K.link {v}) = 2) :=
  h.euler_nonneg_and_eq_zero_iff hconn

/-- In the boundary of the 4-simplex the link of every vertex is connected: any two of its
vertices span an edge of it. -/
theorem simplex_boundary_link_connected (v a b : Fin 5)
    (ha : a ∈ ((skeleton (Fin 5) 3).link {v}).vertices)
    (hb : b ∈ ((skeleton (Fin 5) 3).link {v}).vertices) :
    Relation.ReflTransGen
      (fun x y => ({x, y} : Finset (Fin 5)) ∈ ((skeleton (Fin 5) 3).link {v}).faces) a b := by
  refine Relation.ReflTransGen.single ?_
  have ha' := (link_vertex_simplex_boundary v {a}).1 ha
  have hb' := (link_vertex_simplex_boundary v {b}).1 hb
  rw [link_vertex_simplex_boundary]
  refine ⟨Finset.insert_nonempty _ _, ?_, (Finset.card_insert_le _ _).trans (by simp)⟩
  rw [Finset.mem_insert, Finset.mem_singleton]
  rintro (rfl | rfl)
  · exact ha'.2.1 (Finset.mem_singleton_self _)
  · exact hb'.2.1 (Finset.mem_singleton_self _)

/-- In two 3-spheres with a common vertex the link of that vertex is not connected: it has Euler
number four, and a connected vertex link has Euler number at most two. -/
theorem two_spheres_link_not_connected :
    ¬ ∀ a b, a ∈ (twoSpheres.link {4}).vertices → b ∈ (twoSpheres.link {4}).vertices →
      Relation.ReflTransGen
        (fun x y => ({x, y} : Finset (Fin 9)) ∈ (twoSpheres.link {4}).faces) a b := by
  intro hconn
  have h1 := euler_number_link_le_two twoSpheres two_spheres_at_vertex_isSingularManifold 4 hconn
  rw [two_spheres_at_vertex_euler_number.2] at h1
  omega

/-! ### Gluing tetrahedra -/

/-- A complex is glued from tetrahedra along their triangles if no face has more than four
vertices, every face lies on a tetrahedron, every triangle lies on exactly two tetrahedra, and
any two tetrahedra round a vertex or round an edge are joined by a chain of tetrahedra round it
in which consecutive ones share a triangle: a complex made from a disjoint union of tetrahedra
by identifying their triangles in pairs has these properties, the tetrahedra round a vertex or
an edge being those that the identifications bring together there. -/
def IsGluedFromTetrahedra (K : PreAbstractSimplicialComplex V) : Prop :=
  (∀ s ∈ K.faces, s.card ≤ 4) ∧ (∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 4 ∧ s ⊆ t) ∧
    (∀ s ∈ K.faces, s.card = 3 → {t | t ∈ K.faces ∧ s ⊆ t ∧ t.card = 4}.ncard = 2) ∧
    ∀ s ∈ K.faces, s.card ≤ 2 → ∀ t t', t ∈ K.faces → t' ∈ K.faces → t.card = 4 →
      t'.card = 4 → s ⊆ t → s ⊆ t' →
      Relation.ReflTransGen (fun a b => a ∈ K.faces ∧ b ∈ K.faces ∧ a.card = 4 ∧ b.card = 4 ∧
        s ⊆ a ∧ s ⊆ b ∧ (a ∩ b).card = 3) t t'

/-- The remark of the source on gluing, for finite complexes: the complexes glued from tetrahedra
along their triangles are exactly the singular manifolds in which the link of every vertex is
non-empty and connected, that is, any two vertices of the link are joined by a chain of edges of
the link. -/
theorem isGluedFromTetrahedra_iff (K : PreAbstractSimplicialComplex V) (hfin : K.faces.Finite) :
    IsGluedFromTetrahedra K ↔
      K.IsSingularManifold ∧ ∀ v ∈ K.vertices, (K.link {v}).faces.Nonempty ∧
        ∀ a b, a ∈ (K.link {v}).vertices → b ∈ (K.link {v}).vertices →
          Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ (K.link {v}).faces) a b :=
  glued_iff_isSingularManifold_and_link hfin

/-- In the boundary of the 4-simplex any two distinct tetrahedra share a triangle. -/
theorem simplex_boundary_tetrahedra_share_triangle (t t' : Finset (Fin 5)) (ht : t.card = 4)
    (ht' : t'.card = 4) (hne : t ≠ t') : (t ∩ t').card = 3 := by
  have h1 := Finset.card_union_add_card_inter t t'
  have h2 : (t ∪ t').card ≤ 5 := (Finset.card_le_univ _).trans (by simp)
  have h3 : (t ∩ t').card ≠ 4 := fun h => by
    have h4 : t ∩ t' = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h5 : t ∩ t' = t' := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (h4.symm.trans h5)
  have h6 := Finset.card_le_card (Finset.inter_subset_left : t ∩ t' ⊆ t)
  omega

/-- The boundary of the 4-simplex is glued from its five tetrahedra. -/
theorem simplex_boundary_isGluedFromTetrahedra : IsGluedFromTetrahedra (skeleton (Fin 5) 3) := by
  have h1 : ∀ v : Fin 5, ({v + 1} : Finset (Fin 5)).Nonempty ∧ v ∉ ({v + 1} : Finset (Fin 5)) ∧
      ({v + 1} : Finset (Fin 5)).card ≤ 3 := by
    decide
  exact (isGluedFromTetrahedra_iff _ (Set.toFinite _)).2
    ⟨simplex_boundary_isSingularManifold, fun v _ =>
      ⟨⟨{v + 1}, (link_vertex_simplex_boundary v _).2 (h1 v)⟩, fun a b ha hb =>
        simplex_boundary_link_connected v a b ha hb⟩⟩

/-- A finite set of points is a singular manifold that is not glued from tetrahedra: a point
lies on no tetrahedron. -/
theorem finite_points_not_isGluedFromTetrahedra : ¬ IsGluedFromTetrahedra (skeleton (Fin 7) 0) := by
  intro h
  obtain ⟨t, ht, ht4, -⟩ := h.2.1 {0} ⟨Finset.singleton_nonempty 0, by simp⟩
  have := ht.2
  omega

/-- Round the common vertex `4` of the two 3-spheres, no chain of tetrahedra in which consecutive
ones share a triangle joins a tetrahedron of the first sphere to a tetrahedron of the second. -/
theorem two_spheres_no_chain :
    ¬ Relation.ReflTransGen (fun a b : Finset (Fin 9) => a ∈ twoSpheres.faces ∧
      b ∈ twoSpheres.faces ∧ a.card = 4 ∧ b.card = 4 ∧ {4} ⊆ a ∧ {4} ⊆ b ∧ (a ∩ b).card = 3)
      {0, 1, 2, 4} {4, 5, 6, 7} := by
  have key : ∀ {r : Finset (Fin 9) → Finset (Fin 9) → Prop},
      (∀ a b, r a b → b ∈ twoSpheres.faces ∧ (a ∩ b).card = 3) → ∀ b,
      Relation.ReflTransGen r {0, 1, 2, 4} b → ∀ x ∈ b, x ≤ 4 := by
    intro r hr b hb
    induction hb with
    | refl => decide
    | @tail b c _ hbc ih =>
      obtain ⟨hc, h3⟩ := hr b c hbc
      rcases ((mem_faces_twoSpheres c).1 hc).2.2 with h4 | h4
      · exact h4
      · exfalso
        have hsub : b ∩ c ⊆ {4} := by
          intro x hx
          rw [Finset.mem_inter] at hx
          exact Finset.mem_singleton.2 (le_antisymm (ih x hx.1) (h4 x hx.2))
        have h5 := Finset.card_le_card hsub
        rw [h3, Finset.card_singleton] at h5
        omega
  intro h
  exact absurd (key (fun a b h => ⟨h.2.1, h.2.2.2.2.2.2⟩) _ h 5 (by decide)) (by decide)

/-- Two 3-spheres with one vertex in common are a singular manifold that is not glued from
tetrahedra: the tetrahedra round the common vertex fall into two families. -/
theorem two_spheres_not_isGluedFromTetrahedra : ¬ IsGluedFromTetrahedra twoSpheres := by
  intro h
  have hmem : ∀ t : Finset (Fin 9),
      t.Nonempty ∧ t.card ≤ 4 ∧ ((∀ x ∈ t, x ≤ 4) ∨ ∀ x ∈ t, 4 ≤ x) → t ∈ twoSpheres.faces :=
    fun t => (mem_faces_twoSpheres t).2
  exact two_spheres_no_chain (h.2.2.2 {4} (hmem _ (by decide)) (by decide) {0, 1, 2, 4}
    {4, 5, 6, 7} (hmem _ (by decide)) (hmem _ (by decide)) (by decide) (by decide) (by decide)
    (by decide))

/-! ### Orientations -/

/-- The standard orientation of the boundary of the 4-simplex is an orientation. -/
theorem simplex_boundary_isOrientation :
    (skeleton (Fin 5) 3).IsOrientation (simplexBoundaryOrientation 4) :=
  isOrientation_skeleton

/-- The boundary of the simplex `(01234)` is `(1234) - (0234) + (0134) - (0124) + (0123)`: the
increasing ordering of the tetrahedron opposite to the vertex `m` is positive exactly when `m`
is even. -/
theorem simplex_boundary_signs (m : Fin 5) :
    m.succAbove ∈ simplexBoundaryOrientation 4 ↔ Even (m : ℕ) :=
  succAbove_mem_simplexBoundaryOrientation m

/-- The five increasing tetrahedra of the boundary of `(01234)` with their signs. -/
theorem simplex_boundary_signs_explicit :
    ![1, 2, 3, 4] ∈ simplexBoundaryOrientation 4 ∧ ![0, 2, 3, 4] ∉ simplexBoundaryOrientation 4 ∧
      ![0, 1, 3, 4] ∈ simplexBoundaryOrientation 4 ∧
      ![0, 1, 2, 4] ∉ simplexBoundaryOrientation 4 ∧
      ![0, 1, 2, 3] ∈ simplexBoundaryOrientation 4 := by
  have h : ∀ m : Fin 5, (m.succAbove : Fin 4 → Fin 5) = ![m.succAbove 0, m.succAbove 1,
      m.succAbove 2, m.succAbove 3] := fun m => by
    funext i
    fin_cases i <;> rfl
  have h0 := succAbove_mem_simplexBoundaryOrientation (0 : Fin 5)
  have h1 := succAbove_mem_simplexBoundaryOrientation (1 : Fin 5)
  have h2 := succAbove_mem_simplexBoundaryOrientation (2 : Fin 5)
  have h3 := succAbove_mem_simplexBoundaryOrientation (3 : Fin 5)
  have h4 := succAbove_mem_simplexBoundaryOrientation (4 : Fin 5)
  rw [h] at h0 h1 h2 h3 h4
  exact ⟨h0.mpr (by decide), fun h' => absurd (h1.mp h') (by decide), h2.mpr (by decide),
    fun h' => absurd (h3.mp h') (by decide), h4.mpr (by decide)⟩

/-- The boundary of the 4-simplex has exactly two orientations: the standard one and its
opposite. -/
theorem simplex_boundary_two_orientations (Q : Set (Fin 4 → Fin 5))
    (h : (skeleton (Fin 5) 3).IsOrientation Q) :
    Q = simplexBoundaryOrientation 4 ∨
      Q = {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} :=
  eq_or_eq_of_isOrientation_skeleton h

/-- The opposite of an orientation is an orientation. -/
theorem opposite_isOrientation (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
    (h : K.IsOrientation P) :
    K.IsOrientation {v | Function.Injective v ∧ Finset.univ.image v ∈ K.faces ∧ v ∉ P} :=
  h.opposite

/-- The positive orderings of a tetrahedron form one class under even permutations. -/
theorem positive_orderings_class (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
    (h : K.IsOrientation P) (v : Fin 4 → V) (hv : Function.Injective v)
    (hf : Finset.univ.image v ∈ K.faces) :
    ∃ ε : ℤˣ, ∀ π : Perm (Fin 4), v ∘ π ∈ P ↔ Perm.sign π = ε :=
  h.exists_sign hv hf

/-- Exchanging two vertices of an ordered tetrahedron changes its sign. -/
theorem swap_changes_sign (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
    (h : K.IsOrientation P) (v : Fin 4 → V) (hv : Function.Injective v)
    (hf : Finset.univ.image v ∈ K.faces) (i j : Fin 4) (hij : i ≠ j) :
    v ∘ swap i j ∈ P ↔ v ∉ P :=
  h.comp_swap_mem_iff hv hf hij

/-- Two tetrahedra with a common triangle induce opposite orientations on it: orderings that
differ in one entry only, at any position, have opposite signs. -/
theorem adjacent_tetrahedra_opposite (K : PreAbstractSimplicialComplex V)
    (P : Set (Fin 4 → V)) (h : K.IsOrientation P) (v w : Fin 4 → V)
    (hv : Function.Injective v) (hvf : Finset.univ.image v ∈ K.faces)
    (hw : Function.Injective w) (hwf : Finset.univ.image w ∈ K.faces) (i : Fin 4)
    (hi : v i ≠ w i) (hoff : ∀ j : Fin 4, j ≠ i → v j = w j) : v ∈ P ↔ w ∉ P :=
  h.mem_iff_notMem_of_eq_off hv hvf hw hwf i hi hoff

/-- An orientation leaves room for at most two tetrahedra at a triangle: three orderings of
tetrahedra that agree off the first entry cannot have three different first entries.  That a
triangle of a singular manifold lies on exactly two tetrahedra is `triangle_in_two_tetrahedra`. -/
theorem at_most_two_tetrahedra_at_triangle (K : PreAbstractSimplicialComplex V)
    (P : Set (Fin 4 → V)) (h : K.IsOrientation P) (u v w : Fin 4 → V)
    (hu : Function.Injective u) (huf : Finset.univ.image u ∈ K.faces)
    (hv : Function.Injective v) (hvf : Finset.univ.image v ∈ K.faces)
    (hw : Function.Injective w) (hwf : Finset.univ.image w ∈ K.faces)
    (huv : ∀ j : Fin 4, j ≠ 0 → u j = v j) (hvw : ∀ j : Fin 4, j ≠ 0 → v j = w j) :
    u 0 = v 0 ∨ v 0 = w 0 ∨ u 0 = w 0 := by
  by_contra hne
  simp only [not_or] at hne
  have a := h.2.2.1 u v hu huf hv hvf hne.1 huv
  have b := h.2.2.1 v w hv hvf hw hwf hne.2.1 hvw
  have c := h.2.2.1 u w hu huf hw hwf hne.2.2 fun j hj => (huv j hj).trans (hvw j hj)
  tauto

/-- The empty set of orderings is an orientation exactly of the finite complexes of dimension
at most two. -/
theorem empty_isOrientation_iff (K : PreAbstractSimplicialComplex V) :
    K.IsOrientation (∅ : Set (Fin 4 → V)) ↔ K.faces.Finite ∧ ∀ s ∈ K.faces, s.card < 4 :=
  isOrientation_empty_iff

/-- The empty set of orderings is not an orientation of the boundary of the 4-simplex. -/
theorem empty_not_isOrientation_simplex_boundary :
    ¬ (skeleton (Fin 5) 3).IsOrientation (∅ : Set (Fin 4 → Fin 5)) := fun h =>
  absurd ((isOrientation_empty_iff.mp h).2 {0, 1, 2, 3} ⟨by decide, by decide⟩) (by decide)

/-- The set of all orderings of all tetrahedra is not an orientation. -/
theorem all_orderings_not_isOrientation (K : PreAbstractSimplicialComplex V)
    (hK : ∃ s ∈ K.faces, s.card = 4) :
    ¬ K.IsOrientation {v | Function.Injective v ∧ Finset.univ.image v ∈ K.faces} :=
  not_isOrientation_setOf_injective hK

/-- In an oriented singular manifold every triangle lies on exactly two tetrahedra and gets the
sign `+` from one and `-` from the other: exactly one opposite vertex in front of the triangle
gives a positive ordering, and exactly one a negative one. -/
theorem triangle_signs_occur_once (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
    (hK : K.IsSingularManifold) (h : K.IsOrientation P) (t : Fin 3 → V)
    (ht : Function.Injective t) (htf : Finset.univ.image t ∈ K.faces) :
    (∃! a, Function.Injective (Fin.cons a t : Fin 4 → V) ∧
      Finset.univ.image (Fin.cons a t : Fin 4 → V) ∈ K.faces ∧ Fin.cons a t ∈ P) ∧
    ∃! a, Function.Injective (Fin.cons a t : Fin 4 → V) ∧
      Finset.univ.image (Fin.cons a t : Fin 4 → V) ∈ K.faces ∧ Fin.cons a t ∉ P := by
  obtain ⟨a, b, hab, hl⟩ := hK.2.2.2 _ htf (by simp [Finset.card_image_of_injective _ ht])
  have hiff : ∀ x, Function.Injective (Fin.cons x t : Fin 4 → V) ∧
      Finset.univ.image (Fin.cons x t : Fin 4 → V) ∈ K.faces ↔ x = a ∨ x = b := fun x => by
    rw [Fin.cons_injective_iff]
    have himg : Finset.univ.image (Fin.cons x t : Fin 4 → V) = {x} ∪ Finset.univ.image t := by
      ext z
      simp [Fin.exists_fin_succ, eq_comm]
    have hx := Set.ext_iff.1 hl {x}
    simp only [link, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [himg]
    constructor
    · intro hh
      have := hx.1 ⟨Finset.singleton_nonempty x, Finset.disjoint_singleton_left.2 (by
        simpa [Finset.mem_image] using hh.1.1), hh.2⟩
      simpa using this
    · intro hh
      obtain ⟨-, hd, hf⟩ := hx.2 (by simpa using hh)
      exact ⟨⟨by simpa [Finset.mem_image] using Finset.disjoint_singleton_left.1 hd, ht⟩, hf⟩
  obtain ⟨ha, haf⟩ := (hiff a).2 (Or.inl rfl)
  obtain ⟨hb, hbf⟩ := (hiff b).2 (Or.inr rfl)
  have key := h.2.2.1 _ _ ha haf hb hbf (by simpa using hab) fun i hi => by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
    simp
  by_cases haP : Fin.cons a t ∈ P
  · exact ⟨⟨a, ⟨ha, haf, haP⟩, fun x hx => ((hiff x).1 ⟨hx.1, hx.2.1⟩).resolve_right
      fun e => key.1 haP (e ▸ hx.2.2)⟩, b, ⟨hb, hbf, key.1 haP⟩,
      fun x hx => ((hiff x).1 ⟨hx.1, hx.2.1⟩).resolve_left fun e => hx.2.2 (e ▸ haP)⟩
  · have hbP : Fin.cons b t ∈ P := not_not.1 fun hh => haP (key.2 hh)
    exact ⟨⟨b, ⟨hb, hbf, hbP⟩, fun x hx => ((hiff x).1 ⟨hx.1, hx.2.1⟩).resolve_left
      fun e => haP (e ▸ hx.2.2)⟩, a, ⟨ha, haf, haP⟩,
      fun x hx => ((hiff x).1 ⟨hx.1, hx.2.1⟩).resolve_right fun e => hx.2.2 (e ▸ hbP)⟩

/-- The full 4-simplex has the tetrahedra and the signs of its boundary, but is a complex of
dimension four: it has no orientation. -/
theorem four_simplex_not_isOrientation (P : Set (Fin 4 → Fin 5)) :
    ¬ (skeleton (Fin 5) 4).IsOrientation P := fun h =>
  absurd (h.2.2.2.2 Finset.univ (mem_faces_skeleton.mpr ⟨Finset.univ_nonempty, by simp⟩))
    (by simp)

/-- A complex with infinitely many vertices has no orientation. -/
theorem infinite_points_not_isOrientation (P : Set (Fin 4 → ℕ)) :
    ¬ (skeleton ℕ 0).IsOrientation P := fun h =>
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ({n} : Finset ℕ))
    Finset.singleton_injective (fun n => mem_faces_skeleton.mpr ⟨Finset.singleton_nonempty n,
      by simp⟩) h.2.2.2.1

/-- An injective renaming of the vertices carries orientations to orientations. -/
theorem orientation_renaming (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
    (h : K.IsOrientation P) (f : V → W) (hf : Function.Injective f) :
    (K.map f).IsOrientation ((fun v => f ∘ v) '' P) :=
  h.map hf

/-- A complex with boundary: the full tetrahedron, whose triangles lie on one tetrahedron each, is
oriented by the even orderings of its four vertices. -/
theorem tetrahedron_isOrientation :
    (skeleton (Fin 4) 3).IsOrientation
      {v : Fin 4 → Fin 4 | ∃ π : Perm (Fin 4), Perm.sign π = 1 ∧ v = π} := by
  refine ⟨?_, ?_, ?_, Set.toFinite _, fun s _ => card_finset_fin_le s⟩
  · rintro v ⟨π, -, rfl⟩
    exact ⟨π.injective, mem_faces_skeleton.mpr ⟨Finset.univ_nonempty.image _,
      card_finset_fin_le _⟩⟩
  · intro v hv _ π
    obtain ⟨σ, rfl⟩ : ∃ σ : Perm (Fin 4), ⇑σ = v :=
      ⟨Equiv.ofBijective v ⟨hv, Finite.surjective_of_injective hv⟩, rfl⟩
    have hmem : ∀ τ : Perm (Fin 4),
        (⇑τ ∈ {v : Fin 4 → Fin 4 | ∃ π : Perm (Fin 4), Perm.sign π = 1 ∧ v = π}) ↔
          Perm.sign τ = 1 := fun τ =>
      ⟨fun ⟨_, hs, he⟩ => DFunLike.coe_injective he ▸ hs, fun hs => ⟨τ, hs, rfl⟩⟩
    rw [← Perm.coe_mul, hmem, hmem, Perm.sign_mul]
    rcases Int.units_eq_one_or (Perm.sign σ) with h₁ | h₁ <;>
      rcases Int.units_eq_one_or (Perm.sign π) with h₂ | h₂ <;> simp [h₁, h₂]
  · intro v w hv _ hw _ h0 hoff
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective hv (w 0)
    rcases eq_or_ne i 0 with rfl | hne
    · exact absurd hi h0
    · exact absurd (hw (((hoff i hne).symm.trans hi))) hne

/-- Orientations restrict to subcomplexes. -/
theorem orientation_restrict (K L : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
    (hKL : K ≤ L) (h : L.IsOrientation P) :
    K.IsOrientation {v | v ∈ P ∧ Finset.univ.image v ∈ K.faces} := by
  refine ⟨fun v hv => ⟨(h.1 v hv.1).1, hv.2⟩, fun v hv hf π => ?_,
    fun v w hv hvf hw hwf h0 hoff => ?_, h.2.2.2.1.subset hKL,
    fun s hs => h.2.2.2.2 s (hKL hs)⟩
  · simp only [Set.mem_ofPred_eq, image_comp_perm, hf, and_true]
    exact h.2.1 v hv (hKL hf) π
  · simp only [Set.mem_ofPred_eq, hvf, hwf, and_true]
    exact h.2.2.1 v w hv (hKL hvf) hw (hKL hwf) h0 hoff

/-- The definition in terms of the signed boundary `∑ (-1) ^ i ∂ᵢ` of a positive tetrahedron:
each tetrahedron has one class of positive orderings, and where two tetrahedra have a triangle in
common their boundaries give it opposite signs. -/
theorem isOrientation_iff_boundary_signs (K : PreAbstractSimplicialComplex V)
    (P : Set (Fin 4 → V)) (hfin : K.faces.Finite) (hdim : ∀ s ∈ K.faces, s.card ≤ 4) :
    K.IsOrientation P ↔
      (∀ v ∈ P, Function.Injective v ∧ Finset.univ.image v ∈ K.faces) ∧
      (∀ v : Fin 4 → V, Function.Injective v → Finset.univ.image v ∈ K.faces →
        ∃ ε : ℤˣ, ∀ π : Perm (Fin 4), v ∘ π ∈ P ↔ Perm.sign π = ε) ∧
      ∀ v ∈ P, ∀ w ∈ P, ∀ i j : Fin 4, v i ≠ w j → v ∘ i.succAbove = w ∘ j.succAbove →
        (-1 : ℤˣ) ^ (i : ℕ) = -(-1 : ℤˣ) ^ (j : ℕ) := by
  constructor
  · intro h
    refine ⟨h.1, fun v hv hf => h.exists_sign hv hf, fun v hv w hw i j hne hface => ?_⟩
    obtain ⟨hvi, hvf⟩ := h.1 v hv
    obtain ⟨hwi, hwf⟩ := h.1 w hw
    have hev := h.2.1 v hvi hvf i.cycleRange.symm
    have hew := h.2.1 w hwi hwf j.cycleRange.symm
    have key := h.2.2.1 (v ∘ i.cycleRange.symm) (w ∘ j.cycleRange.symm)
      (hvi.comp i.cycleRange.symm.injective) (by rwa [image_comp_perm])
      (hwi.comp j.cycleRange.symm.injective) (by rwa [image_comp_perm])
      (by simpa using hne) (fun k hk => by
        obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hk
        simpa [Fin.cycleRange_symm_succ] using congrFun hface l)
    simp only [hv, hw, true_iff, Perm.sign_symm, Fin.sign_cycleRange] at hev hew
    rw [hev, hew] at key
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (i : ℕ)) with hi | hi <;>
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (j : ℕ)) with hj | hj <;>
        simp_all
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun v hv hf π => ?_, fun v w hv hvf hw hwf h0 hoff => ?_, hfin, hdim⟩
    · obtain ⟨ε, hε⟩ := h2 v hv hf
      have := hε 1
      simp only [Perm.coe_one, Function.comp_id, Perm.sign_one] at this
      rw [hε, this]
      rcases Int.units_eq_one_or ε with h | h <;>
        rcases Int.units_eq_one_or (Perm.sign π) with h' | h' <;> simp [h, h']
    · have hface : ∀ σ : Perm (Fin 4), σ 0 = 0 →
          (v ∘ σ) ∘ (0 : Fin 4).succAbove = (w ∘ σ) ∘ (0 : Fin 4).succAbove := fun σ hσ => by
        funext k
        exact hoff _ fun hh => Fin.succ_ne_zero k (σ.injective (by simpa [hσ] using hh))
      have both : ∀ σ : Perm (Fin 4), σ 0 = 0 → v ∘ σ ∈ P → w ∘ σ ∈ P → False := fun σ hσ ha hb =>
        absurd (h3 _ ha _ hb 0 0 (by simpa [hσ] using h0) (hface σ hσ)) (by decide)
      obtain ⟨ε, hε⟩ := h2 v hv hvf
      obtain ⟨η, hη⟩ := h2 w hw hwf
      have h₁ := both 1 rfl
      have h₂ := both (swap 1 2) (by decide)
      have e₁ := hε 1
      have e₂ := hη 1
      rw [hε, hη] at h₁ h₂
      simp only [Perm.coe_one, Function.comp_id, Perm.sign_one] at e₁ e₂
      rw [e₁, e₂]
      rcases Int.units_eq_one_or ε with h | h <;> rcases Int.units_eq_one_or η with h' | h' <;>
        simp_all [Perm.sign_swap']

/-- On a singular manifold an orientation is the notion of the source: one class of orderings for
each tetrahedron, such that each ordered triangle is positively completed by exactly one of its
two tetrahedra. -/
theorem singularManifold_isOrientation_iff (K : PreAbstractSimplicialComplex V)
    (P : Set (Fin 4 → V)) (hK : K.IsSingularManifold) :
    K.IsOrientation P ↔
      (∀ v ∈ P, Function.Injective v ∧ Finset.univ.image v ∈ K.faces) ∧
      (∀ v : Fin 4 → V, Function.Injective v → Finset.univ.image v ∈ K.faces →
        ∃ ε : ℤˣ, ∀ π : Perm (Fin 4), v ∘ π ∈ P ↔ Perm.sign π = ε) ∧
      ∀ t : Fin 3 → V, Function.Injective t → Finset.univ.image t ∈ K.faces →
        ∃! a, Fin.cons a t ∈ P := by
  constructor
  · intro h
    refine ⟨h.1, fun v hv hf => h.exists_sign hv hf, fun t ht htf => ?_⟩
    obtain ⟨⟨a, ha, hu⟩, -⟩ := triangle_signs_occur_once K P hK h t ht htf
    exact ⟨a, ha.2.2, fun b hb => hu b ⟨(h.1 _ hb).1, (h.1 _ hb).2, hb⟩⟩
  · rintro ⟨h1, h2, h3⟩
    refine (isOrientation_iff_boundary_signs K P hK.1 hK.2.1).2 ⟨h1, h2, ?_⟩
    intro v hv w hw i j hne hface
    obtain ⟨hvi, hvf⟩ := h1 v hv
    obtain ⟨hwi, hwf⟩ := h1 w hw
    by_contra hc
    have hpar : (-1 : ℤˣ) ^ (i : ℕ) = (-1 : ℤˣ) ^ (j : ℕ) := by
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (i : ℕ)) with hi | hi <;>
        rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (j : ℕ)) with hj | hj <;>
          simp_all
    -- orderings starting at the opposite vertices, in the classes of the signs of the faces
    have hput : ∀ (u : Fin 4 → V) (k : Fin 4) (σ : Perm (Fin 4)), u ∈ P → σ 0 = 0 →
        Perm.sign σ = (-1 : ℤˣ) ^ (k : ℕ) → (u ∘ k.cycleRange.symm) ∘ σ ∈ P := by
      intro u k σ hu _ hσ
      obtain ⟨ε, hε⟩ := h2 u (h1 u hu).1 (h1 u hu).2
      have hε1 := (hε 1).1 (by simpa using hu)
      rw [Function.comp_assoc, ← Perm.coe_mul, hε, Perm.sign_mul, Perm.sign_symm,
        Fin.sign_cycleRange, hσ, ← hε1, Int.units_mul_self, Perm.sign_one]
    obtain ⟨σ, hσ0, hσ⟩ : ∃ σ : Perm (Fin 4), σ 0 = 0 ∧
        Perm.sign σ = (-1 : ℤˣ) ^ (i : ℕ) := by
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (i : ℕ)) with hi | hi
      · exact ⟨1, rfl, by simp [hi]⟩
      · exact ⟨swap 1 2, by decide, by simp [hi, Perm.sign_swap']⟩
    have hcons : ∀ u : Fin 4 → V, Fin.cons (u 0) (fun l => u l.succ) = u := Fin.cons_self_tail
    let t : Fin 3 → V := fun l => v (i.cycleRange.symm (σ l.succ))
    have hvt : (v ∘ i.cycleRange.symm) ∘ σ = Fin.cons (v i) t := by
      rw [← hcons ((v ∘ i.cycleRange.symm) ∘ σ)]
      simp [t, hσ0]
    have hwt : (w ∘ j.cycleRange.symm) ∘ σ = Fin.cons (w j) t := by
      rw [← hcons ((w ∘ j.cycleRange.symm) ∘ σ)]
      have : ∀ l : Fin 3, w (j.cycleRange.symm (σ l.succ)) = t l := fun l => by
        obtain ⟨m, hm⟩ := Fin.exists_succ_eq.2
          (show σ l.succ ≠ 0 from fun hh => Fin.succ_ne_zero l (σ.injective (hh.trans hσ0.symm)))
        simpa [t, ← hm, Fin.cycleRange_symm_succ] using (congrFun hface m).symm
      simp [hσ0, this]
    have hvP := hvt ▸ hput v i σ hv hσ0 hσ
    have hwP := hwt ▸ hput w j σ hw hσ0 (hσ.trans hpar)
    have htf : Finset.univ.image t ∈ K.faces :=
      (K.isRelLowerSet_faces hvf).2 (Finset.image_subset_iff.2 fun l _ =>
        Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩) (Finset.univ_nonempty.image _)
    obtain ⟨a, -, hu⟩ := h3 t ((hvi.comp i.cycleRange.symm.injective).comp
      (σ.injective.comp (Fin.succ_injective 3))) htf
    exact hne ((hu _ hvP).trans (hu _ hwP).symm)

/-- The signs of the source on ordered tetrahedra.  With the vertices ordered, a tetrahedron with
increasing vertices is `+(v₀v₁v₂v₃)` or `-(v₀v₁v₂v₃)` as its increasing ordering is positive or
not, and its face opposite `vᵢ` then gets the sign `± (-1) ^ i`: where two tetrahedra have this
face in common, one gives it `+` and the other `-`. -/
theorem ordered_tetrahedra_boundary_signs [LinearOrder W] (K : PreAbstractSimplicialComplex W)
    (P : Set (Fin 4 → W)) (h : K.IsOrientation P) {v w : Fin 4 → W} (hv : StrictMono v)
    (hvf : Finset.univ.image v ∈ K.faces) (hw : StrictMono w)
    (hwf : Finset.univ.image w ∈ K.faces) {i j : Fin 4} (hne : v i ≠ w j)
    (hface : v ∘ i.succAbove = w ∘ j.succAbove) :
    (v ∈ P ↔ (-1 : ℤˣ) ^ (i : ℕ) = 1) ↔ ¬ (w ∈ P ↔ (-1 : ℤˣ) ^ (j : ℕ) = 1) := by
  have hev := h.2.1 v hv.injective hvf i.cycleRange.symm
  have hew := h.2.1 w hw.injective hwf j.cycleRange.symm
  have key := h.2.2.1 (v ∘ i.cycleRange.symm) (w ∘ j.cycleRange.symm)
    (hv.injective.comp i.cycleRange.symm.injective) (by rwa [image_comp_perm])
    (hw.injective.comp j.cycleRange.symm.injective) (by rwa [image_comp_perm])
    (by simpa using hne) (fun k hk => by
      obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hk
      simpa [Fin.cycleRange_symm_succ] using congrFun hface l)
  simp only [Perm.sign_symm, Fin.sign_cycleRange] at hev hew
  rwa [hev, hew] at key

/-- With the vertices ordered, an orientation is determined by the signs of the increasingly
ordered tetrahedra: it is one sign `+` or `-` for each simplex of the ordered complex. -/
theorem ordered_tetrahedra_determine [LinearOrder W] (K : PreAbstractSimplicialComplex W)
    (P Q : Set (Fin 4 → W)) (hP : K.IsOrientation P) (hQ : K.IsOrientation Q)
    (h : ∀ v : Fin 4 → W, StrictMono v → Finset.univ.image v ∈ K.faces → (v ∈ P ↔ v ∈ Q)) :
    P = Q := by
  ext v
  by_cases hv : Function.Injective v ∧ Finset.univ.image v ∈ K.faces
  · obtain ⟨hvi, hvf⟩ := hv
    have hm : StrictMono (v ∘ Tuple.sort v) :=
      (Tuple.monotone_sort v).strictMono_of_injective (hvi.comp (Tuple.sort v).injective)
    have hf : Finset.univ.image (v ∘ Tuple.sort v) ∈ K.faces := by rwa [image_comp_perm]
    have hs := h _ hm hf
    rw [hP.2.1 v hvi hvf, hQ.2.1 v hvi hvf] at hs
    by_cases hσ : Equiv.Perm.sign (Tuple.sort v) = 1 <;> simp_all [not_iff_not]
  · exact iff_of_false (fun hp => hv (hP.1 v hp)) fun hq => hv (hQ.1 v hq)

omit [DecidableEq V] in
/-- The complexes of the source, whose simplices are closed under passing to all subsets, are the
complexes of this file with the empty simplex added. -/
theorem existsUnique_complex (S : Set (Finset V)) (h0 : ∅ ∈ S) (h : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) :
    ∃! K : PreAbstractSimplicialComplex V, insert ∅ K.faces = S := by
  refine ⟨⟨{s | s ∈ S ∧ s.Nonempty}, fun s hs => ⟨hs.2, fun t ht hne => ⟨h s hs.1 t ht, hne⟩⟩⟩,
    ?_, fun K hK => ?_⟩
  · ext s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using h0
    · simp [hs, hs.ne_empty]
  · ext s
    change s ∈ K.faces ↔ s ∈ S ∧ s.Nonempty
    refine ⟨fun hs => ⟨hK ▸ Or.inr hs, (K.isRelLowerSet_faces hs).1⟩, fun hs => ?_⟩
    exact (hK ▸ hs.1 : s ∈ insert ∅ K.faces).resolve_left hs.2.ne_empty

section OrderedSimplices

variable [LT V] {K : PreAbstractSimplicialComplex V} [K.IsOrdered]

/-- The face `∂ᵢσ` of an ordered tetrahedron `σ`, where the `i`-th vertex is omitted. -/
def face (σ : K.OrdTetrahedron) (i : Fin 4) : K.OrdTriangle :=
  ![σ.face0, σ.face1, σ.face2, σ.face3] i

/-- The `i`-th vertex followed by the face `∂ᵢσ` is an ordering of `σ` with the sign `(-1) ^ i`. -/
theorem coneTuple_face (σ : K.OrdTetrahedron) (i : Fin 4) :
    coneTuple (σ.toFun i) (face σ i) = σ.toFun ∘ i.cycleRange.symm := by
  fin_cases i <;> funext j <;> fin_cases j <;> rfl

omit [K.IsOrdered] in
theorem notMem_verts_of_injective {w : V} {t : K.OrdTriangle}
    (h : Function.Injective (coneTuple w t)) : w ∉ t.verts := fun hw => by
  rcases (by simpa [OrdTriangle.verts] using hw) with hw | hw | hw
  exacts [absurd (h (a₁ := 0) (a₂ := 1) hw) (by decide),
    absurd (h (a₁ := 0) (a₂ := 2) hw) (by decide), absurd (h (a₁ := 0) (a₂ := 3) hw) (by decide)]

/-- The `i`-th vertex of a tetrahedron `σ` and the face `∂ᵢσ` span `σ`. -/
theorem insert_face (σ : K.OrdTetrahedron) (i : Fin 4) :
    σ.toFun i ∉ (face σ i).verts ∧ insert (σ.toFun i) (face σ i).verts = σ.verts := by
  refine ⟨notMem_verts_of_injective ?_, ?_⟩
  · rw [coneTuple_face]
    exact σ.toFun_injective.comp i.cycleRange.symm.injective
  · rw [← image_coneTuple, coneTuple_face, image_comp_perm, σ.image_toFun]

/-- A vertex `w` that spans a tetrahedron with the triangle `t` is the vertex opposite to `t` in
exactly one tetrahedron. -/
theorem existsUnique_face (t : K.OrdTriangle) {w : V} (hw : w ∉ t.verts)
    (hf : insert w t.verts ∈ K.faces) :
    ∃! p : K.OrdTetrahedron × Fin 4, face p.1 p.2 = t ∧ p.1.toFun p.2 = w := by
  obtain ⟨σ, hσ, h⟩ := exists_tetrahedron_of_insert t hw hf
  obtain ⟨i, rfl⟩ : ∃ i, face σ i = t := by
    rcases h with h | h | h | h
    exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩, ⟨3, h.symm⟩]
  obtain ⟨hi, hv⟩ := insert_face σ i
  have hw' : σ.toFun i = w := eq_of_insert_eq_insert hi (hv.trans hσ)
  refine ⟨(σ, i), ⟨rfl, hw'⟩, ?_⟩
  rintro ⟨σ', j⟩ ⟨h1 : face σ' j = face σ i, h2 : σ'.toFun j = w⟩
  obtain ⟨-, hv'⟩ := insert_face σ' j
  rw [h1, h2, ← hσ] at hv'
  obtain rfl := OrdTetrahedron.verts_injective hv'
  rw [σ.toFun_injective (h2.trans hw'.symm)]

/-- The sign of an ordering of the face `∂ᵢσ`, when `σ` has the sign `ε`. -/
theorem coneTuple_mem_iff {P : Set (Fin 4 → V)}
    (hP : ∀ v : Fin 4 → V, Function.Injective v → Finset.univ.image v ∈ K.faces →
      ∀ π : Perm (Fin 4), v ∘ π ∈ P ↔ (v ∈ P ↔ Perm.sign π = 1)) {ε : K.OrdTetrahedron → ℤˣ}
    (hε : ∀ σ : K.OrdTetrahedron, σ.toFun ∈ P ↔ ε σ = 1) (σ : K.OrdTetrahedron) (i : Fin 4) :
    coneTuple (σ.toFun i) (face σ i) ∈ P ↔ ε σ * (-1) ^ (i : ℕ) = 1 := by
  rw [coneTuple_face, hP _ σ.toFun_injective (by rw [σ.image_toFun]; exact σ.verts_mem), hε,
    Perm.sign_symm, Fin.sign_cycleRange]
  rcases Int.units_eq_one_or (ε σ) with h | h <;>
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (i : ℕ)) with h' | h' <;> simp [h, h']

/-- The vertices of a simplex can be put in order. -/
theorem exists_perm_lt {n : ℕ} {v : Fin n → V} (hv : Function.Injective v)
    (hf : Finset.univ.image v ∈ K.faces) :
    ∃ π : Perm (Fin n), ∀ i j, i < j → v (π i) < v (π j) := by
  classical
  have hm : ∀ i, v i ∈ Finset.univ.image v := fun i =>
    Finset.mem_image_of_mem v (Finset.mem_univ i)
  let f : Fin n → ℕ := fun i => (Finset.univ.filter fun j => v j < v i).card
  refine ⟨Tuple.sort f, fun i j hij => (IsOrdered.lt_or_gt_of_ne hf (hm _) (hm _)
    (hv.ne ((Tuple.sort f).injective.ne hij.ne))).resolve_right fun h =>
      (Tuple.monotone_sort f hij.le).not_gt (Finset.card_lt_card ?_)⟩
  refine (Finset.ssubset_iff_of_subset fun k hk => ?_).2 ⟨Tuple.sort f j, by simpa using h, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact IsOrdered.lt_trans_of_mem hf (hm _) (hm _) (hm _) hk h
  · simpa using (IsOrdered.isVertexOrder _ hf).1 _ (hm _)

/-- Every ordering of a tetrahedron is a permutation of its increasing ordering. -/
theorem exists_eq_toFun_comp {v : Fin 4 → V} (hv : Function.Injective v)
    (hf : Finset.univ.image v ∈ K.faces) :
    ∃ (σ : K.OrdTetrahedron) (π : Perm (Fin 4)), v = σ.toFun ∘ π := by
  obtain ⟨π, hπ⟩ := exists_perm_lt hv hf
  have hf' : Finset.univ.image (v ∘ π) ∈ K.faces := by rwa [image_comp_perm]
  refine ⟨⟨(v (π 0), v (π 1), v (π 2), v (π 3)), hπ 0 1 (by decide), hπ 1 2 (by decide),
    hπ 2 3 (by decide), by
      convert hf' using 1
      ext x
      simp [Fin.exists_fin_succ, eq_comm]⟩, π.symm, funext fun i => ?_⟩
  obtain ⟨j, rfl⟩ := π.surjective i
  fin_cases j <;> simp [OrdTetrahedron.toFun]

/-- The orderings of tetrahedra that are positive when each tetrahedron `σ` has the sign `ε σ`. -/
def positiveOrderings (ε : K.OrdTetrahedron → ℤˣ) : Set (Fin 4 → V) :=
  {v | ∃ (σ : K.OrdTetrahedron) (π : Perm (Fin 4)), v = σ.toFun ∘ π ∧ Perm.sign π = ε σ}

theorem comp_mem_positiveOrderings (ε : K.OrdTetrahedron → ℤˣ) (σ : K.OrdTetrahedron)
    (π : Perm (Fin 4)) : σ.toFun ∘ π ∈ positiveOrderings ε ↔ Perm.sign π = ε σ := by
  refine ⟨?_, fun h => ⟨σ, π, rfl, h⟩⟩
  rintro ⟨τ, ρ, h, hρ⟩
  have hv : σ.verts = τ.verts := by
    rw [← σ.image_toFun, ← τ.image_toFun, ← image_comp_perm σ.toFun π, h, image_comp_perm]
  obtain rfl := OrdTetrahedron.verts_injective hv
  rwa [DFunLike.coe_injective (σ.toFun_injective.comp_left h)]

/-- In a complex with ordered simplices, signs of the tetrahedra for which no triangle occurs
twice with the same sign in their boundaries are an orientation. -/
theorem isOrientation_positiveOrderings (hfin : K.faces.Finite) (hdim : ∀ s ∈ K.faces, s.card ≤ 4)
    {ε : K.OrdTetrahedron → ℤˣ} (h : ∀ p q : K.OrdTetrahedron × Fin 4,
      face p.1 p.2 = face q.1 q.2 → ε p.1 * (-1) ^ (p.2 : ℕ) = ε q.1 * (-1) ^ (q.2 : ℕ) → p = q) :
    K.IsOrientation (positiveOrderings ε) := by
  have h2 : ∀ v : Fin 4 → V, Function.Injective v → Finset.univ.image v ∈ K.faces →
      ∀ π : Perm (Fin 4), v ∘ π ∈ positiveOrderings ε ↔
        (v ∈ positiveOrderings ε ↔ Perm.sign π = 1) := by
    intro v hv hf π
    obtain ⟨σ, ρ, rfl⟩ := exists_eq_toFun_comp hv hf
    rw [Function.comp_assoc, ← Perm.coe_mul, comp_mem_positiveOrderings,
      comp_mem_positiveOrderings, Perm.sign_mul]
    rcases Int.units_eq_one_or (Perm.sign ρ) with h | h <;>
      rcases Int.units_eq_one_or (Perm.sign π) with h' | h' <;>
        rcases Int.units_eq_one_or (ε σ) with h'' | h'' <;> simp [h, h', h'']
  have hε : ∀ σ : K.OrdTetrahedron, σ.toFun ∈ positiveOrderings ε ↔ ε σ = 1 := fun σ => by
    simpa [eq_comm] using comp_mem_positiveOrderings ε σ 1
  refine ⟨?_, h2, fun v w hv hvf hw hwf h0 hoff => ?_, hfin, hdim⟩
  · rintro v ⟨σ, π, rfl, -⟩
    exact ⟨σ.toFun_injective.comp π.injective, by
      rw [image_comp_perm, σ.image_toFun]
      exact σ.verts_mem⟩
  · -- the common triangle in increasing order
    have hsub : Finset.univ.image (fun l : Fin 3 => v l.succ) ∈ K.faces :=
      mem_faces_of_subset hvf (Finset.image_subset_iff.2 fun l _ =>
        Finset.mem_image_of_mem v (Finset.mem_univ _)) (Finset.univ_nonempty.image _)
    obtain ⟨ρ, hρ⟩ := exists_perm_lt (hv.comp (Fin.succ_injective 3)) hsub
    let t : K.OrdTriangle := ⟨(v (ρ 0).succ, v (ρ 1).succ, v (ρ 2).succ), hρ 0 1 (by decide),
      hρ 1 2 (by decide), by
        convert hsub using 1
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        rw [ρ.surjective.exists]
        simp [Fin.exists_fin_succ, eq_comm]⟩
    obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : Perm (Fin 4), κ 0 = 0 ∧ ∀ l : Fin 3, κ l.succ = (ρ l).succ :=
      ⟨Perm.decomposeFin.symm (0, ρ), by simp, by simp⟩
    have hput : ∀ u : Fin 4 → V, (∀ l : Fin 3, u l.succ = v l.succ) →
        u ∘ κ = coneTuple (u 0) t := fun u hu => by
      funext i
      refine Fin.cases ?_ (fun l => ?_) i
      · simp [hκ0, coneTuple]
      · rw [Function.comp_apply, hκ, hu]
        fin_cases l <;> rfl
    -- a vertex before the triangle gives the sign of the triangle in a boundary
    have hsign : ∀ u : Fin 4 → V, Function.Injective u → Finset.univ.image u ∈ K.faces →
        (∀ l : Fin 3, u l.succ = v l.succ) → ∃ p : K.OrdTetrahedron × Fin 4, face p.1 p.2 = t ∧
          p.1.toFun p.2 = u 0 ∧ (ε p.1 * (-1) ^ (p.2 : ℕ) = 1 ↔ (u ∈ positiveOrderings ε ↔
            Perm.sign κ = 1)) := fun u hu huf hul => by
      have hc := hput u hul
      have hinj : Function.Injective (coneTuple (u 0) t) := hc ▸ hu.comp κ.injective
      obtain ⟨p, ⟨hp, hp0⟩, -⟩ := existsUnique_face t (notMem_verts_of_injective hinj)
        (by rwa [← image_coneTuple, ← hc, image_comp_perm])
      refine ⟨p, hp, hp0, ?_⟩
      rw [← coneTuple_mem_iff h2 hε, hp, hp0, ← hc, h2 u hu huf]
    obtain ⟨p, hp, hp0, hpv⟩ := hsign v hv hvf fun _ => rfl
    obtain ⟨q, hq, hq0, hqw⟩ := hsign w hw hwf fun l => (hoff _ (Fin.succ_ne_zero l)).symm
    have hpq : ε p.1 * (-1) ^ (p.2 : ℕ) ≠ ε q.1 * (-1) ^ (q.2 : ℕ) := fun he =>
      h0 (by rw [← hp0, ← hq0, h p q (hp.trans hq.symm) he])
    rcases Int.units_eq_one_or (ε p.1 * (-1) ^ (p.2 : ℕ)) with h1 | h1 <;>
      rcases Int.units_eq_one_or (ε q.1 * (-1) ^ (q.2 : ℕ)) with h1' | h1' <;>
        simp only [h1, h1', ne_eq, not_true_eq_false] at hpq hpv hqw
    · tauto
    · tauto

/-- Barrett and Westbury's signs `+(0123)` and `-(0123)`.  In a singular manifold with ordered
simplices, signs `ε σ` of the tetrahedra come from an orientation, and then from exactly one, if
and only if each triangle is in the boundaries `ε σ * (∂₀σ - ∂₁σ + ∂₂σ - ∂₃σ)` exactly once with
the sign `+` and exactly once with the sign `-`. -/
theorem existsUnique_isOrientation_iff (hK : K.IsSingularManifold) (ε : K.OrdTetrahedron → ℤˣ) :
    (∃! P, K.IsOrientation P ∧ ∀ σ : K.OrdTetrahedron, σ.toFun ∈ P ↔ ε σ = 1) ↔
      ∀ (t : K.OrdTriangle) (η : ℤˣ), ∃! p : K.OrdTetrahedron × Fin 4,
        face p.1 p.2 = t ∧ ε p.1 * (-1) ^ (p.2 : ℕ) = η := by
  constructor
  · rintro ⟨P, ⟨hP, hε⟩, -⟩ t η
    have hv : Finset.univ.image ![t.1.1, t.1.2.1, t.1.2.2] = t.verts := by
      ext x
      simp [OrdTriangle.verts, Fin.exists_fin_succ, eq_comm]
    obtain ⟨h1, h2⟩ := triangle_signs_occur_once K P hK hP ![t.1.1, t.1.2.1, t.1.2.2]
      (Set.injOn_univ.1 (Finset.coe_univ (α := Fin 3) ▸
        Finset.injOn_of_card_image_eq (by rw [hv, t.card_verts]; rfl))) (hv ▸ t.verts_mem)
    obtain ⟨w, ⟨hw, hwf, hwη⟩, hu⟩ : ∃! w, Function.Injective (coneTuple w t) ∧
        Finset.univ.image (coneTuple w t) ∈ K.faces ∧ (coneTuple w t ∈ P ↔ η = 1) := by
      rcases Int.units_eq_one_or η with rfl | rfl
      · simpa [coneTuple] using h1
      · simpa [coneTuple] using h2
    obtain ⟨p, ⟨hp, hpw⟩, hup⟩ := existsUnique_face t (notMem_verts_of_injective hw)
      (image_coneTuple w t ▸ hwf)
    have key := coneTuple_mem_iff hP.2.1 hε
    have hη : ∀ δ : ℤˣ, (δ = 1 ↔ η = 1) ↔ δ = η := fun δ => by
      rcases Int.units_eq_one_or δ with rfl | rfl <;>
        rcases Int.units_eq_one_or η with rfl | rfl <;> simp
    refine ⟨p, ⟨hp, ?_⟩, ?_⟩
    · rw [← hη, ← key, hp, hpw, hwη]
    · rintro q ⟨rfl, hq⟩
      refine hup q ⟨rfl, hu _ ⟨?_, ?_, ?_⟩⟩
      · rw [coneTuple_face]
        exact q.1.toFun_injective.comp q.2.cycleRange.symm.injective
      · rw [image_coneTuple, (insert_face q.1 q.2).2]
        exact q.1.verts_mem
      · rw [key, hη, hq]
  · intro h
    have hP := isOrientation_positiveOrderings hK.1 hK.2.1 (ε := ε) fun p q hpq he =>
      (h (face q.1 q.2) _).unique ⟨hpq, he⟩ ⟨rfl, rfl⟩
    refine ⟨_, ⟨hP, fun σ => by simpa [eq_comm] using comp_mem_positiveOrderings ε σ 1⟩, ?_⟩
    rintro Q ⟨hQ, hε⟩
    ext v
    by_cases hv : Function.Injective v ∧ Finset.univ.image v ∈ K.faces
    · obtain ⟨σ, π, rfl⟩ := exists_eq_toFun_comp hv.1 hv.2
      rw [hQ.2.1 _ σ.toFun_injective (by rw [σ.image_toFun]; exact σ.verts_mem), hε,
        comp_mem_positiveOrderings]
      rcases Int.units_eq_one_or (ε σ) with h | h <;>
        rcases Int.units_eq_one_or (Perm.sign π) with h' | h' <;> simp [h, h']
    · exact iff_of_false (fun hp => hv (hQ.1 v hp)) fun hq => hv (hP.1 v hq)

end OrderedSimplices

/-- Two tetrahedra glued along `{1, 2, 3}`: a manifold with boundary with one interior triangle. -/
def twoTetrahedra : PreAbstractSimplicialComplex (Fin 5) :=
  skeleton (Fin 5) 3 ⊓
    { faces := {t | t.Nonempty ∧ ¬ {0, 4} ⊆ t}
      isRelLowerSet_faces := fun _ ht =>
        ⟨ht.1, fun _ hut hu => ⟨hu, fun h => ht.2 (h.trans hut)⟩⟩ }

/-- Two glued tetrahedra are oriented by `+(1234)` and `+(0123)`, whose boundaries contain the
common triangle as `-(123)` and `+(123)`; giving `(1234)` and `(0123)` different signs is never
an orientation. -/
theorem two_tetrahedra_orientations :
    (∃ P, twoTetrahedra.IsOrientation P ∧ ![1, 2, 3, 4] ∈ P ∧ ![0, 1, 2, 3] ∈ P) ∧
      ∀ P, twoTetrahedra.IsOrientation P → (![1, 2, 3, 4] ∈ P ↔ ![0, 1, 2, 3] ∈ P) := by
  have hv : Finset.univ.image ![(1 : Fin 5), 2, 3, 4] ∈ twoTetrahedra.faces :=
    ⟨mem_faces_skeleton.2 ⟨by decide, by decide⟩, by decide, by decide⟩
  have hw : Finset.univ.image ![(0 : Fin 5), 1, 2, 3] ∈ twoTetrahedra.faces :=
    ⟨mem_faces_skeleton.2 ⟨by decide, by decide⟩, by decide, by decide⟩
  have hvi : Function.Injective ![(1 : Fin 5), 2, 3, 4] := by decide
  have hwi : Function.Injective ![(0 : Fin 5), 1, 2, 3] := by decide
  refine ⟨⟨_, orientation_restrict twoTetrahedra _ _ inf_le_left simplex_boundary_isOrientation,
    ⟨simplex_boundary_signs_explicit.1, hv⟩, ⟨simplex_boundary_signs_explicit.2.2.2.2, hw⟩⟩,
    fun P h => ?_⟩
  -- `(4123)` is an odd reordering of `(1234)`
  have hperm : (![1, 2, 3, 4] : Fin 4 → Fin 5) ∘ (finRotate 4).symm = ![4, 1, 2, 3] := by decide
  have h1 := h.2.1 _ hvi hv (finRotate 4).symm
  rw [hperm, Perm.sign_symm] at h1
  have h2 := h.2.2.1 ![4, 1, 2, 3] ![0, 1, 2, 3] (by decide)
    (by convert hv using 1; decide) hwi hw (by decide) (by decide)
  simp only [show Perm.sign (finRotate 4) = -1 by decide, show ((-1 : ℤˣ) = 1) = False by decide,
    iff_false] at h1
  tauto

/-- A triangle on three tetrahedra rules out every orientation. -/
theorem three_tetrahedra_not_isOrientation (P : Set (Fin 4 → Fin 6)) :
    ¬ (skeleton (Fin 6) 3).IsOrientation P := fun h => by
  have hf : ∀ a : Fin 6, Finset.univ.image (![a, 0, 1, 2] : Fin 4 → Fin 6) ∈
      (skeleton (Fin 6) 3).faces := fun a =>
    mem_faces_skeleton.2 ⟨Finset.univ_nonempty.image _,
      Finset.card_image_le.trans (by simp)⟩
  have := at_most_two_tetrahedra_at_triangle _ P h ![3, 0, 1, 2] ![4, 0, 1, 2] ![5, 0, 1, 2]
    (by decide) (hf 3) (by decide) (hf 4) (by decide) (hf 5) (by decide) (by decide)
  revert this
  decide

end PreAbstractSimplicialComplex.SingularManifoldSanity
