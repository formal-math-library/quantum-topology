/-
Tests for stellar subdivisions, oriented piecewise-linear homeomorphism and piecewise-linear
invariants of oriented singular 3-manifolds.
-/
import Canon.SimplicialComplex.Stellar
import Canon.Lemmas.FurtherNotions.OrientedPL.Moves
import Canon.Lemmas.SimplicialComplex.StellarEuler
import Canon.Lemmas.SimplicialComplex.SurfaceEuler
import Canon.Lemmas.StateSum.LensMirror
import Canon.FurtherNotions.OrientedPL.Sanity
import Canon.Topology.PiecewiseLinear.Bistellar

/-!
# Tests for stellar subdivision and piecewise-linear invariants

The running example is the boundary of the 4-simplex on the vertices `0, …, 4` of `Fin 6`, a
triangulated 3-sphere: the complex `(skeleton (Fin 5) 3).map Fin.castSucc` of all nonempty sets
of at most four of these vertices, with the image of the standard orientation
`simplexBoundaryOrientation 4`.  The point `5` is not a vertex of it and serves as the new vertex
of its stellar subdivisions on a tetrahedron, on a triangle and on an edge.  Two disjoint copies
of the sphere, on the vertices `Fin 5 ⊕ Fin 5`, give an oriented singular 3-manifold that is not
related to the sphere.

Related singular 3-manifolds have an orientation-preserving piecewise-linear homeomorphism of their
standard realisations (`related_homeomorphic`); the converse, Alexander's theorem, is
`FurtherNotions.OrientedPL.orientedPLHomeomorphic_iff`.

The last section is about piecewise-linear invariants: they are the quantities unaffected by
renamings of the vertices and by stellar subdivisions, and they tell apart exactly the classes
of oriented piecewise-linear homeomorphism; the dimension, disconnectedness and the Euler number
are invariants, the numbers of vertices and of tetrahedra are not; the Euler number singles out
the closed manifolds among the singular manifolds with connected vertex links; an invariant
takes the same value on the sphere and on its mirror image, some invariant tells the sphere from
two spheres, and some invariant tells a lens space from its mirror image.
-/

namespace PreAbstractSimplicialComplex.StellarSanity

variable {V W U : Type*} [DecidableEq V] [DecidableEq W]

/-! ### Stellar subdivision -/

/-- The subdivision removes the faces containing `s` and adds the cone, with apex the new
vertex, over the boundary of the star of `s`: a new face consists of the new vertex, a proper
subset of `s` and, possibly, a face of the link of `s`. -/
theorem subdivision_faces (K : PreAbstractSimplicialComplex V) (s t : Finset V) (a : V)
    (ha : a ∉ K.vertices) :
    t ∈ (K.stellarSubdivisionB s a).faces ↔ (t ∈ K.faces ∧ ¬ s ⊆ t) ∨
      s ∈ K.faces ∧ ∃ u l : Finset V, u ⊂ s ∧ (l = ∅ ∨ l ∈ (K.link s).faces) ∧
        t = insert a (u ∪ l) :=
  mem_stellarSubdivision_iff_exists ha

/-- No face of the subdivision on `s` contains `s`. -/
theorem subdivision_removes_star (K : PreAbstractSimplicialComplex V) (s t : Finset V) (a : V)
    (ha : a ∉ s) (ht : t ∈ (K.stellarSubdivisionB s a).faces) : ¬ s ⊆ t :=
  not_subset_of_mem_stellarSubdivision ha ht

/-- The faces of the subdivision that do not contain the new vertex are the faces of the
complex that do not contain `s`. -/
theorem subdivision_old_faces (K : PreAbstractSimplicialComplex V) (s t : Finset V) (a : V)
    (hat : a ∉ t) : t ∈ (K.stellarSubdivisionB s a).faces ↔ t ∈ K.faces ∧ ¬ s ⊆ t :=
  ⟨fun h => h.resolve_right fun h' => hat h'.1, Or.inl⟩

/-- The new point is a vertex of the subdivision on `s` exactly when `s` is a face. -/
theorem new_vertex_iff (K : PreAbstractSimplicialComplex V) (s : Finset V) (a : V)
    (ha : a ∉ K.vertices) : a ∈ (K.stellarSubdivisionB s a).vertices ↔ s ∈ K.faces :=
  mem_vertices_stellarSubdivision_self ha

/-- The link of the new vertex is the boundary of the star of `s`: the faces of the star of `s`
that do not contain `s`. -/
theorem link_new_vertex (K : PreAbstractSimplicialComplex V) (s t : Finset V) (a : V)
    (ha : a ∉ K.vertices) :
    t ∈ ((K.stellarSubdivisionB s a).link {a}).faces ↔
      t.Nonempty ∧ ¬ s ⊆ t ∧ t ∪ s ∈ K.faces :=
  mem_link_stellarSubdivision_self ha

/-- Subdivision on a vertex `v` only renames `v` as the new vertex. -/
theorem subdivision_on_vertex (K : PreAbstractSimplicialComplex V) (v a : V)
    (ha : a ∉ K.vertices) : K.stellarSubdivisionB {v} a = K.map (Equiv.swap v a) :=
  stellarSubdivision_singleton ha

/-- Subdivision commutes with injective renamings of the vertices. -/
theorem subdivision_renaming (K : PreAbstractSimplicialComplex V) (f : V → W)
    (hf : Function.Injective f) (s : Finset V) (a : V) :
    (K.map f).stellarSubdivisionB (s.image f) (f a) = (K.stellarSubdivisionB s a).map f :=
  stellarSubdivision_map K hf s a

/-- With a new vertex this is the subdivision `PreAbstractSimplicialComplex.stellarSubdivision`, in
which the faces of the cone with apex `a` are written as the sets `insert a t`. -/
theorem subdivision_eq_stellarSubdivision (K : PreAbstractSimplicialComplex V) (s : Finset V)
    (a : V) (ha : a ∉ K.vertices) : K.stellarSubdivisionB s a = K.stellarSubdivision s a := by
  ext t
  refine or_congr Iff.rfl ⟨fun ⟨h, hs, ht⟩ => ⟨t.erase a, ⟨Finset.union_comm s _ ▸ ht, hs⟩,
    Finset.insert_erase h⟩, ?_⟩
  rintro ⟨u, ⟨hu, hs⟩, rfl⟩
  have hau : a ∉ u := fun h =>
    notMem_of_notMem_vertices ha hu (Finset.mem_union_right _ h)
  exact ⟨Finset.mem_insert_self a u, by rwa [Finset.erase_insert hau],
    by rwa [Finset.erase_insert hau, Finset.union_comm]⟩

/-- Degenerate case.  Subdivision on a nonempty set that is not a face changes nothing. -/
theorem subdivision_non_face (K : PreAbstractSimplicialComplex V) (s : Finset V) (a : V)
    (hs : s.Nonempty) (hsK : s ∉ K.faces) : K.stellarSubdivisionB s a = K :=
  stellarSubdivision_of_notMem hs hsK

/-- Degenerate case.  Subdivision on the empty set gives the complex without faces. -/
theorem subdivision_empty (K : PreAbstractSimplicialComplex V) (a : V) :
    K.stellarSubdivisionB ∅ a = ⊥ :=
  stellarSubdivision_empty K a

/-- A subdivision on a face has faces of the same cardinalities as the complex: the dimension
does not change. -/
theorem subdivision_face_cardinalities (K : PreAbstractSimplicialComplex V) (s : Finset V)
    (a : V) (hs : s ∈ K.faces) (ha : a ∉ K.vertices) (n : ℕ) :
    (∃ t ∈ (K.stellarSubdivisionB s a).faces, t.card = n) ↔ ∃ t ∈ K.faces, t.card = n :=
  exists_card_eq_stellarSubdivision_iff hs ha n

/-- A subdivision on a face is a singular 3-manifold exactly when the complex is one. -/
theorem subdivision_isSingularManifold_iff (K : PreAbstractSimplicialComplex V) (s : Finset V)
    (a : V) (hs : s ∈ K.faces) (ha : a ∉ K.vertices) :
    (K.stellarSubdivisionB s a).IsSingularManifold ↔ K.IsSingularManifold :=
  ⟨IsSingularManifold.of_stellarSubdivision hs ha, fun h => h.stellarSubdivisionB hs ha⟩

/-- A stellar subdivision of order 3 is an elementary move.  For a face `s` that lies in no
larger face, as a tetrahedron of a 3-manifold does, and a new vertex `a`, the pair of `s` and
`{a}` is in the position of a flip, and the subdivision on `s` is the flip along them: `s` is
replaced by the cone with apex `a` over its boundary. -/
theorem subdivision_on_maximal_face_eq_flip (K : PreAbstractSimplicialComplex V) (s : Finset V)
    (a : V) (hs : s ∈ K.faces) (ha : a ∉ K.vertices) (hmax : ∀ t ∈ K.faces, s ⊆ t → t = s) :
    K.Flippable s {a} ∧ K.stellarSubdivisionB s a = K.flip s {a} := by
  have h : K.Flippable s {a} :=
    { mem := hs
      not_mem := fun h => ha h
      nonempty := Finset.singleton_nonempty a
      disjoint := Finset.disjoint_singleton_right.2 (notMem_of_notMem_vertices ha hs)
      link_iff := fun g hg => by
        constructor
        · rintro ⟨hd, hgs⟩
          have hsub : g ⊆ s := (hmax _ hgs Finset.subset_union_right) ▸ Finset.subset_union_left
          exact absurd (Finset.disjoint_self_iff_empty g |>.1 (hd.mono_right hsub))
            hg.ne_empty
        · intro hga
          exact absurd (Finset.ssubset_singleton_iff.1 hga) hg.ne_empty }
  exact ⟨h, h.stellarSubdivision_eq_flip (Finset.mem_singleton_self a)⟩

/-- The same move face by face: the faces of the subdivision on a face `s` that lies in no
larger face are the faces of the complex other than `s`, and the sets made of the point `a`
and a proper part of `s`.  For a new vertex `a` these and the faces of `s` fill the boundary of
the simplex on `s` and `a`, less `s`: for a tetrahedron, four tetrahedra in the place of one. -/
theorem subdivision_on_maximal_face_faces (K : PreAbstractSimplicialComplex V) (s t : Finset V)
    (a : V) (hs : s ∈ K.faces) (hmax : ∀ u ∈ K.faces, s ⊆ u → u = s) :
    t ∈ (K.stellarSubdivisionB s a).faces ↔
      (t ∈ K.faces ∧ t ≠ s) ∨ (a ∈ t ∧ t.erase a ⊂ s) := by
  constructor
  · rintro (⟨ht, hst⟩ | ⟨hat, hst, ht⟩)
    · exact Or.inl ⟨ht, fun h => hst h.ge⟩
    · have hsub : t.erase a ⊆ s :=
        (hmax _ ht Finset.subset_union_right) ▸ Finset.subset_union_left
      exact Or.inr ⟨hat, hsub, hst⟩
  · rintro (⟨ht, hts⟩ | ⟨hat, hsub⟩)
    · exact Or.inl ⟨ht, fun h => hts (hmax t ht h)⟩
    · refine Or.inr ⟨hat, hsub.2, ?_⟩
      rwa [Finset.union_eq_right.2 hsub.1]

/-- Subdivision of a 3-simplex in a 3-manifold: in the boundary of the 4-simplex on `0, …, 4`,
subdivided on the tetrahedron `{0, 1, 2, 3}` with new vertex `5`, the faces are the nonempty sets
that contain neither `{0, 1, 2, 3}` nor `{4, 5}`. -/
theorem subdivision_on_tetrahedron (t : Finset (Fin 6)) :
    t ∈ (((skeleton (Fin 5) 3).map Fin.castSucc).stellarSubdivisionB {0, 1, 2, 3} 5).faces ↔
      t.Nonempty ∧ ¬ {0, 1, 2, 3} ⊆ t ∧ ¬ {4, 5} ⊆ t := by
  change (t ∈ ((skeleton (Fin 5) 3).map Fin.castSucc).faces ∧ _) ∨
    (_ ∧ _ ∧ _ ∈ ((skeleton (Fin 5) 3).map Fin.castSucc).faces) ↔ _
  rw [mem_faces_map_castSucc_skeleton, mem_faces_map_castSucc_skeleton]
  revert t
  decide

/-- Subdivision of a 3-simplex replaces one tetrahedron by four: the subdivided boundary of the
4-simplex has `5 - 1 + 4 = 8` tetrahedra. -/
theorem subdivision_on_tetrahedron_count :
    {t | t ∈ (((skeleton (Fin 5) 3).map Fin.castSucc).stellarSubdivisionB
      {0, 1, 2, 3} 5).faces ∧ t.card = 4}.ncard = 8 := by
  have h : {t | t ∈ (((skeleton (Fin 5) 3).map Fin.castSucc).stellarSubdivisionB
      {0, 1, 2, 3} 5).faces ∧ t.card = 4} =
      ↑(Finset.univ.filter fun t : Finset (Fin 6) =>
        (t.Nonempty ∧ ¬ {0, 1, 2, 3} ⊆ t ∧ ¬ {4, 5} ⊆ t) ∧ t.card = 4) := by
    ext t
    refine ⟨fun h => Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨Finset.mem_univ t, (subdivision_on_tetrahedron t).1 h.1, h.2⟩), fun h => ?_⟩
    have h' := (Finset.mem_filter.1 (Finset.mem_coe.1 h)).2
    exact ⟨(subdivision_on_tetrahedron t).2 h'.1, h'.2⟩
  rw [h, Set.ncard_coe_finset]
  decide

/-- The boundary of the 4-simplex on the vertices `0, …, 4` of `Fin 6`, subdivided on the
tetrahedron `{0, 1, 2, 3}` with the new vertex `5`. -/
def tetrahedronSubdivision : PreAbstractSimplicialComplex (Fin 6) :=
  ((skeleton (Fin 5) 3).map Fin.castSucc).stellarSubdivisionB {0, 1, 2, 3} 5

/-- Subdivision of a 3-simplex: the tetrahedron is removed, and the cones over its four
triangles are tetrahedra of the subdivision (`tetrahedronSubdivision`). -/
theorem subdivision_on_tetrahedron_new_faces :
    ({0, 1, 2, 3} : Finset (Fin 6)) ∉ tetrahedronSubdivision.faces ∧
      ({5, 1, 2, 3} : Finset (Fin 6)) ∈ tetrahedronSubdivision.faces ∧
      ({0, 5, 2, 3} : Finset (Fin 6)) ∈ tetrahedronSubdivision.faces ∧
      ({0, 1, 5, 3} : Finset (Fin 6)) ∈ tetrahedronSubdivision.faces ∧
      ({0, 1, 2, 5} : Finset (Fin 6)) ∈ tetrahedronSubdivision.faces := by
  unfold tetrahedronSubdivision
  simp only [subdivision_on_tetrahedron]
  decide

/-- On the boundary of the 4-simplex the subdivision on the tetrahedron `{0, 1, 2, 3}` with the
new vertex `5` is the elementary move of order 3 along `{0, 1, 2, 3}` and `{5}`. -/
theorem subdivision_on_tetrahedron_eq_flip :
    ((skeleton (Fin 5) 3).map Fin.castSucc).Flippable {0, 1, 2, 3} {5} ∧
      tetrahedronSubdivision = ((skeleton (Fin 5) 3).map Fin.castSucc).flip {0, 1, 2, 3} {5} := by
  refine subdivision_on_maximal_face_eq_flip _ _ _
    (mem_faces_map_castSucc_skeleton.mpr (by decide)) ?_ fun t ht hst => ?_
  · exact fun h => absurd (mem_faces_map_castSucc_skeleton.mp h).2.2 (by decide)
  · exact (Finset.eq_of_subset_of_card_le hst
      ((mem_faces_map_castSucc_skeleton.mp ht).2.1.trans (by decide))).symm

/-- Subdivision of a 2-simplex in a 3-manifold: in the boundary of the 4-simplex on `0, …, 4`,
subdivided on the triangle `{0, 1, 2}` with new vertex `5`, the faces are the nonempty sets that
contain neither `{0, 1, 2}` nor `{3, 4, 5}`. -/
theorem subdivision_on_triangle (t : Finset (Fin 6)) :
    t ∈ (((skeleton (Fin 5) 3).map Fin.castSucc).stellarSubdivisionB {0, 1, 2} 5).faces ↔
      t.Nonempty ∧ ¬ {0, 1, 2} ⊆ t ∧ ¬ {3, 4, 5} ⊆ t := by
  change (t ∈ ((skeleton (Fin 5) 3).map Fin.castSucc).faces ∧ _) ∨
    (_ ∧ _ ∧ _ ∈ ((skeleton (Fin 5) 3).map Fin.castSucc).faces) ↔ _
  rw [mem_faces_map_castSucc_skeleton, mem_faces_map_castSucc_skeleton]
  revert t
  decide

/-- Subdivision of a 2-simplex replaces the two tetrahedra at the triangle by six: the
subdivided boundary of the 4-simplex has `5 - 2 + 6 = 9` tetrahedra. -/
theorem subdivision_on_triangle_count :
    {t | t ∈ (((skeleton (Fin 5) 3).map Fin.castSucc).stellarSubdivisionB
      {0, 1, 2} 5).faces ∧ t.card = 4}.ncard = 9 := by
  have h : {t | t ∈ (((skeleton (Fin 5) 3).map Fin.castSucc).stellarSubdivisionB
      {0, 1, 2} 5).faces ∧ t.card = 4} =
      ↑(Finset.univ.filter fun t : Finset (Fin 6) =>
        (t.Nonempty ∧ ¬ {0, 1, 2} ⊆ t ∧ ¬ {3, 4, 5} ⊆ t) ∧ t.card = 4) := by
    ext t
    refine ⟨fun h => Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨Finset.mem_univ t, (subdivision_on_triangle t).1 h.1, h.2⟩), fun h => ?_⟩
    have h' := (Finset.mem_filter.1 (Finset.mem_coe.1 h)).2
    exact ⟨(subdivision_on_triangle t).2 h'.1, h'.2⟩
  rw [h, Set.ncard_coe_finset]
  decide

/-- Subdivision of an edge: in the boundary of the 4-simplex on `0, …, 4`, subdivided on the
edge `{0, 1}` with new vertex `5`, the faces are the nonempty sets that contain neither `{0, 1}`
nor `{2, 3, 4, 5}`. -/
theorem subdivision_on_edge (t : Finset (Fin 6)) :
    t ∈ (((skeleton (Fin 5) 3).map Fin.castSucc).stellarSubdivisionB {0, 1} 5).faces ↔
      t.Nonempty ∧ ¬ {0, 1} ⊆ t ∧ ¬ {2, 3, 4, 5} ⊆ t := by
  change (t ∈ ((skeleton (Fin 5) 3).map Fin.castSucc).faces ∧ _) ∨
    (_ ∧ _ ∧ _ ∈ ((skeleton (Fin 5) 3).map Fin.castSucc).faces) ↔ _
  rw [mem_faces_map_castSucc_skeleton, mem_faces_map_castSucc_skeleton]
  revert t
  decide

/-- Subdivision of an edge replaces the three tetrahedra around it by six: the subdivided
boundary of the 4-simplex has `5 - 3 + 6 = 8` tetrahedra. -/
theorem subdivision_on_edge_count :
    {t | t ∈ (((skeleton (Fin 5) 3).map Fin.castSucc).stellarSubdivisionB
      {0, 1} 5).faces ∧ t.card = 4}.ncard = 8 := by
  have h : {t | t ∈ (((skeleton (Fin 5) 3).map Fin.castSucc).stellarSubdivisionB
      {0, 1} 5).faces ∧ t.card = 4} =
      ↑(Finset.univ.filter fun t : Finset (Fin 6) =>
        (t.Nonempty ∧ ¬ {0, 1} ⊆ t ∧ ¬ {2, 3, 4, 5} ⊆ t) ∧ t.card = 4) := by
    ext t
    refine ⟨fun h => Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨Finset.mem_univ t, (subdivision_on_edge t).1 h.1, h.2⟩), fun h => ?_⟩
    have h' := (Finset.mem_filter.1 (Finset.mem_coe.1 h)).2
    exact ⟨(subdivision_on_edge t).2 h'.1, h'.2⟩
  rw [h, Set.ncard_coe_finset]
  decide

/-- The boundary of the 4-simplex on `0, …, 4` inside `Fin 6` is a singular 3-manifold, and `5`
is not a vertex of it. -/
theorem sphere_isSingularManifold :
    ((skeleton (Fin 5) 3).map Fin.castSucc).IsSingularManifold ∧
      (5 : Fin 6) ∉ ((skeleton (Fin 5) 3).map Fin.castSucc).vertices :=
  ⟨(isSingularManifold_skeleton (by decide)).map (Fin.castSucc_injective 5), fun h =>
    (mem_faces_map_castSucc_skeleton.mp h).2.2 (Finset.mem_singleton_self _)⟩

/-- The three subdivisions of the boundary of the 4-simplex are singular 3-manifolds. -/
theorem subdivided_sphere_isSingularManifold :
    (((skeleton (Fin 5) 3).map Fin.castSucc).stellarSubdivisionB
        {0, 1, 2, 3} 5).IsSingularManifold ∧
      (((skeleton (Fin 5) 3).map Fin.castSucc).stellarSubdivisionB
        {0, 1, 2} 5).IsSingularManifold ∧
      (((skeleton (Fin 5) 3).map Fin.castSucc).stellarSubdivisionB {0, 1} 5).IsSingularManifold :=
  ⟨sphere_isSingularManifold.1.stellarSubdivisionB
      (mem_faces_map_castSucc_skeleton.mpr (by decide)) sphere_isSingularManifold.2,
    sphere_isSingularManifold.1.stellarSubdivisionB
      (mem_faces_map_castSucc_skeleton.mpr (by decide)) sphere_isSingularManifold.2,
    sphere_isSingularManifold.1.stellarSubdivisionB
      (mem_faces_map_castSucc_skeleton.mpr (by decide)) sphere_isSingularManifold.2⟩

/-! ### The induced orientation -/

/-- The orientation induced on a subdivision of an oriented singular 3-manifold on a face, with
a new vertex, is an orientation of the subdivision. -/
theorem stellarOrientation_isOrientation (K : PreAbstractSimplicialComplex V)
    (P : Set (Fin 4 → V)) (s : Finset V) (a : V) (hK : K.IsSingularManifold)
    (hP : K.IsOrientation P) (hs : s ∈ K.faces) (ha : a ∉ K.vertices) :
    (K.stellarSubdivisionB s a).IsOrientation (stellarOrientation P s a) :=
  hP.stellarOrientation hK hs ha

/-- The induced orderings are orderings of tetrahedra of the subdivision. -/
theorem stellarOrientation_members (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
    (s : Finset V) (a : V) (hP : ∀ v ∈ P, Function.Injective v ∧ Finset.univ.image v ∈ K.faces)
    (ha : a ∉ K.vertices) (w : Fin 4 → V) (hw : w ∈ stellarOrientation P s a) :
    Function.Injective w ∧ Finset.univ.image w ∈ (K.stellarSubdivisionB s a).faces :=
  injective_and_image_mem_of_mem_stellarOrientation hP ha hw

/-- An ordering without the new vertex is positive after the subdivision exactly when it was
positive before and its tetrahedron does not contain `s`. -/
theorem stellarOrientation_old (P : Set (Fin 4 → V)) (s : Finset V) (a : V) (w : Fin 4 → V)
    (haw : ∀ i, w i ≠ a) :
    w ∈ stellarOrientation P s a ↔ w ∈ P ∧ ¬ s ⊆ Finset.univ.image w := by
  refine ⟨?_, Or.inl⟩
  rintro (h | ⟨v, -, i, -, -, rfl⟩)
  · exact h
  · exact absurd (Function.update_self i a v) (haw i)

/-- On a vertex `v` the induced orientation only renames `v` as the new vertex. -/
theorem stellarOrientation_on_vertex (P : Set (Fin 4 → V)) (v a : V)
    (hinj : ∀ w ∈ P, Function.Injective w) (ha : ∀ w ∈ P, ∀ i, w i ≠ a) :
    stellarOrientation P {v} a = (fun w => Equiv.swap v a ∘ w) '' P :=
  stellarOrientation_singleton hinj fun w hw h => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    exact ha w hw i hi

/-- The induced orientation commutes with injective renamings of the vertices. -/
theorem stellarOrientation_renaming (P : Set (Fin 4 → V)) (f : V → W)
    (hf : Function.Injective f) (s : Finset V) (a : V) :
    stellarOrientation ((fun v => f ∘ v) '' P) (s.image f) (f a) =
      (fun w => f ∘ w) '' stellarOrientation P s a :=
  stellarOrientation_map P hf s a

/-- Every orientation of a subdivision of a singular 3-manifold on a face, with a new vertex,
is induced by exactly one orientation of the manifold. -/
theorem stellarOrientation_existsUnique (K : PreAbstractSimplicialComplex V) (s : Finset V)
    (a : V) (hK : K.IsSingularManifold) (hs : s ∈ K.faces) (ha : a ∉ K.vertices)
    (P' : Set (Fin 4 → V)) (hP' : (K.stellarSubdivisionB s a).IsOrientation P') :
    ∃! P : Set (Fin 4 → V), K.IsOrientation P ∧ stellarOrientation P s a = P' := by
  obtain ⟨P, hP, h⟩ := hP'.exists_stellarOrientation_eq hK.2.1 hs ha
  exact ⟨P, ⟨hP, h⟩, fun P₂ h₂ => Set.Subset.antisymm
    (h₂.1.subset_of_stellarOrientation_eq hP hs ha (h₂.2.trans h.symm))
    (hP.subset_of_stellarOrientation_eq h₂.1 hs ha (h.trans h₂.2.symm))⟩

/-- The boundary of the 4-simplex on `0, …, 4` inside `Fin 6` is oriented by the image of the
standard orientation. -/
theorem sphere_isOrientation :
    ((skeleton (Fin 5) 3).map Fin.castSucc).IsOrientation
      ((fun v => Fin.castSucc ∘ v) '' simplexBoundaryOrientation 4) :=
  isOrientation_skeleton.map (Fin.castSucc_injective 5)

/-- The orientation induced on the subdivision of the boundary of the 4-simplex on the triangle
`{0, 1, 2}` is an orientation of the subdivision. -/
theorem subdivided_sphere_isOrientation :
    (((skeleton (Fin 5) 3).map Fin.castSucc).stellarSubdivisionB {0, 1, 2} 5).IsOrientation
      (stellarOrientation ((fun v => Fin.castSucc ∘ v) '' simplexBoundaryOrientation 4)
        {0, 1, 2} (5 : Fin 6)) :=
  stellarOrientation_isOrientation _ _ _ _ sphere_isSingularManifold.1 sphere_isOrientation
    (mem_faces_map_castSucc_skeleton.mpr (by decide)) sphere_isSingularManifold.2

/-- The orientation induced by the standard orientation of the boundary of the 4-simplex on the
vertices `0, …, 4` of `Fin 6` on its subdivision on the triangle `{0, 1, 2}` with the new
vertex `5`. -/
def triangleOrientation : Set (Fin 4 → Fin 6) :=
  stellarOrientation ((fun v => Fin.castSucc ∘ v) '' simplexBoundaryOrientation 4) {0, 1, 2}
    (5 : Fin 6)

/-- Signs after the subdivision of the triangle `{0, 1, 2}` (`triangleOrientation`).  The
tetrahedron `(0, 1, 2, 3)` at the triangle is positive; replacing a vertex of the triangle by
the new vertex `5` gives the positive orderings `(5, 1, 2, 3)`, `(0, 5, 2, 3)` and
`(0, 1, 5, 3)`.  The ordering `(0, 1, 2, 5)`, in which the vertex opposite to the triangle is
replaced, is not positive, nor is the odd rearrangement `(1, 5, 2, 3)`; the removed tetrahedron
`(0, 1, 2, 3)` is no longer positive, and `(1, 2, 3, 4)`, away from the triangle, stays
positive. -/
theorem stellarOrientation_on_triangle :
    ![5, 1, 2, 3] ∈ triangleOrientation ∧ ![0, 5, 2, 3] ∈ triangleOrientation ∧
      ![0, 1, 5, 3] ∈ triangleOrientation ∧ ![0, 1, 2, 5] ∉ triangleOrientation ∧
      ![1, 5, 2, 3] ∉ triangleOrientation ∧ ![0, 1, 2, 3] ∉ triangleOrientation ∧
      ![1, 2, 3, 4] ∈ triangleOrientation := by
  unfold triangleOrientation
  have h4 : (![0, 1, 2, 3] : Fin 4 → Fin 5) ∈ simplexBoundaryOrientation 4 := by
    have h := (succAbove_mem_simplexBoundaryOrientation (4 : Fin 5)).mpr (by decide)
    have e : ((4 : Fin 5).succAbove : Fin 4 → Fin 5) = ![0, 1, 2, 3] := by decide
    rwa [e] at h
  have h0 : (![1, 2, 3, 4] : Fin 4 → Fin 5) ∈ simplexBoundaryOrientation 4 := by
    have h := (succAbove_mem_simplexBoundaryOrientation (0 : Fin 5)).mpr (by decide)
    have e : ((0 : Fin 5).succAbove : Fin 4 → Fin 5) = ![1, 2, 3, 4] := by decide
    rwa [e] at h
  have hP4 : (![0, 1, 2, 3] : Fin 4 → Fin 6) ∈
      (fun v : Fin 4 → Fin 5 => Fin.castSucc ∘ v) '' simplexBoundaryOrientation 4 :=
    ⟨_, h4, by decide⟩
  have hP0 : (![1, 2, 3, 4] : Fin 4 → Fin 6) ∈
      (fun v : Fin 4 → Fin 5 => Fin.castSucc ∘ v) '' simplexBoundaryOrientation 4 :=
    ⟨_, h0, by decide⟩
  have hor := subdivided_sphere_isOrientation
  have h5123 : ![5, 1, 2, 3] ∈ stellarOrientation
      ((fun v => Fin.castSucc ∘ v) '' simplexBoundaryOrientation 4) {0, 1, 2} (5 : Fin 6) :=
    Or.inr ⟨_, hP4, 0, by decide, by decide, by decide⟩
  refine ⟨h5123, Or.inr ⟨_, hP4, 1, by decide, by decide, by decide⟩,
    Or.inr ⟨_, hP4, 2, by decide, by decide, by decide⟩, fun h => ?_, fun h => ?_, fun h => ?_,
    Or.inl ⟨hP0, by decide⟩⟩
  · exact ((subdivision_on_triangle _).mp (hor.1 _ h).2).2.1 (by decide)
  · have hswap := (hor.comp_swap_mem_iff (v := ![5, 1, 2, 3]) (hor.1 _ h5123).1 (hor.1 _ h5123).2
      (i := 0) (j := 1) (by decide)).mp
    have e : (![5, 1, 2, 3] : Fin 4 → Fin 6) ∘ Equiv.swap 0 1 = ![1, 5, 2, 3] := by decide
    rw [e] at hswap
    exact hswap h h5123
  · exact ((subdivision_on_triangle _).mp (hor.1 _ h).2).2.1 (by decide)

/-! ### Oriented piecewise-linear homeomorphism -/

/-- Related pairs are oriented complexes. -/
theorem related_isOrientation (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
    (L : PreAbstractSimplicialComplex W) (Q : Set (Fin 4 → W))
    (h : IsPLInvariant.OrientedPLHomeomorphic K P L Q) : K.IsOrientation P ∧ L.IsOrientation Q :=
  ⟨h.1, h.2.1⟩

/-- Every oriented complex with countably many vertices is related to itself. -/
theorem related_refl (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
    (hP : K.IsOrientation P) (hK : K.vertices.Countable) :
    IsPLInvariant.OrientedPLHomeomorphic K P K P :=
  IsPLInvariant.OrientedPLHomeomorphic.refl hP hK

/-- The relation is symmetric. -/
theorem related_symm (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
    (L : PreAbstractSimplicialComplex W) (Q : Set (Fin 4 → W))
    (h : IsPLInvariant.OrientedPLHomeomorphic K P L Q) :
    IsPLInvariant.OrientedPLHomeomorphic L Q K P :=
  h.symm

/-- The relation is transitive. -/
theorem related_trans [DecidableEq U] (K : PreAbstractSimplicialComplex V)
    (P : Set (Fin 4 → V)) (L : PreAbstractSimplicialComplex W) (Q : Set (Fin 4 → W))
    (M : PreAbstractSimplicialComplex U) (R : Set (Fin 4 → U))
    (h1 : IsPLInvariant.OrientedPLHomeomorphic K P L Q)
    (h2 : IsPLInvariant.OrientedPLHomeomorphic L Q M R) :
    IsPLInvariant.OrientedPLHomeomorphic K P M R :=
  h1.trans h2

/-- Isomorphic oriented complexes are related: an oriented complex with countably many vertices
is related to each of its renamings by a map that is injective on the vertices. -/
theorem related_renaming (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
    (hP : K.IsOrientation P) (hK : K.vertices.Countable) (f : V → W)
    (hf : Set.InjOn f K.vertices) :
    IsPLInvariant.OrientedPLHomeomorphic K P (K.map f) ((fun v => f ∘ v) '' P) :=
  orientedPLHomeomorphic_map hP hK hf

/-- An oriented singular 3-manifold is related to each of its subdivisions on a face, with a new
vertex and the induced orientation. -/
theorem related_subdivision (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) (s : Finset V) (hs : s ∈ K.faces) (a : V)
    (ha : a ∉ K.vertices) :
    IsPLInvariant.OrientedPLHomeomorphic K P (K.stellarSubdivisionB s a)
      (stellarOrientation P s a) :=
  orientedPLHomeomorphic_stellarSubdivision hK hP hs ha

/-- The two ends of a stellar move that starts at a singular 3-manifold are related. -/
theorem related_of_isStellarMove (X Y : PreAbstractSimplicialComplex V × Set (Fin 4 → V))
    (h : IsStellarMoveB X Y) (hX : X.1.IsSingularManifold) :
    IsPLInvariant.OrientedPLHomeomorphic X.1 X.2 Y.1 Y.2 :=
  h.orientedPLHomeomorphic hX

/-- The boundary of the 4-simplex is related to its subdivision on a triangle. -/
theorem sphere_related_subdivision :
    IsPLInvariant.OrientedPLHomeomorphic (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4)
      (((skeleton (Fin 5) 3).map Fin.castSucc).stellarSubdivisionB {0, 1, 2} 5)
      (stellarOrientation ((fun v => Fin.castSucc ∘ v) '' simplexBoundaryOrientation 4)
        {0, 1, 2} (5 : Fin 6)) :=
  (related_renaming _ _ isOrientation_skeleton (Set.to_countable _) Fin.castSucc
    (Fin.castSucc_injective 5).injOn).trans
    (related_subdivision _ _ sphere_isSingularManifold.1 sphere_isOrientation _
      (mem_faces_map_castSucc_skeleton.mpr (by decide)) _ sphere_isSingularManifold.2)

/-- The boundary of the 4-simplex is related to itself with the opposite orientation: the
3-sphere has an orientation-reversing symmetry. -/
theorem sphere_mirror :
    IsPLInvariant.OrientedPLHomeomorphic (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4)
      (skeleton (Fin 5) 3) {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} :=
  orientedPLHomeomorphic_skeleton_opposite

/-- The relation sees the orientations: a triangulated lens space `L(3,1)` is not related to its
mirror image, the same complex with the opposite orientation. -/
theorem lens_not_related_mirror :
    ¬ IsPLInvariant.OrientedPLHomeomorphic
      LensThreeOne.triangulation.complex.toPreAbstractSimplicialComplex
      LensThreeOne.orientation.positiveOrderings
      LensThreeOne.triangulation.complex.toPreAbstractSimplicialComplex
      LensThreeOne.orientation.negSigns.positiveOrderings :=
  ComparisonTheorems.OrientedPL.Sanity.not_stellarEquivalent_lens_mirror

/-- Related complexes have faces of the same cardinalities: they have the same dimension. -/
theorem related_face_cardinalities (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
    (L : PreAbstractSimplicialComplex W) (Q : Set (Fin 4 → W))
    (h : IsPLInvariant.OrientedPLHomeomorphic K P L Q) (n : ℕ) :
    (∃ t ∈ K.faces, t.card = n) ↔ ∃ t ∈ L.faces, t.card = n :=
  h.exists_card_eq_iff n

/-- A complex related to a singular 3-manifold is a singular 3-manifold. -/
theorem related_isSingularManifold (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
    (L : PreAbstractSimplicialComplex W) (Q : Set (Fin 4 → W))
    (h : IsPLInvariant.OrientedPLHomeomorphic K P L Q) (hK : K.IsSingularManifold) :
    L.IsSingularManifold :=
  h.isSingularManifold hK

/-- For related pairs, one set of positive orderings is empty exactly when the other is. -/
theorem related_empty_iff (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
    (L : PreAbstractSimplicialComplex W) (Q : Set (Fin 4 → W))
    (h : IsPLInvariant.OrientedPLHomeomorphic K P L Q) : P = ∅ ↔ Q = ∅ :=
  h.eq_empty_iff

/-- The 3-sphere is not related to the 2-sphere: the boundary of the 4-simplex has a
tetrahedron, the boundary of the 3-simplex has none. -/
theorem sphere_not_related_two_sphere (Q : Set (Fin 4 → Fin 4)) :
    ¬ IsPLInvariant.OrientedPLHomeomorphic (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4)
      (skeleton (Fin 4) 2) Q := fun h => by
  obtain ⟨t, ht, h4⟩ :=
    (h.exists_card_eq_iff 4).mp ⟨{0, 1, 2, 3}, ⟨by decide, by decide⟩, by decide⟩
  have := ht.2
  omega

/-- The 3-sphere is not related to the 4-ball: the full 4-simplex has a face with five
vertices. -/
theorem sphere_not_related_four_ball (Q : Set (Fin 4 → Fin 5)) :
    ¬ IsPLInvariant.OrientedPLHomeomorphic (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4)
      (skeleton (Fin 5) 4) Q := fun h => by
  obtain ⟨t, ht, h5⟩ :=
    (h.exists_card_eq_iff 5).mpr ⟨Finset.univ, ⟨by decide, by decide⟩, by decide⟩
  have := ht.2
  omega

/-- The 3-sphere is not related to the 3-ball: the full tetrahedron is not a singular
3-manifold. -/
theorem sphere_not_related_three_ball (Q : Set (Fin 4 → Fin 4)) :
    ¬ IsPLInvariant.OrientedPLHomeomorphic (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4)
      (skeleton (Fin 4) 3) Q := fun h =>
  not_isSingularManifold_skeleton_of_card_eq_four (by decide)
    (h.isSingularManifold (isSingularManifold_skeleton (by decide)))

/-- The oriented 3-sphere is not related to the same complex with no positive ordering. -/
theorem sphere_not_related_empty_orientation :
    ¬ IsPLInvariant.OrientedPLHomeomorphic (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4)
      (skeleton (Fin 5) 3) ∅ := fun h => by
  have h0 := h.eq_empty_iff.mpr rfl
  have h4 := (succAbove_mem_simplexBoundaryOrientation (0 : Fin 5)).mpr (by decide)
  rw [h0] at h4
  exact h4

/-- The 3-sphere with no positive ordering is not related to itself: the empty set is not an
orientation of a complex that has a tetrahedron. -/
theorem sphere_empty_orientation_not_related :
    ¬ IsPLInvariant.OrientedPLHomeomorphic (skeleton (Fin 5) 3) ∅
      (skeleton (Fin 5) 3) ∅ := fun h => by
  have hv : Function.Injective (![0, 1, 2, 3] : Fin 4 → Fin 5) := by decide
  have hw : Function.Injective (![4, 1, 2, 3] : Fin 4 → Fin 5) := by decide
  have hface : ∀ v : Fin 4 → Fin 5, Function.Injective v →
      Finset.univ.image v ∈ (skeleton (Fin 5) 3).faces := fun v hv =>
    mem_faces_skeleton.mpr ⟨Finset.image_nonempty.mpr Finset.univ_nonempty,
      (Finset.card_image_of_injective _ hv).le.trans (by simp)⟩
  exact Set.notMem_empty _ ((h.1.2.2.1 _ _ hv (hface _ hv) hw (hface _ hw) (by decide)
    (by decide)).mpr (Set.notMem_empty _))

/-- Forgetting the orientations leaves the relation of Alexander's theorem: related complexes
are joined, after their vertices are renamed by natural numbers, by a chain of stellar
subdivisions on faces with new vertices, inverses of such subdivisions and renamings that are
injective on the vertices. -/
theorem related_forget_orientations (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
    (L : PreAbstractSimplicialComplex W) (Q : Set (Fin 4 → W))
    (h : IsPLInvariant.OrientedPLHomeomorphic K P L Q) :
    ∃ (f : V → ℕ) (g : W → ℕ), Set.InjOn f K.vertices ∧ Set.InjOn g L.vertices ∧
      Relation.EqvGen (fun X Y : PreAbstractSimplicialComplex ℕ =>
        (∃ s ∈ X.faces, ∃ a : ℕ, a ∉ X.vertices ∧ Y = X.stellarSubdivisionB s a) ∨
          ∃ φ : ℕ → ℕ, Set.InjOn φ X.vertices ∧ Y = X.map φ) (K.map f) (L.map g) :=
  h.exists_eqvGen

/-- Conversely, orientations follow such a chain: an oriented singular 3-manifold `(K, P)` is
related to `L` with some orientation of `L` exactly when `K` and `L` are joined by a chain of
stellar subdivisions, inverses of stellar subdivisions and renamings. -/
theorem related_some_orientation_iff (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
    (L : PreAbstractSimplicialComplex W) (hK : K.IsSingularManifold) (hP : K.IsOrientation P) :
    (∃ Q : Set (Fin 4 → W), IsPLInvariant.OrientedPLHomeomorphic K P L Q) ↔
      ∃ (f : V → ℕ) (g : W → ℕ), Set.InjOn f K.vertices ∧ Set.InjOn g L.vertices ∧
        Relation.EqvGen (fun X Y : PreAbstractSimplicialComplex ℕ =>
          (∃ s ∈ X.faces, ∃ a : ℕ, a ∉ X.vertices ∧ Y = X.stellarSubdivisionB s a) ∨
            ∃ φ : ℕ → ℕ, Set.InjOn φ X.vertices ∧ Y = X.map φ) (K.map f) (L.map g) :=
  exists_orientedPLHomeomorphic_iff hK hP

/-- Of two related complexes one is disconnected exactly when the other is.  A complex is
disconnected when a set `S` of points contains a vertex, misses a vertex, and contains each face
of which it contains a point. -/
theorem related_disconnected_iff (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
    (L : PreAbstractSimplicialComplex W) (Q : Set (Fin 4 → W))
    (h : IsPLInvariant.OrientedPLHomeomorphic K P L Q) :
    (∃ S : Set V, (∃ x ∈ K.vertices, x ∈ S) ∧ (∃ x ∈ K.vertices, x ∉ S) ∧
        ∀ t ∈ K.faces, ∀ x ∈ t, ∀ y ∈ t, x ∈ S → y ∈ S) ↔
      ∃ S : Set W, (∃ x ∈ L.vertices, x ∈ S) ∧ (∃ x ∈ L.vertices, x ∉ S) ∧
        ∀ t ∈ L.faces, ∀ x ∈ t, ∀ y ∈ t, x ∈ S → y ∈ S :=
  h.isDisconnected_iff

/-- Two disjoint copies of the boundary of the 4-simplex, on the vertices `Fin 5 ⊕ Fin 5`, form
a singular 3-manifold, oriented by the two copies of the standard orientation. -/
theorem two_spheres_isSingularManifold_and_isOrientation :
    ((skeleton (Fin 5) 3).map (Sum.inl : Fin 5 → Fin 5 ⊕ Fin 5) ⊔
        (skeleton (Fin 5) 3).map Sum.inr).IsSingularManifold ∧
      ((skeleton (Fin 5) 3).map (Sum.inl : Fin 5 → Fin 5 ⊕ Fin 5) ⊔
        (skeleton (Fin 5) 3).map Sum.inr).IsOrientation
        ((fun v => Sum.inl ∘ v) '' simplexBoundaryOrientation 4 ∪
          (fun v => Sum.inr ∘ v) '' simplexBoundaryOrientation 4) := by
  have hK : (skeleton (Fin 5) 3).IsSingularManifold := isSingularManifold_skeleton (by decide)
  constructor
  · refine (hK.map Sum.inl_injective).sup (hK.map Sum.inr_injective) ?_
    rintro _ ⟨t, ht, rfl⟩ ⟨u, -, h⟩
    obtain ⟨x, hx⟩ := (mem_faces_skeleton.mp ht).1
    have hmem : Sum.inl x ∈ u.image (Sum.inr : Fin 5 → Fin 5 ⊕ Fin 5) :=
      (show u.image Sum.inr = t.image Sum.inl from h) ▸ Finset.mem_image_of_mem _ hx
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hmem
    exact absurd hy Sum.inr_ne_inl
  · refine (isOrientation_skeleton.map Sum.inl_injective).sup
      (isOrientation_skeleton.map Sum.inr_injective) ?_
    rw [vertices_map, vertices_map]
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, hy⟩
    exact Sum.inr_ne_inl hy

/-- The 3-sphere is not related to the disjoint union of two 3-spheres, although both are
oriented singular 3-manifolds: any two vertices of the boundary of the 4-simplex span an edge,
while the union is disconnected. -/
theorem sphere_not_related_two_spheres :
    ¬ IsPLInvariant.OrientedPLHomeomorphic (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4)
      ((skeleton (Fin 5) 3).map (Sum.inl : Fin 5 → Fin 5 ⊕ Fin 5) ⊔
        (skeleton (Fin 5) 3).map Sum.inr)
      ((fun v => Sum.inl ∘ v) '' simplexBoundaryOrientation 4 ∪
        (fun v => Sum.inr ∘ v) '' simplexBoundaryOrientation 4) := fun h => by
  have hv : (skeleton (Fin 5) 3).vertices.Nonempty := ⟨0, ⟨by decide, by decide⟩⟩
  exact not_isDisconnected_skeleton (by decide)
    (h.isDisconnected_iff.mpr (isDisconnected_map_inl_sup_map_inr hv hv))

/-! ### Piecewise-linear homeomorphisms of the realisations -/

/-- Related complexes are piecewise-linearly homeomorphic as oriented polyhedra: for a complex
`(L, Q)` related to an oriented singular 3-manifold `(K, P)`, some piecewise-linear homeomorphism of
the standard realisations carries `P` to `Q`. -/
theorem related_homeomorphic (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
    (L : PreAbstractSimplicialComplex W) (Q : Set (Fin 4 → W)) (hK : K.IsSingularManifold)
    (h : IsPLInvariant.OrientedPLHomeomorphic K P L Q) :
    ∃ e : Geometry.SimplicialComplex.PLEquiv K.realization L.realization,
      FurtherNotions.OrientedPL.IsOrientationPreserving e P Q :=
  FurtherNotions.OrientedPL.exists_isOrientationPreserving hK h

/-- A piecewise-linear homeomorphism carries an orientation to at most one orientation. -/
theorem carried_orientation_unique (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
    (L : PreAbstractSimplicialComplex W) (Q Q' : Set (Fin 4 → W)) (hP : K.IsOrientation P)
    (hQ : L.IsOrientation Q) (hQ' : L.IsOrientation Q')
    (e : Geometry.SimplicialComplex.PLEquiv K.realization L.realization)
    (h : FurtherNotions.OrientedPL.IsOrientationPreserving e P Q)
    (h' : FurtherNotions.OrientedPL.IsOrientationPreserving e P Q') : Q = Q' :=
  h.unique hP hQ hQ' h'

/-! ### Piecewise-linear invariants of oriented singular 3-manifolds -/

universe u

/-- A quantity is a piecewise-linear invariant if it agrees on any two oriented singular
3-manifolds of which some piecewise-linear homeomorphism of the standard realisations carries the
one orientation to the other. -/
theorem invariant_of_homeomorphic {α : Type*}
    (F : ∀ (V : Type u) [LinearOrder V], PreAbstractSimplicialComplex V → Set (Fin 4 → V) → α)
    (hF : ∀ (V W : Type u) [LinearOrder V] [LinearOrder W] (K : PreAbstractSimplicialComplex V)
      (P : Set (Fin 4 → V)) (L : PreAbstractSimplicialComplex W) (Q : Set (Fin 4 → W)),
      K.IsSingularManifold → L.IsSingularManifold → K.IsOrientation P → L.IsOrientation Q →
        ∀ e : Geometry.SimplicialComplex.PLEquiv K.realization L.realization,
          FurtherNotions.OrientedPL.IsOrientationPreserving e P Q → F V K P = F W L Q) :
    IsPLInvariant F := fun V W _ _ K P L Q hK hL h => by
  obtain ⟨e, he⟩ := FurtherNotions.OrientedPL.exists_isOrientationPreserving hK h
  exact hF V W K P L Q hK hL h.1 h.2.1 e he

/-- An invariant does not change when the vertices of an oriented singular 3-manifold are
renamed by a map that is injective on them: isomorphic oriented singular 3-manifolds have the
same invariant, whatever the orders of their vertices. -/
theorem invariant_renaming {α : Type*}
    (F : ∀ (V : Type u) [LinearOrder V], PreAbstractSimplicialComplex V → Set (Fin 4 → V) → α)
    (hF : IsPLInvariant F) (V W : Type u) [LinearOrder V] [LinearOrder W]
    (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V)) (hK : K.IsSingularManifold)
    (hP : K.IsOrientation P) (f : V → W) (hf : Set.InjOn f K.vertices) :
    F W (K.map f) ((fun v => f ∘ v) '' P) = F V K P :=
  hF.map hK hP hf

/-- An invariant does not depend on the order of the vertices: it takes the same value when the
order is reversed. -/
theorem invariant_reverse_order {α : Type*}
    (F : ∀ (V : Type u) [LinearOrder V], PreAbstractSimplicialComplex V → Set (Fin 4 → V) → α)
    (hF : IsPLInvariant F) (V : Type u) [LinearOrder V] (K : PreAbstractSimplicialComplex V)
    (P : Set (Fin 4 → V)) (hK : K.IsSingularManifold) (hP : K.IsOrientation P) :
    F Vᵒᵈ (K.map OrderDual.toDual) ((fun v => OrderDual.toDual ∘ v) '' P) = F V K P :=
  hF.map hK hP OrderDual.toDual.injective.injOn

/-- An invariant does not change when an oriented singular 3-manifold is subdivided on a face,
with a new vertex and the induced orientation. -/
theorem invariant_subdivision {α : Type*}
    (F : ∀ (V : Type u) [LinearOrder V], PreAbstractSimplicialComplex V → Set (Fin 4 → V) → α)
    (hF : IsPLInvariant F) (V : Type u) [LinearOrder V] (K : PreAbstractSimplicialComplex V)
    (P : Set (Fin 4 → V)) (hK : K.IsSingularManifold) (hP : K.IsOrientation P) (s : Finset V)
    (hs : s ∈ K.faces) (a : V) (ha : a ∉ K.vertices) :
    F V (K.stellarSubdivisionB s a) (stellarOrientation P s a) = F V K P :=
  hF.stellarSubdivisionB hK hP hs ha

/-- To produce an invariant it suffices to show that the quantity is unaffected by renamings of
the vertices and by stellar subdivisions of oriented singular 3-manifolds. -/
theorem invariant_iff_renaming_and_subdivision {α : Type*}
    (F : ∀ (V : Type u) [LinearOrder V], PreAbstractSimplicialComplex V → Set (Fin 4 → V) → α) :
    IsPLInvariant F ↔
      (∀ (V W : Type u) [LinearOrder V] [LinearOrder W] (K : PreAbstractSimplicialComplex V)
          (P : Set (Fin 4 → V)) (f : V → W), K.IsSingularManifold → K.IsOrientation P →
          Set.InjOn f K.vertices → F W (K.map f) ((fun v => f ∘ v) '' P) = F V K P) ∧
        ∀ (V : Type u) [LinearOrder V] (K : PreAbstractSimplicialComplex V)
          (P : Set (Fin 4 → V)) (s : Finset V) (a : V), K.IsSingularManifold →
          K.IsOrientation P → s ∈ K.faces → a ∉ K.vertices →
          F V (K.stellarSubdivisionB s a) (stellarOrientation P s a) = F V K P :=
  isPLInvariant_iff

/-- To produce an invariant it suffices to show that the quantity is unaffected by renamings of
the vertices and by the elementary moves of oriented singular 3-manifolds: the flips that
replace the join of a simplex `s` with the boundary of a simplex `t` by the join of the boundary
of `s` with `t`, for `s` and `t` with five vertices in total, with the induced orientation. -/
theorem invariant_of_renaming_and_elementary_moves {α : Type*}
    (F : ∀ (V : Type u) [LinearOrder V], PreAbstractSimplicialComplex V → Set (Fin 4 → V) → α)
    (hmap : ∀ (V W : Type u) [LinearOrder V] [LinearOrder W]
      (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V)) (f : V → W),
      K.IsSingularManifold → K.IsOrientation P → Set.InjOn f K.vertices →
      F W (K.map f) ((fun v => f ∘ v) '' P) = F V K P)
    (hflip : ∀ (V : Type u) [LinearOrder V] (K : PreAbstractSimplicialComplex V)
      (P : Set (Fin 4 → V)) (s t : Finset V), K.IsSingularManifold → K.IsOrientation P →
      K.Flippable s t → s.card + t.card = 5 →
      F V (K.flip s t) (flipOrientation P s t) = F V K P) :
    IsPLInvariant F :=
  isPLInvariant_of_map_of_flip hmap hflip

/-- Only the values on oriented singular 3-manifolds, which are finite complexes, matter: of two
quantities that agree on them, one is an invariant exactly when the other is. -/
theorem invariant_congr {α : Type*}
    (F G : ∀ (V : Type u) [LinearOrder V], PreAbstractSimplicialComplex V → Set (Fin 4 → V) → α)
    (h : ∀ (V : Type u) [LinearOrder V] (K : PreAbstractSimplicialComplex V)
      (P : Set (Fin 4 → V)), K.faces.Finite → K.IsSingularManifold → K.IsOrientation P →
      F V K P = G V K P) :
    IsPLInvariant F ↔ IsPLInvariant G :=
  ⟨fun hF V W _ _ K P L Q hK hL hr =>
      (h V K P hK.1 hK hr.1).symm.trans
        ((hF V W K P L Q hK hL hr).trans (h W L Q hL.1 hL hr.2.1)),
    fun hG V W _ _ K P L Q hK hL hr =>
      (h V K P hK.1 hK hr.1).trans
        ((hG V W K P L Q hK hL hr).trans (h W L Q hL.1 hL hr.2.1).symm)⟩

/-- Invariants tell apart exactly the classes of oriented piecewise-linear homeomorphism: two
oriented singular 3-manifolds are related by an orientation-preserving piecewise-linear
homeomorphism, in its combinatorial form, exactly when every invariant with values in
propositions takes the same value on them. -/
theorem related_iff_forall_invariant (V W : Type u) [LinearOrder V] [LinearOrder W]
    (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
    (L : PreAbstractSimplicialComplex W) (Q : Set (Fin 4 → W)) (hK : K.IsSingularManifold)
    (hP : K.IsOrientation P) (hL : L.IsSingularManifold) :
    IsPLInvariant.OrientedPLHomeomorphic K P L Q ↔
      ∀ F : ∀ (U : Type u) [LinearOrder U], PreAbstractSimplicialComplex U →
        Set (Fin 4 → U) → Prop, IsPLInvariant F → (F V K P ↔ F W L Q) :=
  orientedPLHomeomorphic_iff_forall_isPLInvariant hK hP hL

/-- The dimension is an invariant: whether a complex has a face with `n` vertices. -/
theorem invariant_face_cardinality (n : ℕ) :
    IsPLInvariant (fun (V : Type u) (_ : LinearOrder V) (K : PreAbstractSimplicialComplex V)
      (_ : Set (Fin 4 → V)) => ∃ t ∈ K.faces, t.card = n) :=
  fun _ _ _ _ _ _ _ _ _ _ h => propext (h.exists_card_eq_iff n)

/-- Disconnectedness is an invariant.  A complex is disconnected when a set `S` of points
contains a vertex, misses a vertex, and contains each face of which it contains a point. -/
theorem invariant_disconnected :
    IsPLInvariant (fun (V : Type u) (_ : LinearOrder V) (K : PreAbstractSimplicialComplex V)
      (_ : Set (Fin 4 → V)) => ∃ S : Set V, (∃ x ∈ K.vertices, x ∈ S) ∧
        (∃ x ∈ K.vertices, x ∉ S) ∧ ∀ t ∈ K.faces, ∀ x ∈ t, ∀ y ∈ t, x ∈ S → y ∈ S) :=
  fun _ _ _ _ _ _ _ _ _ _ h => propext h.isDisconnected_iff

/-- The Euler number is an invariant: the number of faces with an odd number of vertices minus
the number of faces with an even number of vertices. -/
theorem invariant_euler_number :
    IsPLInvariant (fun (V : Type u) (_ : LinearOrder V) (K : PreAbstractSimplicialComplex V)
      (_ : Set (Fin 4 → V)) => ∑ᶠ t ∈ K.faces, (-1 : ℤ) ^ (t.card + 1)) :=
  isPLInvariant_finsum_faces

/-- The boundary of the 4-simplex subdivided on a triangle has Euler number zero, as the
boundary itself has: its `6` vertices, `15` edges, `18` triangles and `9` tetrahedra give
`6 - 15 + 18 - 9 = 0`. -/
theorem subdivision_on_triangle_euler_number :
    ∑ᶠ t ∈ (((skeleton (Fin 5) 3).map Fin.castSucc).stellarSubdivisionB {0, 1, 2} 5).faces,
      (-1 : ℤ) ^ (t.card + 1) = 0 := by
  rw [finsum_faces_eq_sum _ (fun t => t.Nonempty ∧ ¬ {0, 1, 2} ⊆ t ∧ ¬ {3, 4, 5} ⊆ t)
    subdivision_on_triangle]
  decide

/-- An invariant singles out the closed manifolds.  Some invariant with integer values, the
Euler number, vanishes on a singular 3-manifold with connected vertex links exactly when the
link of every vertex has Euler number two, as a 2-sphere has; here connected means that any two
vertices of the link are joined by a chain of edges of the link. -/
theorem exists_invariant_eq_zero_iff_vertex_links_spheres :
    ∃ F : ∀ (V : Type u) [LinearOrder V], PreAbstractSimplicialComplex V → Set (Fin 4 → V) → ℤ,
      IsPLInvariant F ∧ ∀ (V : Type u) [LinearOrder V] (K : PreAbstractSimplicialComplex V)
        (P : Set (Fin 4 → V)), K.IsSingularManifold →
        (∀ v ∈ K.vertices, ∀ a b, a ∈ (K.link {v}).vertices → b ∈ (K.link {v}).vertices →
          Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ (K.link {v}).faces) a b) →
        (F V K P = 0 ↔
          ∀ v ∈ K.vertices, ∑ᶠ t ∈ (K.link {v}).faces, (-1 : ℤ) ^ (t.card + 1) = 2) :=
  ⟨_, isPLInvariant_finsum_faces, fun _ _ _ _ hK hconn =>
    (hK.euler_nonneg_and_eq_zero_iff hconn).2⟩

/-- Of two related oriented singular 3-manifolds with connected vertex links, one has only
vertex links of Euler number two, as a closed 3-manifold has, exactly when the other has. -/
theorem related_vertex_links_spheres_iff (V W : Type u) [LinearOrder V] [LinearOrder W]
    (K : PreAbstractSimplicialComplex V) (P : Set (Fin 4 → V))
    (L : PreAbstractSimplicialComplex W) (Q : Set (Fin 4 → W)) (hK : K.IsSingularManifold)
    (hL : L.IsSingularManifold) (h : IsPLInvariant.OrientedPLHomeomorphic K P L Q)
    (hcK : ∀ v ∈ K.vertices, ∀ a b, a ∈ (K.link {v}).vertices → b ∈ (K.link {v}).vertices →
      Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ (K.link {v}).faces) a b)
    (hcL : ∀ v ∈ L.vertices, ∀ a b, a ∈ (L.link {v}).vertices → b ∈ (L.link {v}).vertices →
      Relation.ReflTransGen (fun x y => ({x, y} : Finset W) ∈ (L.link {v}).faces) a b) :
    (∀ v ∈ K.vertices, ∑ᶠ t ∈ (K.link {v}).faces, (-1 : ℤ) ^ (t.card + 1) = 2) ↔
      ∀ w ∈ L.vertices, ∑ᶠ t ∈ (L.link {w}).faces, (-1 : ℤ) ^ (t.card + 1) = 2 := by
  rw [← (hK.euler_nonneg_and_eq_zero_iff hcK).2, ← (hL.euler_nonneg_and_eq_zero_iff hcL).2,
    show (∑ᶠ s ∈ K.faces, (-1 : ℤ) ^ (s.card + 1)) = ∑ᶠ s ∈ L.faces, (-1 : ℤ) ^ (s.card + 1)
      from isPLInvariant_finsum_faces V W K P L Q hK hL h]

/-- The boundary of the 4-simplex has five tetrahedra. -/
theorem sphere_count :
    {t | t ∈ ((skeleton (Fin 5) 3).map Fin.castSucc).faces ∧ t.card = 4}.ncard = 5 := by
  have h : {t | t ∈ ((skeleton (Fin 5) 3).map Fin.castSucc).faces ∧ t.card = 4} =
      ↑(Finset.univ.filter fun t : Finset (Fin 6) =>
        (t.Nonempty ∧ t.card ≤ 3 + 1 ∧ Fin.last 5 ∉ t) ∧ t.card = 4) := by
    ext t
    refine ⟨fun h => Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨Finset.mem_univ t, mem_faces_map_castSucc_skeleton.1 h.1, h.2⟩), fun h => ?_⟩
    have h' := (Finset.mem_filter.1 (Finset.mem_coe.1 h)).2
    exact ⟨mem_faces_map_castSucc_skeleton.2 h'.1, h'.2⟩
  rw [h, Set.ncard_coe_finset]
  decide

/-- The number of tetrahedra is not an invariant: the boundary of the 4-simplex has five
tetrahedra, its subdivision on a triangle has nine. -/
theorem not_invariant_count :
    ¬ IsPLInvariant (fun (V : Type) (_ : LinearOrder V) (K : PreAbstractSimplicialComplex V)
      (_ : Set (Fin 4 → V)) => {t | t ∈ K.faces ∧ t.card = 4}.ncard) := fun hF => by
  have h := hF.stellarSubdivisionB sphere_isSingularManifold.1 sphere_isOrientation
    (s := {0, 1, 2}) (mem_faces_map_castSucc_skeleton.mpr (by decide)) sphere_isSingularManifold.2
  rw [sphere_count] at h
  have h9 := subdivision_on_triangle_count
  omega

/-- The number of vertices is not an invariant: a subdivision adds a vertex. -/
theorem not_invariant_card_vertices :
    ¬ IsPLInvariant (fun (V : Type) (_ : LinearOrder V) (K : PreAbstractSimplicialComplex V)
      (_ : Set (Fin 4 → V)) => K.vertices.ncard) := fun hF => by
  have h := hF.stellarSubdivisionB sphere_isSingularManifold.1 sphere_isOrientation
    (s := {0, 1, 2}) (mem_faces_map_castSucc_skeleton.mpr (by decide)) sphere_isSingularManifold.2
  have h6 : (((skeleton (Fin 5) 3).map Fin.castSucc).stellarSubdivisionB
      {0, 1, 2} 5).vertices = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    change ({x} : Finset (Fin 6)) ∈
      (((skeleton (Fin 5) 3).map Fin.castSucc).stellarSubdivisionB {0, 1, 2} 5).faces
    rw [subdivision_on_triangle]
    revert x
    decide
  have h5 : ((skeleton (Fin 5) 3).map Fin.castSucc).vertices = {x : Fin 6 | x ≠ 5} := by
    ext x
    change ({x} : Finset (Fin 6)) ∈ ((skeleton (Fin 5) 3).map Fin.castSucc).faces ↔ x ≠ 5
    rw [mem_faces_map_castSucc_skeleton]
    revert x
    decide
  have e5 : ({x : Fin 6 | x ≠ 5} : Set (Fin 6)) =
      ↑(Finset.univ.filter fun x : Fin 6 => x ≠ 5) := by
    ext x
    simp
  simp only [h6, h5, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  rw [e5, Set.ncard_coe_finset] at h
  revert h
  decide

/-- An invariant does not tell the 3-sphere from its mirror image: it takes the same value on
the boundary of the 4-simplex with its standard and with the opposite orientation. -/
theorem invariant_sphere_mirror {α : Type*}
    (F : ∀ (V : Type) [LinearOrder V], PreAbstractSimplicialComplex V → Set (Fin 4 → V) → α)
    (hF : IsPLInvariant F) :
    F (Fin 5) (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4) =
      F (Fin 5) (skeleton (Fin 5) 3)
        {v | Function.Injective v ∧ v ∉ simplexBoundaryOrientation 4} :=
  hF _ _ _ _ _ _ (isSingularManifold_skeleton (by decide))
    (isSingularManifold_skeleton (by decide)) orientedPLHomeomorphic_skeleton_opposite

/-- Invariants tell manifolds apart: some invariant takes different values on the 3-sphere and
on the disjoint union of two 3-spheres, here with its vertices renamed by `0, …, 9`. -/
theorem exists_invariant_sphere_ne_two_spheres :
    ∃ F : ∀ (V : Type) [LinearOrder V], PreAbstractSimplicialComplex V → Set (Fin 4 → V) → Prop,
      IsPLInvariant F ∧
        ¬ (F (Fin 5) (skeleton (Fin 5) 3) (simplexBoundaryOrientation 4) ↔
          F (Fin (5 + 5))
            (((skeleton (Fin 5) 3).map (Sum.inl : Fin 5 → Fin 5 ⊕ Fin 5) ⊔
              (skeleton (Fin 5) 3).map Sum.inr).map finSumFinEquiv)
            ((fun v => finSumFinEquiv ∘ v) '' ((fun v => Sum.inl ∘ v) ''
              simplexBoundaryOrientation 4 ∪ (fun v => Sum.inr ∘ v) ''
                simplexBoundaryOrientation 4))) := by
  refine ⟨_, invariant_disconnected, fun h => ?_⟩
  have hv : (skeleton (Fin 5) 3).vertices.Nonempty := ⟨0, ⟨by decide, by decide⟩⟩
  exact not_isDisconnected_skeleton (by decide) (h.mpr ((isDisconnected_map_iff
    finSumFinEquiv.injective.injOn).mpr (isDisconnected_map_inl_sup_map_inr hv hv)))

/-- The orientation counts: a triangulated lens space is not related to the same complex with the
opposite orientation. -/
theorem not_related_lens_mirror :
    ¬ IsPLInvariant.OrientedPLHomeomorphic
      LensThreeOne.triangulation.complex.toPreAbstractSimplicialComplex
      LensThreeOne.orientation.positiveOrderings
      LensThreeOne.triangulation.complex.toPreAbstractSimplicialComplex
      {v | Function.Injective v ∧ Finset.univ.image v ∈
          LensThreeOne.triangulation.complex.toPreAbstractSimplicialComplex.faces ∧
        v ∉ LensThreeOne.orientation.positiveOrderings} :=
  LensThreeOne.not_orientedPLHomeomorphic_opposite

/-- Some invariant takes different values on a triangulated lens space and on the same complex with
the opposite orientation. -/
theorem exists_invariant_lens_ne_mirror :
    ∃ F : ∀ (V : Type) [LinearOrder V], PreAbstractSimplicialComplex V → Set (Fin 4 → V) → Prop,
      IsPLInvariant F ∧
        ¬ (F _ LensThreeOne.triangulation.complex.toPreAbstractSimplicialComplex
              LensThreeOne.orientation.positiveOrderings ↔
            F _ LensThreeOne.triangulation.complex.toPreAbstractSimplicialComplex
              {v | Function.Injective v ∧ Finset.univ.image v ∈
                  LensThreeOne.triangulation.complex.toPreAbstractSimplicialComplex.faces ∧
                v ∉ LensThreeOne.orientation.positiveOrderings}) :=
  LensThreeOne.exists_isPLInvariant_not_iff_opposite

end PreAbstractSimplicialComplex.StellarSanity
