import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic
import Canon.Lemmas.SimplicialComplex.HalvedSegment
import Canon.Lemmas.SimplicialComplex.OnFinsuppMap
import Canon.Lemmas.SimplicialComplex.PLComposition
import Canon.Lemmas.SimplicialComplex.PLInverse
import Canon.Lemmas.SimplicialComplex.Points
import Canon.Lemmas.SimplicialComplex.SplitEdge
import Canon.Lemmas.SimplicialComplex.Triod
import Canon.PL.Map.Witnesses.HalfSpace
import Canon.SimplicialComplex.SingularManifold

/-!
# Tests for stars, links, piecewise linear maps, combinatorial balls, spheres and manifolds

Links: the description through the simplices that contain the given one, the star as the join of
the simplex with its link, the links of the empty set, of a set that is no face and of a maximal
face, links of links, the agreement with the link of an abstract complex
(`PreAbstractSimplicialComplex.link`) under the standard realisation, and the links of the
vertices and edges of a triangle and of its boundary.

Standard simplices and their boundaries: their faces, the number of faces, their polyhedra in
coordinates, and the cases of dimension `0`, `1` and `2`.

Piecewise linear maps: restrictions of affine maps; independence of the triangulation of the
polyhedron; composites; inverses of bijections; on a standard realisation the affine maps can be
taken linear; continuity; the map `|x₀ - x₁|` on the standard segment, which is piecewise linear
and not affine; the square of a coordinate, which is not piecewise linear; the agreement with
`PL.IsPLMap`.

Piecewise linear homeomorphisms: inverses; composites; piecewise linear bijections; complexes with
the same polyhedron; linear maps that are bijective on the polyhedra; homeomorphisms of the
polyhedra; complexes with finitely many points; the path with two edges and the standard segment.

Combinatorial balls and spheres: the standard simplices and their boundaries; the path with two
edges and the halved segment; the boundary of a triangle with an edge subdivided, a sphere with
four vertices; invariance under piecewise linear homeomorphisms; the form with one piecewise
linear bijection; balls and spheres of dimension `0`; the complex without faces, a point and two
points.

Simplicial maps and relabellings of the vertices as piecewise linear maps and homeomorphisms.

Combinatorial manifolds: dimensions `0` and `1`; the links of the vertices of a standard simplex
and of its boundary; the boundary of a standard simplex is a combinatorial manifold, the standard
simplex one with boundary; the segment, the path with two edges with its two kinds of vertex,
the boundary of a triangle and the triod.
-/

namespace Geometry.SimplicialComplex.BasicSanity

/-! ### Stars and links -/

section Link

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- The star of `s` consists of the faces of the simplices of `K` that contain `s`. -/
theorem mem_faces_star_iff_exists_subset (K : SimplicialComplex ℝ E) (s t : Finset E) :
    t ∈ (K.star s).faces ↔ t.Nonempty ∧ ∃ u ∈ K.faces, s ⊆ u ∧ t ⊆ u := by
  constructor
  · rintro ⟨ht, hu⟩
    exact ⟨K.nonempty_of_mem_faces ht, s ∪ t, hu, Finset.subset_union_left,
      Finset.subset_union_right⟩
  · rintro ⟨hne, u, hu, hsu, htu⟩
    exact ⟨K.down_closed hu htu hne,
      K.down_closed hu (Finset.union_subset hsu htu) (hne.mono Finset.subset_union_right)⟩

/-- The link of `s` consists of the faces of the star of `s` that have no vertex in `s`. -/
theorem mem_faces_link_iff_mem_faces_star (K : SimplicialComplex ℝ E) (s t : Finset E) :
    t ∈ (K.link s).faces ↔ t ∈ (K.star s).faces ∧ Disjoint s t :=
  ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩

/-- The link of `s` consists of the nonempty sets without a vertex in `s` that lie in a simplex
of `K` containing `s`. -/
theorem mem_faces_link_iff_exists_subset (K : SimplicialComplex ℝ E) (s t : Finset E) :
    t ∈ (K.link s).faces ↔ t.Nonempty ∧ Disjoint s t ∧ ∃ u ∈ K.faces, s ⊆ u ∧ t ⊆ u := by
  rw [mem_faces_link_iff_mem_faces_star, mem_faces_star_iff_exists_subset]
  tauto

/-- The star of a simplex `s` is the join of `s` with its link: its faces are the nonempty unions
of a subset of `s` with a face of the link or with the empty set. -/
theorem mem_faces_star_iff_exists_union (K : SimplicialComplex ℝ E) {s : Finset E}
    (hs : s ∈ K.faces) (t : Finset E) :
    t ∈ (K.star s).faces ↔
      t.Nonempty ∧ ∃ a b : Finset E, a ⊆ s ∧ (b = ∅ ∨ b ∈ (K.link s).faces) ∧ t = a ∪ b := by
  constructor
  · rintro ⟨ht, hst⟩
    refine ⟨K.nonempty_of_mem_faces ht, t ∩ s, t \ s, Finset.inter_subset_right, ?_, ?_⟩
    · rcases (t \ s).eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · refine Or.inr ⟨K.down_closed ht Finset.sdiff_subset h, Finset.disjoint_sdiff, ?_⟩
        rwa [Finset.union_sdiff_self_eq_union]
    · rw [Finset.union_comm, Finset.sdiff_union_inter]
  · rintro ⟨hne, a, b, has, hb, rfl⟩
    rcases hb with rfl | hb
    · rw [Finset.union_empty] at hne ⊢
      exact ⟨K.down_closed hs has hne, by rwa [Finset.union_eq_left.2 has]⟩
    · have hsb : s ∪ (a ∪ b) = s ∪ b := by
        rw [← Finset.union_assoc, Finset.union_eq_left.2 has]
      refine ⟨K.down_closed hb.2.2 (Finset.union_subset_union_left has) hne, ?_⟩
      rw [hsb]
      exact hb.2.2

/-- The join formula with the star written out: the faces of the simplices that contain the
simplex `s` are the nonempty unions of a subset of `s` with a face of the link of `s` or with the
empty set. -/
theorem exists_subset_iff_exists_union_link (K : SimplicialComplex ℝ E) {s : Finset E}
    (hs : s ∈ K.faces) (t : Finset E) :
    (t.Nonempty ∧ ∃ u ∈ K.faces, s ⊆ u ∧ t ⊆ u) ↔
      t.Nonempty ∧ ∃ a b : Finset E, a ⊆ s ∧ (b = ∅ ∨ b ∈ (K.link s).faces) ∧ t = a ∪ b := by
  rw [← mem_faces_star_iff_exists_subset, mem_faces_star_iff_exists_union K hs]

/-- The link is a subcomplex, and the set itself is never a face of its link. -/
theorem link_le_and_notMem (K : SimplicialComplex ℝ E) (s : Finset E) :
    K.link s ≤ K ∧ s ∉ (K.link s).faces := by
  refine ⟨fun t ht => ht.1, fun h => ?_⟩
  exact (K.nonempty_of_mem_faces h.1).ne_empty (Finset.disjoint_self_iff_empty s |>.1 h.2.1)

/-- The link of the empty set is the whole complex. -/
theorem link_empty (K : SimplicialComplex ℝ E) : K.link ∅ = K := by
  refine SimplicialComplex.ext (Set.ext fun t => ⟨fun h => h.1, fun h => ⟨h, ?_, ?_⟩⟩)
  · exact Finset.disjoint_empty_left t
  · rwa [Finset.empty_union]

/-- A nonempty set that is no face has the link without faces. -/
theorem faces_link_of_notMem (K : SimplicialComplex ℝ E) {s : Finset E} (hs : s.Nonempty)
    (hsK : s ∉ K.faces) : (K.link s).faces = ∅ := by
  ext t
  simp only [Set.mem_empty_iff_false, iff_false]
  exact fun h => hsK (K.down_closed h.2.2 Finset.subset_union_left hs)

/-- The link of a simplex has no faces exactly when the simplex is maximal. -/
theorem faces_link_eq_empty_iff_mem_facets (K : SimplicialComplex ℝ E) {s : Finset E}
    (hs : s ∈ K.faces) : (K.link s).faces = ∅ ↔ s ∈ K.facets := by
  rw [mem_facets]
  constructor
  · intro h
    refine ⟨hs, fun u hu hsu => ?_⟩
    by_contra hne
    have hne' : (u \ s).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset]
      exact fun hus => hne (Finset.Subset.antisymm hsu hus)
    have hmem : u \ s ∈ (K.link s).faces :=
      ⟨K.down_closed hu Finset.sdiff_subset hne', Finset.disjoint_sdiff, by
        rwa [Finset.union_sdiff_of_subset hsu]⟩
    rw [h] at hmem
    exact hmem
  · rintro ⟨-, hmax⟩
    ext t
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨ht, hd, hu⟩
    have hts : t ⊆ s := by
      have h := hmax (s ∪ t) hu Finset.subset_union_left
      exact h ▸ Finset.subset_union_right
    exact (K.nonempty_of_mem_faces ht).ne_empty
      (Finset.disjoint_self_iff_empty t |>.1 (hd.mono_left hts))

/-- Links of links: for a face `t` of the link of `s`, the link of `t` in the link of `s` is the
link of `s ∪ t`. -/
theorem link_link (K : SimplicialComplex ℝ E) {s t : Finset E} (ht : t ∈ (K.link s).faces) :
    (K.link s).link t = K.link (s ∪ t) := by
  refine SimplicialComplex.ext (Set.ext fun u => ⟨?_, ?_⟩)
  · rintro ⟨⟨hu, hsu, -⟩, htu, -, -, hK⟩
    exact ⟨hu, Finset.disjoint_union_left.2 ⟨hsu, htu⟩, by rwa [Finset.union_assoc]⟩
  · rintro ⟨hu, hd, hK⟩
    obtain ⟨hsu, htu⟩ := Finset.disjoint_union_left.1 hd
    have hne : u.Nonempty := K.nonempty_of_mem_faces hu
    rw [Finset.union_assoc] at hK
    refine ⟨⟨hu, hsu, K.down_closed hK ?_ (hne.mono Finset.subset_union_right)⟩, htu,
      K.down_closed hK Finset.subset_union_right (hne.mono Finset.subset_union_right),
      Finset.disjoint_union_right.2 ⟨ht.2.1, hsu⟩, hK⟩
    exact Finset.union_subset_union_right Finset.subset_union_right

/-- The link of a geometric complex is the link of its underlying abstract complex in the sense
of `PreAbstractSimplicialComplex.link`. -/
theorem toPreAbstractSimplicialComplex_link (K : SimplicialComplex ℝ E) (s : Finset E) :
    (K.link s).toPreAbstractSimplicialComplex = K.toPreAbstractSimplicialComplex.link s := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ⟨?_, ?_⟩)
  · rintro ⟨ht, hd, hu⟩
    exact ⟨K.nonempty_of_mem_faces ht, hd.symm, by rwa [Finset.union_comm]⟩
  · rintro ⟨hne, hd, hu⟩
    exact ⟨K.down_closed hu Finset.subset_union_left hne, hd.symm, by rwa [Finset.union_comm]⟩

end Link

section Realisation

variable {ι : Type*} [DecidableEq ι]

/-- Under the standard realisation of an abstract complex `P`, the link of the simplex with
vertex set `c` is the standard realisation of the abstract link of `c` in `P`. -/
theorem link_onFinsupp (P : PreAbstractSimplicialComplex ι) (c : Finset ι) :
    (onFinsupp (𝕜 := ℝ) P).link (c.image fun i => Finsupp.single i (1 : ℝ)) =
      onFinsupp (P.link c) := by
  refine SimplicialComplex.ext (Set.ext fun t => ⟨?_, ?_⟩)
  · rintro ⟨ht, hd, hu⟩
    obtain ⟨u, hu', rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht
    rw [← Finset.image_union, image_single_mem_faces_onFinsupp] at hu
    rw [Finset.disjoint_image single_one_injective] at hd
    exact (image_single_mem_faces_onFinsupp _ u).2
      ⟨(P.isRelLowerSet_faces hu').1, hd.symm, by rwa [Finset.union_comm]⟩
  · intro ht
    obtain ⟨u, ⟨hne, hd, hu⟩, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht
    refine ⟨(image_single_mem_faces_onFinsupp P u).2
      ((P.isRelLowerSet_faces hu).2 Finset.subset_union_left hne), ?_, ?_⟩
    · rw [Finset.disjoint_image single_one_injective]
      exact hd.symm
    · rw [← Finset.image_union, image_single_mem_faces_onFinsupp, Finset.union_comm]
      exact hu

/-- In the standard realisation of `P`, a set of basis vectors is a face of the link of the
simplex with vertex set `c` exactly when its index set is a face of `P` that does not meet `c`
and whose union with `c` is a face of `P`. -/
theorem image_single_mem_faces_link_onFinsupp (P : PreAbstractSimplicialComplex ι)
    (c u : Finset ι) :
    (u.image fun i => Finsupp.single i (1 : ℝ)) ∈
        ((onFinsupp (𝕜 := ℝ) P).link (c.image fun i => Finsupp.single i (1 : ℝ))).faces ↔
      u ∈ P.faces ∧ Disjoint c u ∧ c ∪ u ∈ P.faces := by
  show _ ∈ (onFinsupp (𝕜 := ℝ) P).faces ∧ Disjoint _ _ ∧ _ ∪ _ ∈ (onFinsupp (𝕜 := ℝ) P).faces ↔ _
  rw [← Finset.image_union, image_single_mem_faces_onFinsupp, image_single_mem_faces_onFinsupp,
    Finset.disjoint_image single_one_injective]

/-- The faces of the link of the simplex with vertex set `c` in the standard realisation of
`P`, listed by their index sets. -/
theorem faces_link_onFinsupp (P : PreAbstractSimplicialComplex ι) (c : Finset ι) :
    ((onFinsupp (𝕜 := ℝ) P).link (c.image fun i => Finsupp.single i (1 : ℝ))).faces =
      (fun u : Finset ι => u.image fun i => Finsupp.single i (1 : ℝ)) ''
        {u | u ∈ P.faces ∧ Disjoint c u ∧ c ∪ u ∈ P.faces} := by
  ext t
  constructor
  · intro ht
    obtain ⟨u, -, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht.1
    exact ⟨u, (image_single_mem_faces_link_onFinsupp P c u).1 ht, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact (image_single_mem_faces_link_onFinsupp P c u).2 hu

end Realisation

/-! ### The standard simplex and its boundary -/

section Standard

/-- A set of basis vectors is a face of the standard simplex exactly when it is nonempty. -/
theorem image_single_mem_faces_stdSimplex (n : ℕ) (u : Finset (Fin (n + 1))) :
    (u.image fun i => Finsupp.single i (1 : ℝ)) ∈ (stdSimplex n).faces ↔ u.Nonempty :=
  image_single_mem_faces_onFinsupp _ u

/-- A set of basis vectors is a face of the boundary of the standard simplex exactly when it is
nonempty and not the set of all of them. -/
theorem image_single_mem_faces_stdSimplexBoundary (n : ℕ) (u : Finset (Fin (n + 1))) :
    (u.image fun i => Finsupp.single i (1 : ℝ)) ∈ (stdSimplexBoundary n).faces ↔
      u.Nonempty ∧ u ≠ Finset.univ :=
  image_single_mem_faces_onFinsupp _ u

/-- The faces of the boundary of the standard simplex are the faces of the standard simplex
other than the one spanned by all vertices. -/
theorem faces_stdSimplexBoundary (n : ℕ) :
    (stdSimplexBoundary n).faces =
      (stdSimplex n).faces \ {Finset.univ.image fun i => Finsupp.single i (1 : ℝ)} := by
  ext t
  constructor
  · intro ht
    obtain ⟨u, hu, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht
    refine ⟨(image_single_mem_faces_stdSimplex n u).2 hu.1, fun h => hu.2 ?_⟩
    exact Finset.image_injective single_one_injective (Set.mem_singleton_iff.1 h)
  · rintro ⟨ht, hne⟩
    obtain ⟨u, hu, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht
    refine (image_single_mem_faces_stdSimplexBoundary n u).2 ⟨hu, ?_⟩
    rintro rfl
    exact hne rfl

/-- The standard simplex has `2 ^ (n + 1) - 1` faces. -/
theorem ncard_faces_stdSimplex (n : ℕ) : (stdSimplex n).faces.ncard = 2 ^ (n + 1) - 1 := by
  have h : (stdSimplex n).faces =
      (fun u : Finset (Fin (n + 1)) => u.image fun i => Finsupp.single i (1 : ℝ)) ''
        ((Finset.univ.powerset.erase ∅ : Finset (Finset (Fin (n + 1)))) : Set _) := by
    rw [show stdSimplex n = onFinsupp ⊤ from rfl, faces_onFinsupp]
    congr 1
    ext u
    simp only [Finset.coe_erase, Finset.coe_powerset, Set.mem_sdiff, Set.mem_preimage,
      Set.mem_powerset_iff, Finset.coe_subset, Finset.subset_univ, true_and,
      Set.mem_singleton_iff, ← Finset.nonempty_iff_ne_empty]
    rfl
  rw [h, Set.ncard_image_of_injective _ (Finset.image_injective single_one_injective),
    Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.empty_mem_powerset _),
    Finset.card_powerset, Finset.card_univ, Fintype.card_fin]

/-- The boundary of the standard `n`-simplex has `2 ^ (n + 1) - 2` faces. -/
theorem ncard_faces_stdSimplexBoundary (n : ℕ) :
    (stdSimplexBoundary n).faces.ncard = 2 ^ (n + 1) - 2 := by
  have hmem : (Finset.univ.image fun i : Fin (n + 1) => Finsupp.single i (1 : ℝ)) ∈
      (stdSimplex n).faces :=
    (image_single_mem_faces_stdSimplex n _).2 Finset.univ_nonempty
  rw [faces_stdSimplexBoundary, Set.ncard_sdiff_singleton_of_mem hmem, ncard_faces_stdSimplex]
  rfl

/-- The standard simplex and its boundary have finitely many faces. -/
theorem finite_faces_stdSimplex_and_boundary (n : ℕ) :
    (stdSimplex n).faces.Finite ∧ (stdSimplexBoundary n).faces.Finite :=
  ⟨finite_faces_onFinsupp _, finite_faces_onFinsupp _⟩

/-- The boundary of the standard `0`-simplex has no faces. -/
theorem faces_stdSimplexBoundary_zero : (stdSimplexBoundary 0).faces = ∅ := by
  ext t
  simp only [Set.mem_empty_iff_false, iff_false]
  intro ht
  obtain ⟨u, hu, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht
  exact (by decide : ∀ u : Finset (Fin 1), ¬ (u.Nonempty ∧ u ≠ Finset.univ)) u hu

/-- The boundary of the standard `1`-simplex consists of its two vertices. -/
theorem faces_stdSimplexBoundary_one :
    (stdSimplexBoundary 1).faces = {{Finsupp.single 0 1}, {Finsupp.single 1 1}} := by
  ext t
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro ht
    obtain ⟨u, hu, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht
    rcases (by decide : ∀ u : Finset (Fin 2), u.Nonempty ∧ u ≠ Finset.univ → u = {0} ∨ u = {1})
      u hu with rfl | rfl
    · exact Or.inl (Finset.image_singleton _ _)
    · exact Or.inr (Finset.image_singleton _ _)
  · rintro (rfl | rfl)
    · rw [← Finset.image_singleton (fun i : Fin 2 => Finsupp.single i (1 : ℝ)) 0]
      exact (image_single_mem_faces_stdSimplexBoundary 1 {0}).2 (by decide)
    · rw [← Finset.image_singleton (fun i : Fin 2 => Finsupp.single i (1 : ℝ)) 1]
      exact (image_single_mem_faces_stdSimplexBoundary 1 {1}).2 (by decide)

/-- The polyhedron of the standard simplex: the vectors with nonnegative coordinates of sum
`1`. -/
theorem mem_space_stdSimplex (n : ℕ) (y : Fin (n + 1) →₀ ℝ) :
    y ∈ (stdSimplex n).space ↔ (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 := by
  rw [show stdSimplex n = onFinsupp ⊤ from rfl]
  constructor
  · exact sum_eq_one_of_mem_space_onFinsupp
  · rintro ⟨h0, h1⟩
    exact (mem_space_onFinsupp _ y).2
      ⟨Finset.univ, Finset.univ_nonempty, h0, h1, fun i hi => absurd (Finset.mem_univ i) hi⟩

/-- The polyhedron of the boundary of the standard simplex: the points of the standard simplex
with at least one coordinate equal to zero. -/
theorem mem_space_stdSimplexBoundary (n : ℕ) (y : Fin (n + 1) →₀ ℝ) :
    y ∈ (stdSimplexBoundary n).space ↔ (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∃ k, y k = 0 := by
  constructor
  · intro hy
    obtain ⟨h0, h1⟩ := sum_eq_one_of_mem_space_onFinsupp hy
    obtain ⟨s, ⟨-, hs⟩, -, -, hzero⟩ := (mem_space_onFinsupp _ y).1 hy
    refine ⟨h0, h1, ?_⟩
    by_contra hne
    push Not at hne
    exact hs (Finset.eq_univ_iff_forall.2 fun k => by_contra fun hk => hne k (hzero k hk))
  · rintro ⟨h0, h1, k, hk⟩
    have hsum : ∑ i ∈ Finset.univ.erase k, y i = 1 := by
      rw [← h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hk, zero_add]
    refine (mem_space_onFinsupp _ y).2 ⟨Finset.univ.erase k, ⟨?_, ?_⟩, h0, hsum, fun i hi => ?_⟩
    · by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hsum
      exact zero_ne_one hsum
    · exact fun h => Finset.notMem_erase k _ (h ▸ Finset.mem_univ k)
    · have hik : i = k := by
        by_contra h
        exact hi (Finset.mem_erase.2 ⟨h, Finset.mem_univ i⟩)
      rw [hik, hk]

/-- The barycentre of the standard simplex lies in the simplex and not in its boundary. -/
theorem barycentre_mem_space_stdSimplex_and_notMem (n : ℕ) :
    (Finsupp.equivFunOnFinite.symm fun _ : Fin (n + 1) => (1 / (n + 1 : ℝ))) ∈
        (stdSimplex n).space ∧
      (Finsupp.equivFunOnFinite.symm fun _ : Fin (n + 1) => (1 / (n + 1 : ℝ))) ∉
        (stdSimplexBoundary n).space := by
  have hpos : (0 : ℝ) < n + 1 := by positivity
  constructor
  · rw [mem_space_stdSimplex]
    refine ⟨fun i => ?_, ?_⟩
    · rw [Finsupp.coe_equivFunOnFinite_symm]
      positivity
    · simp only [Finsupp.coe_equivFunOnFinite_symm, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
  · rw [mem_space_stdSimplexBoundary]
    rintro ⟨-, -, k, hk⟩
    rw [Finsupp.coe_equivFunOnFinite_symm] at hk
    have hne : (1 : ℝ) / (n + 1) ≠ 0 := by positivity
    exact hne hk

end Standard

/-! ### Links in a triangle and in its boundary -/

section Triangle

/-- In the standard simplex, a set of basis vectors is a face of the link of the face with
vertex set `c` exactly when it is nonempty and its index set does not meet `c`. -/
theorem image_single_mem_faces_link_stdSimplex (n : ℕ) (c u : Finset (Fin (n + 1))) :
    (u.image fun i => Finsupp.single i (1 : ℝ)) ∈
        ((stdSimplex n).link (c.image fun i => Finsupp.single i (1 : ℝ))).faces ↔
      u.Nonempty ∧ Disjoint c u := by
  refine (image_single_mem_faces_link_onFinsupp _ c u).trans ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ?_⟩
  exact ⟨h.1, h.2, h.1.mono Finset.subset_union_right⟩

/-- In the boundary of the standard simplex, a set of basis vectors is a face of the link of the
face with vertex set `c` exactly when it is nonempty, its index set does not meet `c`, and
together with `c` it does not give all vertices. -/
theorem image_single_mem_faces_link_stdSimplexBoundary (n : ℕ) (c u : Finset (Fin (n + 1))) :
    (u.image fun i => Finsupp.single i (1 : ℝ)) ∈
        ((stdSimplexBoundary n).link (c.image fun i => Finsupp.single i (1 : ℝ))).faces ↔
      u.Nonempty ∧ Disjoint c u ∧ c ∪ u ≠ Finset.univ := by
  refine (image_single_mem_faces_link_onFinsupp _ c u).trans
    ⟨fun h => ⟨h.1.1, h.2.1, h.2.2.2⟩, fun h => ?_⟩
  refine ⟨⟨h.1, fun hu => h.2.2 ?_⟩, h.2.1, h.1.mono Finset.subset_union_right, h.2.2⟩
  rw [hu]
  exact Finset.univ_subset_iff.1 Finset.subset_union_right

/-- In the boundary of a triangle the link of a vertex consists of the two other vertices. -/
theorem faces_link_vertex_stdSimplexBoundary_two :
    ((stdSimplexBoundary 2).link {Finsupp.single 0 1}).faces =
      {{Finsupp.single 1 1}, {Finsupp.single 2 1}} := by
  rw [← Finset.image_singleton (fun i : Fin 3 => Finsupp.single i (1 : ℝ)) 0]
  ext t
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro ht
    obtain ⟨u, -, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht.1
    rcases (by decide : ∀ u : Finset (Fin 3),
        u.Nonempty ∧ Disjoint {0} u ∧ {0} ∪ u ≠ Finset.univ → u = {1} ∨ u = {2}) u
      ((image_single_mem_faces_link_stdSimplexBoundary 2 {0} u).1 ht) with rfl | rfl
    · exact Or.inl (Finset.image_singleton _ _)
    · exact Or.inr (Finset.image_singleton _ _)
  · rintro (rfl | rfl)
    · rw [← Finset.image_singleton (fun i : Fin 3 => Finsupp.single i (1 : ℝ)) 1]
      exact (image_single_mem_faces_link_stdSimplexBoundary 2 {0} {1}).2 (by decide)
    · rw [← Finset.image_singleton (fun i : Fin 3 => Finsupp.single i (1 : ℝ)) 2]
      exact (image_single_mem_faces_link_stdSimplexBoundary 2 {0} {2}).2 (by decide)

/-- In the boundary of a triangle the link of an edge has no faces: the edge is maximal. -/
theorem faces_link_edge_stdSimplexBoundary_two :
    ((stdSimplexBoundary 2).link {Finsupp.single 0 1, Finsupp.single 1 1}).faces = ∅ := by
  have h : ({Finsupp.single 0 1, Finsupp.single 1 1} : Finset (Fin 3 →₀ ℝ)) =
      ({0, 1} : Finset (Fin 3)).image fun i => Finsupp.single i (1 : ℝ) := by
    rw [Finset.image_insert, Finset.image_singleton]
  rw [h]
  ext t
  simp only [Set.mem_empty_iff_false, iff_false]
  intro ht
  obtain ⟨u, -, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht.1
  exact (by decide : ∀ u : Finset (Fin 3),
    ¬ (u.Nonempty ∧ Disjoint {0, 1} u ∧ {0, 1} ∪ u ≠ Finset.univ)) u
    ((image_single_mem_faces_link_stdSimplexBoundary 2 {0, 1} u).1 ht)

/-- In a triangle the link of a vertex is the opposite edge with its two ends. -/
theorem faces_link_vertex_stdSimplex_two :
    ((stdSimplex 2).link {Finsupp.single 0 1}).faces =
      {{Finsupp.single 1 1}, {Finsupp.single 2 1}, {Finsupp.single 1 1, Finsupp.single 2 1}} := by
  rw [← Finset.image_singleton (fun i : Fin 3 => Finsupp.single i (1 : ℝ)) 0]
  ext t
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro ht
    obtain ⟨u, -, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht.1
    rcases (by decide : ∀ u : Finset (Fin 3),
        u.Nonempty ∧ Disjoint {0} u → u = {1} ∨ u = {2} ∨ u = {1, 2}) u
      ((image_single_mem_faces_link_stdSimplex 2 {0} u).1 ht) with rfl | rfl | rfl
    · exact Or.inl (Finset.image_singleton _ _)
    · exact Or.inr (Or.inl (Finset.image_singleton _ _))
    · refine Or.inr (Or.inr ?_)
      rw [Finset.image_insert, Finset.image_singleton]
  · rintro (rfl | rfl | rfl)
    · rw [← Finset.image_singleton (fun i : Fin 3 => Finsupp.single i (1 : ℝ)) 1]
      exact (image_single_mem_faces_link_stdSimplex 2 {0} {1}).2 (by decide)
    · rw [← Finset.image_singleton (fun i : Fin 3 => Finsupp.single i (1 : ℝ)) 2]
      exact (image_single_mem_faces_link_stdSimplex 2 {0} {2}).2 (by decide)
    · have h : ({Finsupp.single 1 1, Finsupp.single 2 1} : Finset (Fin 3 →₀ ℝ)) =
          ({1, 2} : Finset (Fin 3)).image fun i => Finsupp.single i (1 : ℝ) := by
        rw [Finset.image_insert, Finset.image_singleton]
      rw [h]
      exact (image_single_mem_faces_link_stdSimplex 2 {0} {1, 2}).2 (by decide)

/-- In a triangle the link of an edge is the opposite vertex. -/
theorem faces_link_edge_stdSimplex_two :
    ((stdSimplex 2).link {Finsupp.single 0 1, Finsupp.single 1 1}).faces =
      {{Finsupp.single 2 1}} := by
  have h : ({Finsupp.single 0 1, Finsupp.single 1 1} : Finset (Fin 3 →₀ ℝ)) =
      ({0, 1} : Finset (Fin 3)).image fun i => Finsupp.single i (1 : ℝ) := by
    rw [Finset.image_insert, Finset.image_singleton]
  rw [h]
  ext t
  simp only [Set.mem_singleton_iff]
  constructor
  · intro ht
    obtain ⟨u, -, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht.1
    rw [(by decide : ∀ u : Finset (Fin 3), u.Nonempty ∧ Disjoint {0, 1} u → u = {2}) u
      ((image_single_mem_faces_link_stdSimplex 2 {0, 1} u).1 ht)]
    exact Finset.image_singleton _ _
  · rintro rfl
    rw [← Finset.image_singleton (fun i : Fin 3 => Finsupp.single i (1 : ℝ)) 2]
    exact (image_single_mem_faces_link_stdSimplex 2 {0, 1} {2}).2 (by decide)

/-- The link of the top face of the standard simplex has no faces. -/
theorem faces_link_univ_stdSimplex (n : ℕ) :
    ((stdSimplex n).link (Finset.univ.image fun i => Finsupp.single i (1 : ℝ))).faces = ∅ := by
  ext t
  simp only [Set.mem_empty_iff_false, iff_false]
  intro ht
  obtain ⟨u, -, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht.1
  obtain ⟨hne, hd⟩ := (image_single_mem_faces_link_stdSimplex n Finset.univ u).1 ht
  exact hne.ne_empty (Finset.disjoint_self_iff_empty u |>.1 (hd.mono_left (Finset.subset_univ u)))

end Triangle

open Set

/-! ### Piecewise linear maps -/

section PLMap

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

/-- The restriction of an affine map to the polyhedron of a complex with finitely many faces is
piecewise linear. -/
theorem isPLMap_affineMap (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E →ᵃ[ℝ] F) :
    K.IsPLMap fun x : K.space => g x :=
  ⟨hK, K, hK, rfl, fun _ _ => ⟨g, fun _ _ => rfl⟩⟩

/-- A complex that carries a piecewise linear map has finitely many faces. -/
theorem finite_faces_of_isPLMap {K : SimplicialComplex ℝ E} {f : K.space → F} (hf : K.IsPLMap f) :
    K.faces.Finite :=
  hf.1

/-- Piecewise linearity depends on the polyhedron alone: a piecewise linear map on `K` is
piecewise linear on every complex with finitely many faces and the same polyhedron. -/
theorem isPLMap_of_space_eq {K L : SimplicialComplex ℝ E} (hL : L.faces.Finite)
    (h : L.space = K.space) {f : K.space → F} (hf : K.IsPLMap f) :
    L.IsPLMap fun x : L.space => f ⟨x, h ▸ x.2⟩ := by
  obtain ⟨-, T, hT, hTK, hg⟩ := hf
  refine ⟨hL, T, hT, hTK.trans h.symm, fun s hs => ?_⟩
  obtain ⟨g, hg⟩ := hg s hs
  exact ⟨g, fun x hx => hg ⟨x, h ▸ x.2⟩ hx⟩

/-- An affine map after a piecewise linear map is piecewise linear. -/
theorem isPLMap_affineMap_comp {K : SimplicialComplex ℝ E} {f : K.space → F} (hf : K.IsPLMap f)
    (a : F →ᵃ[ℝ] G) : K.IsPLMap fun x => a (f x) := by
  obtain ⟨hK, T, hT, hTK, hg⟩ := hf
  refine ⟨hK, T, hT, hTK, fun s hs => ?_⟩
  obtain ⟨g, hg⟩ := hg s hs
  exact ⟨a.comp g, fun x hx => congrArg a (hg x hx)⟩

/-- A piecewise linear map after a piecewise linear map is piecewise linear: a subdivision of the
first complex maps each of its faces into a face on which the second map is affine. -/
theorem isPLMap_comp {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    {f : K.space → L.space} {g : L.space → G} (hf : K.IsPLMap fun x => (f x : F))
    (hg : L.IsPLMap g) : K.IsPLMap (g ∘ f) :=
  ⟨hf.1, exists_subdivision_comp f g hf.2 hg.2⟩

/-- The inverse of a bijection between polyhedra that is piecewise linear is piecewise linear,
when the second complex has finitely many faces: it is affine on the images of the faces of a
subdivision of the first complex. -/
theorem isPLMap_symm_of_isPLMap {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    (hL : L.faces.Finite) (e : K.space ≃ L.space) (he : K.IsPLMap fun x => (e x : F)) :
    L.IsPLMap fun y => (e.symm y : E) :=
  ⟨hL, exists_subdivision_inverse e he.2⟩

/-- On a standard realisation, where the coordinates of every point of the polyhedron sum to
`1`, the affine maps in the definition of a piecewise linear map can be taken linear. -/
theorem isPLMap_onFinsupp_iff_exists_linearMap {ι : Type*} [DecidableEq ι] [Fintype ι]
    (P : PreAbstractSimplicialComplex ι)
    (f : (onFinsupp P : SimplicialComplex ℝ (ι →₀ ℝ)).space → F) :
    (onFinsupp P : SimplicialComplex ℝ (ι →₀ ℝ)).IsPLMap f ↔
      ∃ T : SimplicialComplex ℝ (ι →₀ ℝ), T.faces.Finite ∧
        T.space = (onFinsupp P : SimplicialComplex ℝ (ι →₀ ℝ)).space ∧
        ∀ s ∈ T.faces, ∃ l : (ι →₀ ℝ) →ₗ[ℝ] F,
          ∀ x : (onFinsupp P : SimplicialComplex ℝ (ι →₀ ℝ)).space,
            (x : ι →₀ ℝ) ∈ convexHull ℝ (s : Set (ι →₀ ℝ)) → f x = l x := by
  constructor
  · rintro ⟨-, T, hT, hTK, hg⟩
    refine ⟨T, hT, hTK, fun s hs => ?_⟩
    obtain ⟨g, hg⟩ := hg s hs
    refine ⟨g.linear + (Finsupp.linearCombination ℝ fun _ : ι => (1 : ℝ)).smulRight (g 0),
      fun x hx => ?_⟩
    have hsum : Finsupp.linearCombination ℝ (fun _ : ι => (1 : ℝ)) (x : ι →₀ ℝ) = 1 := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
      simpa using (sum_eq_one_of_mem_space_onFinsupp x.2).2
    rw [hg x hx, LinearMap.add_apply, LinearMap.smulRight_apply, hsum, one_smul]
    exact congrFun g.decomp x
  · rintro ⟨T, hT, hTK, hl⟩
    refine ⟨finite_faces_onFinsupp P, T, hT, hTK, fun s hs => ?_⟩
    obtain ⟨l, hl⟩ := hl s hs
    exact ⟨l.toAffineMap, hl⟩

/-- On a complex that is not a standard realisation the maps cannot be taken linear: on the
complex of the single point `0` of the real line the constant map `1` is piecewise linear, and
it is not the restriction of a linear map. -/
theorem isPLMap_const_one_and_not_linear :
    ((ofPoints ({0} : Set ℝ)).IsPLMap fun _ => (1 : ℝ)) ∧
      ¬ ∃ l : ℝ →ₗ[ℝ] ℝ, ∀ x : (ofPoints ({0} : Set ℝ)).space, (1 : ℝ) = l x := by
  refine ⟨isPLMap_affineMap _ ((finite_faces_ofPoints_iff _).2 (Set.finite_singleton 0))
    (AffineMap.const ℝ ℝ 1), ?_⟩
  rintro ⟨l, hl⟩
  have h := hl ⟨0, by rw [space_ofPoints]; exact Set.mem_singleton 0⟩
  simp at h

/-- A piecewise linear map is continuous, for any Hausdorff vector topology on the ambient space
of the complex and any vector topology on the target. -/
theorem continuous_of_isPLMap [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {K : SimplicialComplex ℝ E} {f : K.space → F} (hf : K.IsPLMap f) : Continuous f := by
  obtain ⟨-, T, hT, hTK, hg⟩ := hf
  exact continuous_of_forall_faces_exists_affineMap T hT hTK f hg

/-- The two ends and the midpoint of the standard segment. -/
theorem single_mem_space_stdSimplex_one :
    (Finsupp.single 0 1 : Fin 2 →₀ ℝ) ∈ (stdSimplex 1).space ∧
      (Finsupp.single 1 1 : Fin 2 →₀ ℝ) ∈ (stdSimplex 1).space ∧
      (Finsupp.single 0 (1 / 2) + Finsupp.single 1 (1 / 2) : Fin 2 →₀ ℝ) ∈
        (stdSimplex 1).space := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [mem_space_stdSimplex] <;> refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp
  · simp
  · fin_cases i <;> simp
  · simp
  · fin_cases i <;> simp
  · simp
    norm_num

/-- A piecewise linear map that is not affine: on the standard segment the map `|x₀ - x₁|` is
affine on the two halves of the segment, so it is piecewise linear with the segment subdivided at
its midpoint; it is not the restriction of an affine map, since it vanishes at the midpoint and
is `1` at both ends. -/
theorem isPLMap_abs_sub_and_not_affineMap :
    ((stdSimplex 1).IsPLMap fun x : (stdSimplex 1).space =>
        |(x : Fin 2 →₀ ℝ) 0 - (x : Fin 2 →₀ ℝ) 1|) ∧
      ¬ ∃ g : (Fin 2 →₀ ℝ) →ᵃ[ℝ] ℝ, ∀ x : (stdSimplex 1).space,
        |(x : Fin 2 →₀ ℝ) 0 - (x : Fin 2 →₀ ℝ) 1| = g x := by
  constructor
  · refine ⟨(finite_faces_stdSimplex_and_boundary 1).1, halvedSegment,
      finite_faces_halvedSegment, space_halvedSegment, fun t ht => ?_⟩
    rcases le_or_le_of_mem_faces_halvedSegment ht with h | h
    · refine ⟨(Finsupp.lapply 0 - Finsupp.lapply 1 : (Fin 2 →₀ ℝ) →ₗ[ℝ] ℝ).toAffineMap,
        fun x hx => ?_⟩
      have := h x hx
      show |(x : Fin 2 →₀ ℝ) 0 - (x : Fin 2 →₀ ℝ) 1| = (x : Fin 2 →₀ ℝ) 0 - (x : Fin 2 →₀ ℝ) 1
      exact abs_of_nonneg (by linarith)
    · refine ⟨(Finsupp.lapply 1 - Finsupp.lapply 0 : (Fin 2 →₀ ℝ) →ₗ[ℝ] ℝ).toAffineMap,
        fun x hx => ?_⟩
      have := h x hx
      show |(x : Fin 2 →₀ ℝ) 0 - (x : Fin 2 →₀ ℝ) 1| = (x : Fin 2 →₀ ℝ) 1 - (x : Fin 2 →₀ ℝ) 0
      rw [abs_of_nonpos (by linarith)]
      ring
  · rintro ⟨g, hg⟩
    obtain ⟨h0, h1, hm⟩ := single_mem_space_stdSimplex_one
    have e0 := hg ⟨_, h0⟩
    have e1 := hg ⟨_, h1⟩
    have em := hg ⟨_, hm⟩
    have hmid : (Finsupp.single 0 (1 / 2) + Finsupp.single 1 (1 / 2) : Fin 2 →₀ ℝ) =
        (1 / 2 : ℝ) • Finsupp.single 0 1 + (1 / 2 : ℝ) • Finsupp.single 1 1 := by
      simp
    simp only [hmid] at em
    rw [Convex.combo_affine_apply (by norm_num), ← e0, ← e1] at em
    simp at em
    norm_num at em

/-- A map that is not piecewise linear: the square of the first coordinate on the standard
segment. A subdivision of the segment has an edge, and the square is not affine on any
segment. -/
theorem not_isPLMap_sq :
    ¬ (stdSimplex 1).IsPLMap fun x : (stdSimplex 1).space => (x : Fin 2 →₀ ℝ) 0 ^ 2 := by
  rintro ⟨-, T, hT, hTK, hg⟩
  have hinf : T.space.Infinite := by
    rw [hTK]
    refine infinite_space_of_mem_faces_of_ne
      ((image_single_mem_faces_stdSimplex 1 Finset.univ).2 Finset.univ_nonempty)
      (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
      (Finset.mem_image_of_mem _ (Finset.mem_univ 1)) fun h => ?_
    exact absurd (single_one_injective h) (by decide)
  obtain ⟨s, hs, p, hp, q, hq, hpq⟩ := (infinite_space_iff_exists_mem_faces_ne hT).1 hinf
  obtain ⟨g, hg⟩ := hg s hs
  have hps : p ∈ convexHull ℝ (s : Set (Fin 2 →₀ ℝ)) := subset_convexHull ℝ _ hp
  have hqs : q ∈ convexHull ℝ (s : Set (Fin 2 →₀ ℝ)) := subset_convexHull ℝ _ hq
  have hms : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∈ convexHull ℝ (s : Set (Fin 2 →₀ ℝ)) :=
    convex_convexHull ℝ _ hps hqs (by norm_num) (by norm_num) (by norm_num)
  have hmem : ∀ {x}, x ∈ convexHull ℝ (s : Set (Fin 2 →₀ ℝ)) → x ∈ (stdSimplex 1).space :=
    fun hx => hTK ▸ T.convexHull_subset_space hs hx
  have ep := hg ⟨p, hmem hps⟩ hps
  have eq := hg ⟨q, hmem hqs⟩ hqs
  have em := hg ⟨_, hmem hms⟩ hms
  simp only [] at ep eq em
  rw [Convex.combo_affine_apply (by norm_num), ← ep, ← eq] at em
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at em
  have h0 : p 0 = q 0 := by nlinarith [sq_nonneg (p 0 - q 0)]
  have hp1 := ((mem_space_stdSimplex 1 p).1 (hmem hps)).2
  have hq1 := ((mem_space_stdSimplex 1 q).1 (hmem hqs)).2
  rw [Fin.sum_univ_two] at hp1 hq1
  refine hpq (Finsupp.ext fun i => ?_)
  fin_cases i
  · exact h0
  · show p 1 = q 1
    linarith

end PLMap

/-! ### Piecewise linear maps between normed spaces -/

section Normed

open scoped Manifold

/-- A piecewise linear map on the polyhedron of a complex in a normed space, with values in a
normed space, is piecewise linear as a map from a subset of a normed space to a piecewise linear
manifold (`PL.IsPLMap`): it is continuous and a selection among the finitely many affine maps of
the faces of the subdivision. -/
theorem pl_isPLMap_of_isPLMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : SimplicialComplex ℝ E} {f : K.space → F}
    (hf : K.IsPLMap f) : PL.IsPLMap 𝓘(ℝ, F) f := by
  classical
  have hcont : Continuous f := by
    obtain ⟨-, T, hT, hTK, hg⟩ := hf
    exact continuous_of_forall_faces_exists_affineMap T hT hTK f hg
  obtain ⟨-, T, hT, hTK, hg⟩ := hf
  choose! g hg using hg
  refine PL.isPLMap_model_iff.2 ⟨hcont, fun p => ⟨univ, Filter.univ_mem, hT.toFinset.image g,
    fun y _ => ?_⟩⟩
  have hy : (y : E) ∈ T.space := by
    rw [hTK]
    exact y.2
  obtain ⟨s, hs, hys⟩ := mem_space_iff.1 hy
  exact ⟨g s, Finset.mem_image_of_mem g (hT.mem_toFinset.2 hs), hg s hs y hys⟩

end Normed

/-! ### Piecewise linear homeomorphisms -/

section PLEquiv

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Complexes joined by a piecewise linear homeomorphism have finitely many faces. -/
theorem finite_faces_of_plEquiv {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    (e : PLEquiv K L) : K.faces.Finite ∧ L.faces.Finite :=
  ⟨e.isPLMap_toFun.1, e.isPLMap_invFun.1⟩

/-- The inverse of a piecewise linear homeomorphism is a piecewise linear homeomorphism. -/
theorem exists_plEquiv_symm {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    (e : PLEquiv K L) : ∃ e' : PLEquiv L K, e'.toEquiv = e.toEquiv.symm :=
  ⟨⟨e.toEquiv.symm, e.isPLMap_invFun, e.isPLMap_toFun⟩, rfl⟩

/-- The composite of two piecewise linear homeomorphisms is a piecewise linear homeomorphism. -/
theorem exists_plEquiv_trans {G : Type*} [AddCommGroup G] [Module ℝ G]
    {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} {M : SimplicialComplex ℝ G}
    (e : PLEquiv K L) (e' : PLEquiv L M) :
    ∃ e'' : PLEquiv K M, e''.toEquiv = e.toEquiv.trans e'.toEquiv :=
  ⟨⟨e.toEquiv.trans e'.toEquiv,
    isPLMap_comp (f := e.toFun) (g := fun y => (e'.toFun y : G)) e.isPLMap_toFun e'.isPLMap_toFun,
    isPLMap_comp (f := e'.invFun) (g := fun y => (e.invFun y : E)) e'.isPLMap_invFun
      e.isPLMap_invFun⟩, rfl⟩

/-- A bijection between the polyhedra of two complexes that is a piecewise linear map, the
second complex having finitely many faces, is a piecewise linear homeomorphism: its inverse is
piecewise linear of itself. -/
theorem exists_plEquiv_of_isPLMap {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    (hL : L.faces.Finite) (e : K.space ≃ L.space) (he : K.IsPLMap fun x => (e x : F)) :
    ∃ e' : PLEquiv K L, e'.toEquiv = e :=
  ⟨⟨e, he, isPLMap_symm_of_isPLMap hL e he⟩, rfl⟩

/-- Two complexes, the second with finitely many faces, are piecewise linearly homeomorphic
exactly when some bijection between their polyhedra is a piecewise linear map. -/
theorem nonempty_plEquiv_iff_exists_equiv_isPLMap {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} (hL : L.faces.Finite) :
    Nonempty (PLEquiv K L) ↔ ∃ e : K.space ≃ L.space, K.IsPLMap fun x => (e x : F) :=
  ⟨fun ⟨e⟩ => ⟨e.toEquiv, e.isPLMap_toFun⟩, fun ⟨e, he⟩ =>
    let ⟨e', _⟩ := exists_plEquiv_of_isPLMap hL e he
    ⟨e'⟩⟩

/-- Two complexes with finitely many faces and the same polyhedron, such as a complex and a
subdivision of it, are piecewise linearly homeomorphic by the identity. -/
theorem exists_plEquiv_of_space_eq {K L : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    (hL : L.faces.Finite) (h : K.space = L.space) :
    ∃ e : PLEquiv K L, ∀ x : K.space, (e.toFun x : E) = x :=
  ⟨⟨Equiv.setCongr h, isPLMap_affineMap K hK (AffineMap.id ℝ E),
    isPLMap_affineMap L hL (AffineMap.id ℝ E)⟩, fun _ => rfl⟩

/-- A complex is piecewise linearly homeomorphic to itself exactly when it has finitely many
faces. -/
theorem nonempty_plEquiv_self_iff (K : SimplicialComplex ℝ E) :
    Nonempty (PLEquiv K K) ↔ K.faces.Finite :=
  ⟨fun ⟨e⟩ => (finite_faces_of_plEquiv e).1, fun hK =>
    let ⟨e, _⟩ := exists_plEquiv_of_space_eq hK hK rfl
    ⟨e⟩⟩

/-- A linear map that restricts to a bijection between the polyhedra of two complexes with
finitely many faces restricts to a piecewise linear homeomorphism: its inverse is affine on the
images of the faces of the first complex, which subdivide the second. -/
theorem exists_plEquiv_of_linearMap {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    (hK : K.faces.Finite) (hL : L.faces.Finite) (Φ : E →ₗ[ℝ] F) (hΦ : InjOn Φ K.space)
    (hKL : Φ '' K.space = L.space) : ∃ e : PLEquiv K L, ∀ x : K.space, (e.toFun x : F) = Φ x := by
  classical
  have hbij : BijOn Φ K.space L.space := ⟨fun x hx => hKL ▸ mem_image_of_mem Φ hx, hΦ, hKL.ge⟩
  refine ⟨⟨hbij.equiv Φ, isPLMap_affineMap K hK Φ.toAffineMap,
    hL, K.imageOfInjOn Φ hΦ, finite_faces_imageOfInjOn K Φ hΦ hK,
    (space_imageOfInjOn K Φ hΦ).trans hKL, ?_⟩, fun _ => rfl⟩
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨g, hg⟩ := (convex_convexHull ℝ (s : Set E)).exists_affineMap_leftInverse_of_injOn Φ
    (hΦ.mono (K.convexHull_subset_space hs))
  refine ⟨g, fun y hy => ?_⟩
  rw [Finset.coe_image, ← Φ.image_convexHull] at hy
  obtain ⟨x, hx, hxy⟩ := hy
  have hsymm : (hbij.equiv Φ).symm y = ⟨x, K.convexHull_subset_space hs hx⟩ :=
    (Equiv.symm_apply_eq _).2 (Subtype.ext hxy.symm)
  show (((hbij.equiv Φ).symm y : K.space) : E) = g y
  rw [hsymm, ← hxy, hg x hx]

/-- A piecewise linear homeomorphism is a homeomorphism of the polyhedra, for any Hausdorff
vector topologies on the ambient spaces. -/
theorem exists_homeomorph_of_plEquiv [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [T2Space F] {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    (e : PLEquiv K L) : ∃ h : K.space ≃ₜ L.space, h.toEquiv = e.toEquiv :=
  ⟨⟨e.toEquiv, continuous_induced_rng.2 (continuous_of_isPLMap e.isPLMap_toFun),
    continuous_induced_rng.2 (continuous_of_isPLMap e.isPLMap_invFun)⟩, rfl⟩

/-- The path with two edges is piecewise linearly homeomorphic to the standard segment, by the
map that sends its middle vertex to the midpoint of the segment. The inverse is not affine. -/
theorem exists_plEquiv_twoEdges_stdSimplex_one :
    ∃ e : PLEquiv (onFinsupp (𝕜 := ℝ) twoEdges) (stdSimplex 1),
      ∀ x, (e.toFun x : Fin 2 →₀ ℝ) = foldTwoEdges x :=
  exists_plEquiv_of_linearMap (finite_faces_onFinsupp twoEdges)
    (finite_faces_stdSimplex_and_boundary 1).1 foldTwoEdges injOn_foldTwoEdges image_foldTwoEdges

/-- A homeomorphism that is not piecewise linear: no piecewise linear homeomorphism of the
standard segment squares the first coordinate. -/
theorem not_exists_plEquiv_sq :
    ¬ ∃ e : PLEquiv (stdSimplex 1) (stdSimplex 1),
      ∀ x, (e.toFun x : Fin 2 →₀ ℝ) 0 = (x : Fin 2 →₀ ℝ) 0 ^ 2 := by
  rintro ⟨e, he⟩
  have h := isPLMap_affineMap_comp e.isPLMap_toFun
    (Finsupp.lapply 0 : (Fin 2 →₀ ℝ) →ₗ[ℝ] ℝ).toAffineMap
  refine not_isPLMap_sq ?_
  convert h using 2 with x
  exact (he x).symm

/-- Piecewise linearly homeomorphic complexes have polyhedra with the same number of points:
the standard `0`-simplex, a point, is not piecewise linearly homeomorphic to the boundary of the
standard `1`-simplex, two points. -/
theorem isEmpty_plEquiv_stdSimplex_zero_stdSimplexBoundary_one :
    IsEmpty (PLEquiv (stdSimplex 0) (stdSimplexBoundary 1)) := by
  refine ⟨fun e => ?_⟩
  have h0 : ∀ y ∈ (stdSimplex 0).space, y = Finsupp.single 0 1 := by
    intro y hy
    obtain ⟨-, h1⟩ := (mem_space_stdSimplex 0 y).1 hy
    ext i
    fin_cases i
    simpa using h1
  have hmem : ∀ i : Fin 2, (Finsupp.single i 1 : Fin 2 →₀ ℝ) ∈ (stdSimplexBoundary 1).space :=
    fun i => (stdSimplexBoundary 1).subset_space
      ((image_single_mem_faces_stdSimplexBoundary 1 {i}).2 (by revert i; decide))
      (by simp)
  have h := (h0 _ (e.invFun ⟨_, hmem 0⟩).2).trans (h0 _ (e.invFun ⟨_, hmem 1⟩).2).symm
  have h' := e.toEquiv.symm.injective (Subtype.ext h)
  exact absurd (single_one_injective (congrArg Subtype.val h')) (by decide)

/-- On a complex with a finite polyhedron, a finite set of points, every map is piecewise
linear. -/
theorem isPLMap_of_finite_space {K : SimplicialComplex ℝ E} (hK : K.space.Finite)
    (f : K.space → F) : K.IsPLMap f := by
  have hfaces := faces_eq_image_singleton_of_finite_space hK
  have hfin : K.faces.Finite := hfaces ▸ hK.image _
  refine ⟨hfin, K, hfin, rfl, fun s hs => ?_⟩
  rw [hfaces] at hs
  obtain ⟨v, hv, rfl⟩ := hs
  refine ⟨AffineMap.const ℝ E (f ⟨v, hv⟩), fun x hx => ?_⟩
  rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hx
  exact congrArg f (Subtype.ext hx)

/-- Two complexes with finite polyhedra are piecewise linearly homeomorphic exactly when their
polyhedra have the same number of points. -/
theorem nonempty_plEquiv_iff_ncard_eq_of_finite_space {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} (hK : K.space.Finite) (hL : L.space.Finite) :
    Nonempty (PLEquiv K L) ↔ K.space.ncard = L.space.ncard := by
  have := hK.to_subtype
  have := hL.to_subtype
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Finite.card_eq]
  exact ⟨fun ⟨e⟩ => ⟨e.toEquiv⟩, fun ⟨e⟩ =>
    ⟨⟨e, isPLMap_of_finite_space hK _, isPLMap_of_finite_space hL _⟩⟩⟩

end PLEquiv

/-! ### Combinatorial balls and spheres -/

section BallSphere

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The standard `n`-simplex is a combinatorial `n`-ball. -/
theorem isCombinatorialBall_stdSimplex (n : ℕ) : (stdSimplex n).IsCombinatorialBall n :=
  (nonempty_plEquiv_self_iff _).2 (finite_faces_stdSimplex_and_boundary n).1

/-- The boundary of the standard `(n + 1)`-simplex is a combinatorial `n`-sphere. -/
theorem isCombinatorialSphere_stdSimplexBoundary (n : ℕ) :
    (stdSimplexBoundary (n + 1)).IsCombinatorialSphere n :=
  (nonempty_plEquiv_self_iff _).2 (finite_faces_stdSimplex_and_boundary (n + 1)).2

/-- The path with two edges is a combinatorial `1`-ball. -/
theorem isCombinatorialBall_onFinsupp_twoEdges :
    (onFinsupp (𝕜 := ℝ) twoEdges).IsCombinatorialBall 1 :=
  let ⟨e, _⟩ := exists_plEquiv_twoEdges_stdSimplex_one
  ⟨e⟩

/-- Combinatorial balls and spheres have finitely many faces. -/
theorem finite_faces_of_isCombinatorialBall_or_isCombinatorialSphere {K : SimplicialComplex ℝ E}
    {n : ℕ} (h : K.IsCombinatorialBall n ∨ K.IsCombinatorialSphere n) : K.faces.Finite := by
  rcases h with h | h
  · obtain ⟨e⟩ : Nonempty (PLEquiv K (stdSimplex n)) := h
    exact (finite_faces_of_plEquiv e).1
  · obtain ⟨e⟩ : Nonempty (PLEquiv K (stdSimplexBoundary (n + 1))) := h
    exact (finite_faces_of_plEquiv e).1

/-- Being a combinatorial ball depends on the polyhedron alone: two complexes with finitely
many faces and the same polyhedron, such as a complex and a subdivision of it, are combinatorial
`n`-balls together. -/
theorem isCombinatorialBall_iff_of_space_eq {K L : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    (hL : L.faces.Finite) (h : K.space = L.space) (n : ℕ) :
    K.IsCombinatorialBall n ↔ L.IsCombinatorialBall n := by
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨(Equiv.setCongr h.symm).trans e.toEquiv,
      isPLMap_of_space_eq hL h.symm e.isPLMap_toFun, e.isPLMap_invFun⟩⟩
  · rintro ⟨e⟩
    exact ⟨⟨(Equiv.setCongr h).trans e.toEquiv,
      isPLMap_of_space_eq hK h e.isPLMap_toFun, e.isPLMap_invFun⟩⟩

/-- Being a combinatorial sphere depends on the polyhedron alone. -/
theorem isCombinatorialSphere_iff_of_space_eq {K L : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) (hL : L.faces.Finite) (h : K.space = L.space) (n : ℕ) :
    K.IsCombinatorialSphere n ↔ L.IsCombinatorialSphere n := by
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨(Equiv.setCongr h.symm).trans e.toEquiv,
      isPLMap_of_space_eq hL h.symm e.isPLMap_toFun, e.isPLMap_invFun⟩⟩
  · rintro ⟨e⟩
    exact ⟨⟨(Equiv.setCongr h).trans e.toEquiv,
      isPLMap_of_space_eq hK h e.isPLMap_toFun, e.isPLMap_invFun⟩⟩

/-- A complex piecewise linearly homeomorphic to a combinatorial `n`-ball is a combinatorial
`n`-ball, and conversely. -/
theorem isCombinatorialBall_iff_of_plEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} (e : PLEquiv K L) (n : ℕ) :
    K.IsCombinatorialBall n ↔ L.IsCombinatorialBall n := by
  constructor
  · rintro ⟨e₁⟩
    obtain ⟨e', -⟩ := exists_plEquiv_symm e
    obtain ⟨e'', -⟩ := exists_plEquiv_trans e' e₁
    exact ⟨e''⟩
  · rintro ⟨e₁⟩
    obtain ⟨e'', -⟩ := exists_plEquiv_trans e e₁
    exact ⟨e''⟩

/-- A complex piecewise linearly homeomorphic to a combinatorial `n`-sphere is a combinatorial
`n`-sphere, and conversely. -/
theorem isCombinatorialSphere_iff_of_plEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} (e : PLEquiv K L) (n : ℕ) :
    K.IsCombinatorialSphere n ↔ L.IsCombinatorialSphere n := by
  constructor
  · rintro ⟨e₁⟩
    obtain ⟨e', -⟩ := exists_plEquiv_symm e
    obtain ⟨e'', -⟩ := exists_plEquiv_trans e' e₁
    exact ⟨e''⟩
  · rintro ⟨e₁⟩
    obtain ⟨e'', -⟩ := exists_plEquiv_trans e e₁
    exact ⟨e''⟩

/-- A complex is a combinatorial `n`-ball exactly when some bijection from its polyhedron onto
the standard `n`-simplex is a piecewise linear map. -/
theorem isCombinatorialBall_iff_exists_equiv_isPLMap (K : SimplicialComplex ℝ E) (n : ℕ) :
    K.IsCombinatorialBall n ↔
      ∃ e : K.space ≃ (stdSimplex n).space, K.IsPLMap fun x => (e x : Fin (n + 1) →₀ ℝ) :=
  nonempty_plEquiv_iff_exists_equiv_isPLMap (finite_faces_stdSimplex_and_boundary n).1

/-- A complex is a combinatorial `n`-sphere exactly when some bijection from its polyhedron onto
the boundary of the standard `(n + 1)`-simplex is a piecewise linear map. -/
theorem isCombinatorialSphere_iff_exists_equiv_isPLMap (K : SimplicialComplex ℝ E) (n : ℕ) :
    K.IsCombinatorialSphere n ↔ ∃ e : K.space ≃ (stdSimplexBoundary (n + 1)).space,
      K.IsPLMap fun x => (e x : Fin (n + 1 + 1) →₀ ℝ) :=
  nonempty_plEquiv_iff_exists_equiv_isPLMap (finite_faces_stdSimplex_and_boundary (n + 1)).2

/-- The standard segment subdivided at its midpoint is a combinatorial `1`-ball. -/
theorem isCombinatorialBall_halvedSegment : halvedSegment.IsCombinatorialBall 1 :=
  (isCombinatorialBall_iff_of_space_eq finite_faces_halvedSegment
    (finite_faces_stdSimplex_and_boundary 1).1 space_halvedSegment 1).2
    (isCombinatorialBall_stdSimplex 1)

/-- A combinatorial sphere need not be the boundary of a simplex: the boundary of the standard
triangle with one edge subdivided at its midpoint is a combinatorial `1`-sphere with four
vertices, the three vertices of the triangle and the midpoint of the edge. -/
theorem exists_isCombinatorialSphere_one_of_four_vertices :
    ∃ K : SimplicialComplex ℝ (Fin 3 →₀ ℝ), K.IsCombinatorialSphere 1 ∧
      K.space = (stdSimplexBoundary 2).space ∧ (∀ i : Fin 3, {Finsupp.single i 1} ∈ K.faces) ∧
      {Finsupp.single 0 (1 / 2) + Finsupp.single 1 (1 / 2)} ∈ K.faces := by
  have hab : (Finsupp.single 0 1 : Fin 3 →₀ ℝ) ≠ Finsupp.single 1 1 :=
    fun h => absurd (single_one_injective h) (by decide)
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hfin := (finite_faces_stdSimplex_and_boundary 2).2
  refine ⟨(stdSimplexBoundary 2).splitEdge hab h0 h1, ?_, space_splitEdge hab h0 h1,
    fun i => ?_, ?_⟩
  · exact (isCombinatorialSphere_iff_of_space_eq (finite_faces_splitEdge hfin hab h0 h1) hfin
      (space_splitEdge hab h0 h1) 1).2 (isCombinatorialSphere_stdSimplexBoundary 1)
  · refine singleton_mem_faces_splitEdge hab h0 h1 ?_
    rw [← Finset.image_singleton (fun i : Fin 3 => Finsupp.single i (1 : ℝ)) i]
    exact (image_single_mem_faces_stdSimplexBoundary 2 {i}).2
      ((by decide : ∀ i : Fin 3, ({i} : Finset (Fin 3)).Nonempty ∧ {i} ≠ Finset.univ) i)
  · have hedge : ({Finsupp.single 0 1, Finsupp.single 1 1} : Finset (Fin 3 →₀ ℝ)) ∈
        (stdSimplexBoundary 2).faces := by
      have h := (image_single_mem_faces_stdSimplexBoundary 2 {0, 1}).2 (by decide)
      rwa [Finset.image_insert, Finset.image_singleton] at h
    have h := singleton_lineMap_mem_faces_splitEdge hab h0 h1 hedge
    rw [AffineMap.lineMap_apply_module, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one] at h
    norm_num at h
    exact h

/-- The polyhedron of the standard `0`-simplex is a single point. -/
theorem space_stdSimplex_zero : (stdSimplex 0).space = {Finsupp.single 0 1} := by
  ext y
  rw [mem_space_stdSimplex, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, h1⟩
    ext i
    fin_cases i
    simpa using h1
  · rintro rfl
    exact ⟨fun i => by fin_cases i; simp, by simp⟩

/-- The polyhedron of the boundary of the standard `1`-simplex consists of the two ends of the
segment. -/
theorem space_stdSimplexBoundary_one :
    (stdSimplexBoundary 1).space = {Finsupp.single 0 1, Finsupp.single 1 1} :=
  space_eq_of_faces_eq_image_singleton (by rw [faces_stdSimplexBoundary_one, Set.image_pair])

/-- The polyhedra of the standard simplices of positive dimension, and of the boundaries of the
standard simplices of dimension at least `2`, are infinite. -/
theorem infinite_space_stdSimplex_and_boundary (n : ℕ) :
    (stdSimplex (n + 1)).space.Infinite ∧ (stdSimplexBoundary (n + 2)).space.Infinite := by
  have hne : ∀ m : ℕ, (Finsupp.single 0 1 : Fin (m + 2) →₀ ℝ) ≠ Finsupp.single 1 1 :=
    fun m h => absurd (single_one_injective h) (by simp)
  constructor
  · exact infinite_space_of_mem_faces_of_ne
      ((image_single_mem_faces_stdSimplex (n + 1) {0, 1}).2 (Finset.insert_nonempty _ _))
      (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
      (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (hne n)
  · refine infinite_space_of_mem_faces_of_ne
      ((image_single_mem_faces_stdSimplexBoundary (n + 2) {0, 1}).2
        ⟨Finset.insert_nonempty _ _, fun h => ?_⟩)
      (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
      (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (hne (n + 1))
    have hcard := congrArg Finset.card h
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    have := Finset.card_le_two (a := (0 : Fin (n + 2 + 1))) (b := 1)
    omega

/-- A combinatorial `0`-ball is a single vertex. -/
theorem isCombinatorialBall_zero_iff (K : SimplicialComplex ℝ E) :
    K.IsCombinatorialBall 0 ↔ ∃ a, K.faces = {{a}} := by
  have h0 : (stdSimplex 0).space.Finite := by
    rw [space_stdSimplex_zero]
    exact Set.finite_singleton _
  constructor
  · rintro ⟨e⟩
    have hfin : K.space.Finite :=
      Set.finite_coe_iff.1 (@Finite.of_equiv _ _ (Set.finite_coe_iff.2 h0) e.toEquiv.symm)
    have hcard := (nonempty_plEquiv_iff_ncard_eq_of_finite_space hfin h0).1 ⟨e⟩
    rw [space_stdSimplex_zero, Set.ncard_singleton, Set.ncard_eq_one] at hcard
    obtain ⟨a, ha⟩ := hcard
    exact ⟨a, by rw [faces_eq_image_singleton_of_finite_space hfin, ha, Set.image_singleton]⟩
  · rintro ⟨a, ha⟩
    have hK : K.space = {a} :=
      space_eq_of_faces_eq_image_singleton (by rw [ha, Set.image_singleton])
    refine (nonempty_plEquiv_iff_ncard_eq_of_finite_space (hK ▸ Set.finite_singleton a) h0).2 ?_
    rw [hK, space_stdSimplex_zero, Set.ncard_singleton, Set.ncard_singleton]

/-- A combinatorial `0`-sphere is a pair of distinct vertices. -/
theorem isCombinatorialSphere_zero_iff (K : SimplicialComplex ℝ E) :
    K.IsCombinatorialSphere 0 ↔ ∃ a b, a ≠ b ∧ K.faces = {{a}, {b}} := by
  have hne : (Finsupp.single 0 1 : Fin 2 →₀ ℝ) ≠ Finsupp.single 1 1 :=
    fun h => absurd (single_one_injective h) (by decide)
  have h0 : (stdSimplexBoundary 1).space.Finite := by
    rw [space_stdSimplexBoundary_one]
    exact Set.toFinite _
  constructor
  · rintro ⟨e⟩
    have hfin : K.space.Finite :=
      Set.finite_coe_iff.1 (@Finite.of_equiv _ _ (Set.finite_coe_iff.2 h0) e.toEquiv.symm)
    have hcard := (nonempty_plEquiv_iff_ncard_eq_of_finite_space hfin h0).1 ⟨e⟩
    rw [space_stdSimplexBoundary_one, Set.ncard_pair hne, Set.ncard_eq_two] at hcard
    obtain ⟨a, b, hab, hK⟩ := hcard
    exact ⟨a, b, hab, by rw [faces_eq_image_singleton_of_finite_space hfin, hK, Set.image_pair]⟩
  · rintro ⟨a, b, hab, hK⟩
    have hK' : K.space = {a, b} :=
      space_eq_of_faces_eq_image_singleton (by rw [hK, Set.image_pair])
    refine (nonempty_plEquiv_iff_ncard_eq_of_finite_space (hK' ▸ Set.toFinite _) h0).2 ?_
    rw [hK', space_stdSimplexBoundary_one, Set.ncard_pair hab, Set.ncard_pair hne]

/-- A combinatorial ball of positive dimension has infinitely many points. -/
theorem infinite_space_of_isCombinatorialBall {K : SimplicialComplex ℝ E} {n : ℕ}
    (h : K.IsCombinatorialBall (n + 1)) : K.space.Infinite := by
  obtain ⟨e⟩ := h
  exact Set.infinite_coe_iff.1 ((Equiv.infinite_iff e.toEquiv).2
    (Set.infinite_coe_iff.2 (infinite_space_stdSimplex_and_boundary n).1))

/-- A combinatorial sphere of positive dimension has infinitely many points. -/
theorem infinite_space_of_isCombinatorialSphere {K : SimplicialComplex ℝ E} {n : ℕ}
    (h : K.IsCombinatorialSphere (n + 1)) : K.space.Infinite := by
  obtain ⟨e⟩ := h
  exact Set.infinite_coe_iff.1 ((Equiv.infinite_iff e.toEquiv).2
    (Set.infinite_coe_iff.2 (infinite_space_stdSimplex_and_boundary n).2))

/-- The complex without faces is no combinatorial ball and no combinatorial sphere. -/
theorem not_isCombinatorialBall_bot_and_not_isCombinatorialSphere_bot (n : ℕ) :
    ¬ (⊥ : SimplicialComplex ℝ E).IsCombinatorialBall n ∧
      ¬ (⊥ : SimplicialComplex ℝ E).IsCombinatorialSphere n := by
  constructor
  · rintro ⟨e⟩
    have hmem : (Finsupp.single 0 1 : Fin (n + 1) →₀ ℝ) ∈ (stdSimplex n).space :=
      (stdSimplex n).subset_space
        ((image_single_mem_faces_stdSimplex n {0}).2 (Finset.singleton_nonempty 0)) (by simp)
    exact Set.eq_empty_iff_forall_notMem.1 space_bot _ (e.invFun ⟨_, hmem⟩).2
  · rintro ⟨e⟩
    have hmem : (Finsupp.single 0 1 : Fin (n + 1 + 1) →₀ ℝ) ∈ (stdSimplexBoundary (n + 1)).space :=
      (stdSimplexBoundary (n + 1)).subset_space
        ((image_single_mem_faces_stdSimplexBoundary (n + 1) {0}).2
          ⟨Finset.singleton_nonempty 0, fun h => by
            have hcard := congrArg Finset.card h
            rw [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hcard
            omega⟩) (by simp)
    exact Set.eq_empty_iff_forall_notMem.1 space_bot _ (e.invFun ⟨_, hmem⟩).2

/-- A point is a combinatorial `n`-ball only for `n = 0`, and it is no combinatorial sphere. -/
theorem isCombinatorialBall_stdSimplex_zero_iff (n : ℕ) :
    ((stdSimplex 0).IsCombinatorialBall n ↔ n = 0) ∧ ¬ (stdSimplex 0).IsCombinatorialSphere n := by
  have h0 : (stdSimplex 0).space.Finite := by
    rw [space_stdSimplex_zero]
    exact Set.finite_singleton _
  constructor
  · constructor
    · intro h
      cases n with
      | zero => rfl
      | succ n => exact absurd h0 (infinite_space_of_isCombinatorialBall h)
    · rintro rfl
      exact isCombinatorialBall_stdSimplex 0
  · intro h
    cases n with
    | zero =>
      obtain ⟨a, b, hab, hK⟩ := (isCombinatorialSphere_zero_iff _).1 h
      have hK' : (stdSimplex 0).space = {a, b} :=
        space_eq_of_faces_eq_image_singleton (by rw [hK, Set.image_pair])
      have hcard := congrArg Set.ncard hK'
      rw [space_stdSimplex_zero, Set.ncard_singleton, Set.ncard_pair hab] at hcard
      omega
    | succ n => exact absurd h0 (infinite_space_of_isCombinatorialSphere h)

/-- Two points are a combinatorial `n`-sphere only for `n = 0`, and they are no combinatorial
ball. -/
theorem isCombinatorialSphere_stdSimplexBoundary_one_iff (n : ℕ) :
    ((stdSimplexBoundary 1).IsCombinatorialSphere n ↔ n = 0) ∧
      ¬ (stdSimplexBoundary 1).IsCombinatorialBall n := by
  have hne : (Finsupp.single 0 1 : Fin 2 →₀ ℝ) ≠ Finsupp.single 1 1 :=
    fun h => absurd (single_one_injective h) (by decide)
  have h0 : (stdSimplexBoundary 1).space.Finite := by
    rw [space_stdSimplexBoundary_one]
    exact Set.toFinite _
  constructor
  · constructor
    · intro h
      cases n with
      | zero => rfl
      | succ n => exact absurd h0 (infinite_space_of_isCombinatorialSphere h)
    · rintro rfl
      exact isCombinatorialSphere_stdSimplexBoundary 0
  · intro h
    cases n with
    | zero =>
      obtain ⟨a, hK⟩ := (isCombinatorialBall_zero_iff _).1 h
      have hK' : (stdSimplexBoundary 1).space = {a} :=
        space_eq_of_faces_eq_image_singleton (by rw [hK, Set.image_singleton])
      have hcard := congrArg Set.ncard hK'
      rw [space_stdSimplexBoundary_one, Set.ncard_singleton, Set.ncard_pair hne] at hcard
      omega
    | succ n => exact absurd h0 (infinite_space_of_isCombinatorialBall h)

/-- A standard simplex of positive dimension is no combinatorial `0`-ball and no combinatorial
`0`-sphere. -/
theorem not_isCombinatorialBall_zero_stdSimplex_succ (n : ℕ) :
    ¬ (stdSimplex (n + 1)).IsCombinatorialBall 0 ∧
      ¬ (stdSimplex (n + 1)).IsCombinatorialSphere 0 := by
  have hinf := (infinite_space_stdSimplex_and_boundary n).1
  constructor
  · intro h
    obtain ⟨a, hK⟩ := (isCombinatorialBall_zero_iff _).1 h
    refine hinf ?_
    rw [space_eq_of_faces_eq_image_singleton (S := {a}) (by rw [hK, Set.image_singleton])]
    exact Set.finite_singleton a
  · intro h
    obtain ⟨a, b, -, hK⟩ := (isCombinatorialSphere_zero_iff _).1 h
    refine hinf ?_
    rw [space_eq_of_faces_eq_image_singleton (S := {a, b}) (by rw [hK, Set.image_pair])]
    exact Set.toFinite _

end BallSphere

/-! ### Simplicial maps and relabellings -/

section Relabel

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- A simplicial map is a piecewise linear map between the standard realisations: a map of
vertices that sends faces to faces induces a map of the polyhedra that is linear on each
simplex. -/
theorem exists_isPLMap_of_simplicial [Finite ι] (P : PreAbstractSimplicialComplex ι)
    (Q : PreAbstractSimplicialComplex κ) (f : ι → κ) (hf : ∀ u ∈ P.faces, u.image f ∈ Q.faces) :
    ∃ φ : (onFinsupp (𝕜 := ℝ) P).space → (onFinsupp (𝕜 := ℝ) Q).space,
      ((onFinsupp (𝕜 := ℝ) P).IsPLMap fun x => (φ x : κ →₀ ℝ)) ∧
        ∀ x, (φ x : κ →₀ ℝ) = Finsupp.mapDomain f x := by
  have hmem : ∀ x : (onFinsupp (𝕜 := ℝ) P).space,
      Finsupp.lmapDomain ℝ ℝ f x ∈ (onFinsupp (𝕜 := ℝ) Q).space := by
    intro x
    have hx : Finsupp.lmapDomain ℝ ℝ f x ∈ (onFinsupp (𝕜 := ℝ) (P.map f)).space :=
      image_lmapDomain_space_onFinsupp P f ▸ mem_image_of_mem _ x.2
    obtain ⟨s, ⟨u, hu, rfl⟩, hs⟩ := (mem_space_onFinsupp _ _).1 hx
    exact (mem_space_onFinsupp _ _).2 ⟨u.image f, hf u hu, hs⟩
  exact ⟨fun x => ⟨_, hmem x⟩,
    isPLMap_affineMap _ (finite_faces_onFinsupp P) (Finsupp.lmapDomain ℝ ℝ f).toAffineMap,
    fun _ => rfl⟩

/-- An injective map of the vertex types induces a piecewise linear homeomorphism from the
standard realisation of a complex to that of its image: isomorphic complexes are piecewise
linearly homeomorphic. -/
theorem exists_plEquiv_onFinsupp_map [Finite ι] [Finite κ] (P : PreAbstractSimplicialComplex ι)
    {f : ι → κ} (hf : Function.Injective f) :
    ∃ e : PLEquiv (onFinsupp (𝕜 := ℝ) P) (onFinsupp (𝕜 := ℝ) (P.map f)),
      ∀ x, (e.toFun x : κ →₀ ℝ) = Finsupp.mapDomain f x :=
  exists_plEquiv_of_linearMap (finite_faces_onFinsupp P) (finite_faces_onFinsupp _)
    (Finsupp.lmapDomain ℝ ℝ f) (Finsupp.mapDomain_injective hf).injOn
    (image_lmapDomain_space_onFinsupp P f)

end Relabel

/-! ### Combinatorial manifolds -/

section Manifold

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- A combinatorial manifold is a combinatorial manifold with boundary. -/
theorem isCombinatorialManifoldWithBoundary_of_isCombinatorialManifold
    {K : SimplicialComplex ℝ E} {n : ℕ} (h : K.IsCombinatorialManifold n) :
    K.IsCombinatorialManifoldWithBoundary n := by
  cases n with
  | zero => exact h
  | succ m => exact ⟨h.1, fun v hv => Or.inl (h.2 v hv)⟩

/-- Combinatorial manifolds, with or without boundary, have finitely many faces. -/
theorem finite_faces_of_isCombinatorialManifold {K : SimplicialComplex ℝ E} {n : ℕ}
    (h : K.IsCombinatorialManifold n ∨ K.IsCombinatorialManifoldWithBoundary n) :
    K.faces.Finite :=
  h.elim (fun h => h.1) fun h => h.1

/-- A combinatorial `0`-manifold is a finite set of points: a complex with finitely many faces,
all of them vertices. In dimension `0` there is no boundary. -/
theorem isCombinatorialManifold_zero_iff (K : SimplicialComplex ℝ E) :
    (K.IsCombinatorialManifold 0 ↔ K.faces.Finite ∧ ∀ s ∈ K.faces, s.card = 1) ∧
      (K.IsCombinatorialManifoldWithBoundary 0 ↔ K.IsCombinatorialManifold 0) := by
  refine ⟨and_congr_right fun _ => ⟨fun h s hs => ?_, fun h v _ => ?_⟩, Iff.rfl⟩
  · obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    by_contra hcard
    have hne : (s.erase v).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hv]
      have := Finset.card_pos.2 ⟨v, hv⟩
      omega
    have hmem : s.erase v ∈ (K.link {v}).faces :=
      ⟨K.down_closed hs (Finset.erase_subset v s) hne,
        Finset.disjoint_singleton_left.2 (Finset.notMem_erase v s), by
          rw [← Finset.insert_eq, Finset.insert_erase hv]
          exact hs⟩
    rw [h v (K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v))]
      at hmem
    exact hmem
  · refine Set.eq_empty_iff_forall_notMem.2 fun t ht => ?_
    have hcard := h _ ht.2.2
    rw [Finset.card_union_of_disjoint ht.2.1, Finset.card_singleton] at hcard
    have := Finset.card_pos.2 (K.nonempty_of_mem_faces ht.1)
    omega

/-- A combinatorial `1`-manifold is a complex with finitely many faces in which the link of
every vertex consists of two vertices; in a combinatorial `1`-manifold with boundary the link
of a vertex consists of two vertices or of one. -/
theorem isCombinatorialManifold_one_iff (K : SimplicialComplex ℝ E) :
    (K.IsCombinatorialManifold 1 ↔ K.faces.Finite ∧ ∀ v ∈ K.vertices,
        ∃ a b, a ≠ b ∧ (K.link {v}).faces = {{a}, {b}}) ∧
      (K.IsCombinatorialManifoldWithBoundary 1 ↔ K.faces.Finite ∧ ∀ v ∈ K.vertices,
        (∃ a b, a ≠ b ∧ (K.link {v}).faces = {{a}, {b}}) ∨ ∃ a, (K.link {v}).faces = {{a}}) :=
  ⟨and_congr_right fun _ => forall₂_congr fun _ _ => isCombinatorialSphere_zero_iff _,
    and_congr_right fun _ => forall₂_congr fun _ _ =>
      or_congr (isCombinatorialSphere_zero_iff _) (isCombinatorialBall_zero_iff _)⟩

/-- The boundary of the standard simplex is the standard realisation of the complex of the
nonempty proper subsets of the vertices. -/
theorem stdSimplexBoundary_eq_onFinsupp_properFaces (n : ℕ) :
    stdSimplexBoundary n = onFinsupp (properFaces n) :=
  rfl

/-- In the boundary of the standard `(n + 1)`-simplex the link of the vertex `k` is the copy of
the boundary of the standard `n`-simplex on the other vertices. -/
theorem link_single_stdSimplexBoundary (n : ℕ) (k : Fin (n + 2)) :
    (stdSimplexBoundary (n + 1)).link {Finsupp.single k 1} =
      onFinsupp ((properFaces n).map k.succAbove) := by
  rw [← Finset.image_singleton (fun i : Fin (n + 2) => Finsupp.single i (1 : ℝ)) k,
    stdSimplexBoundary_eq_onFinsupp_properFaces, link_onFinsupp]
  exact congrArg _ (PreAbstractSimplicialComplex.ext (image_succAbove_faces_properFaces n k).symm)

/-- In the standard `(n + 1)`-simplex the link of the vertex `k` is the copy of the standard
`n`-simplex on the other vertices, the face opposite to `k`. -/
theorem link_single_stdSimplex (n : ℕ) (k : Fin (n + 2)) :
    (stdSimplex (n + 1)).link {Finsupp.single k 1} =
      onFinsupp ((⊤ : PreAbstractSimplicialComplex (Fin (n + 1))).map k.succAbove) := by
  rw [← Finset.image_singleton (fun i : Fin (n + 2) => Finsupp.single i (1 : ℝ)) k,
    show stdSimplex (n + 1) = onFinsupp ⊤ from rfl, link_onFinsupp]
  refine congrArg _ (PreAbstractSimplicialComplex.ext ?_)
  refine Eq.trans ?_ (image_succAbove_setOf_nonempty n k).symm
  ext t
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.1.mono Finset.subset_union_left⟩⟩

/-- The link of a vertex of the boundary of the standard `(n + 2)`-simplex is a combinatorial
`n`-sphere, and the link of a vertex of the standard `(n + 1)`-simplex is a combinatorial
`n`-ball. -/
theorem isCombinatorialSphere_link_single_stdSimplexBoundary (n : ℕ) :
    (∀ k : Fin (n + 3),
        ((stdSimplexBoundary (n + 2)).link {Finsupp.single k 1}).IsCombinatorialSphere n) ∧
      ∀ k : Fin (n + 2),
        ((stdSimplex (n + 1)).link {Finsupp.single k 1}).IsCombinatorialBall n := by
  constructor
  · intro k
    rw [link_single_stdSimplexBoundary (n + 1) k]
    obtain ⟨e, -⟩ := exists_plEquiv_onFinsupp_map (properFaces (n + 1))
      (Fin.succAbove_right_injective (p := k))
    obtain ⟨e', -⟩ := exists_plEquiv_symm e
    exact ⟨e'⟩
  · intro k
    rw [link_single_stdSimplex n k]
    obtain ⟨e, -⟩ := exists_plEquiv_onFinsupp_map (⊤ : PreAbstractSimplicialComplex (Fin (n + 1)))
      (Fin.succAbove_right_injective (p := k))
    obtain ⟨e', -⟩ := exists_plEquiv_symm e
    exact ⟨e'⟩

/-- The boundary of the standard `(n + 1)`-simplex is a combinatorial `n`-manifold. -/
theorem isCombinatorialManifold_stdSimplexBoundary (n : ℕ) :
    (stdSimplexBoundary (n + 1)).IsCombinatorialManifold n := by
  cases n with
  | zero =>
    refine (isCombinatorialManifold_zero_iff _).1.2
      ⟨(finite_faces_stdSimplex_and_boundary 1).2, fun s hs => ?_⟩
    rw [faces_stdSimplexBoundary_one] at hs
    rcases hs with rfl | hs
    · exact Finset.card_singleton _
    · rw [Set.mem_singleton_iff.1 hs]
      exact Finset.card_singleton _
  | succ m =>
    refine ⟨(finite_faces_stdSimplex_and_boundary (m + 2)).2, fun v hv => ?_⟩
    obtain ⟨k, -, rfl⟩ := exists_single_eq_of_mem_vertices_onFinsupp hv
    exact (isCombinatorialSphere_link_single_stdSimplexBoundary m).1 k

/-- The standard `n`-simplex is a combinatorial `n`-manifold with boundary. -/
theorem isCombinatorialManifoldWithBoundary_stdSimplex (n : ℕ) :
    (stdSimplex n).IsCombinatorialManifoldWithBoundary n := by
  cases n with
  | zero =>
    refine (isCombinatorialManifold_zero_iff _).1.2
      ⟨(finite_faces_stdSimplex_and_boundary 0).1, fun s hs => ?_⟩
    obtain ⟨u, -, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hs
    rw [Finset.card_image_of_injective _ single_one_injective]
    have h1 := Finset.card_le_univ u
    have h2 := Finset.card_pos.2 (Finset.image_nonempty.1 ((stdSimplex 0).nonempty_of_mem_faces hs))
    rw [Fintype.card_fin] at h1
    omega
  | succ m =>
    refine ⟨(finite_faces_stdSimplex_and_boundary (m + 1)).1, fun v hv => Or.inr ?_⟩
    obtain ⟨k, -, rfl⟩ := exists_single_eq_of_mem_vertices_onFinsupp hv
    exact (isCombinatorialSphere_link_single_stdSimplexBoundary m).2 k

/-- The standard segment is a combinatorial `1`-manifold with boundary and no combinatorial
`1`-manifold: the link of an end is a single vertex. -/
theorem not_isCombinatorialManifold_stdSimplex_one :
    ¬ (stdSimplex 1).IsCombinatorialManifold 1 := by
  intro h
  have hv : (Finsupp.single 0 1 : Fin 2 →₀ ℝ) ∈ (stdSimplex 1).vertices :=
    (single_mem_vertices_onFinsupp _ 0).2 (Finset.singleton_nonempty 0)
  obtain ⟨a, b, hab, hfaces⟩ := (isCombinatorialManifold_one_iff _).1.1 h |>.2 _ hv
  have hone : ∀ c, ({c} : Finset (Fin 2 →₀ ℝ)) ∈
      ((stdSimplex 1).link {Finsupp.single 0 1}).faces → c = Finsupp.single 1 1 := by
    intro c hc
    obtain ⟨u, hu⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hc.1
    rw [← hu.2, ← Finset.image_singleton (fun i : Fin 2 => Finsupp.single i (1 : ℝ)) 0] at hc
    have hdisj := ((image_single_mem_faces_link_stdSimplex 1 {0} u).1 hc).2
    have hmem : c ∈ u.image fun i : Fin 2 => Finsupp.single i (1 : ℝ) :=
      hu.2 ▸ Finset.mem_singleton_self c
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hmem
    have hi0 : i ≠ 0 := fun h0 => Finset.disjoint_singleton_left.1 hdisj (h0 ▸ hi)
    rw [(by decide : ∀ j : Fin 2, j ≠ 0 → j = 1) i hi0]
  exact hab ((hone a (hfaces ▸ Set.mem_insert _ _)).trans
    (hone b (hfaces ▸ Set.mem_insert_of_mem _ rfl)).symm)

/-- The boundary of a triangle is a combinatorial `n`-manifold only for `n = 1`. -/
theorem isCombinatorialManifold_stdSimplexBoundary_two_iff (n : ℕ) :
    (stdSimplexBoundary 2).IsCombinatorialManifold n ↔ n = 1 := by
  constructor
  · intro h
    match n, h with
    | 0, h =>
      exfalso
      have hedge : (({0, 1} : Finset (Fin 3)).image fun i => Finsupp.single i (1 : ℝ)) ∈
          (stdSimplexBoundary 2).faces :=
        (image_single_mem_faces_stdSimplexBoundary 2 {0, 1}).2 (by decide)
      have hcard := ((isCombinatorialManifold_zero_iff _).1.1 h).2 _ hedge
      rw [Finset.card_image_of_injective _ single_one_injective] at hcard
      exact absurd hcard (by decide)
    | 1, _ => rfl
    | m + 2, h =>
      exfalso
      have hv : (Finsupp.single 0 1 : Fin 3 →₀ ℝ) ∈ (stdSimplexBoundary 2).vertices :=
        (single_mem_vertices_onFinsupp _ 0).2 (by decide)
      refine infinite_space_of_isCombinatorialSphere (h.2 _ hv) ?_
      rw [space_eq_of_faces_eq_image_singleton (S := {Finsupp.single 1 1, Finsupp.single 2 1})
        (by rw [faces_link_vertex_stdSimplexBoundary_two, Set.image_pair])]
      exact Set.toFinite _
  · rintro rfl
    exact isCombinatorialManifold_stdSimplexBoundary 1

/-- The path with two edges is a combinatorial `1`-manifold with boundary that has both kinds
of vertex: the link of the middle vertex consists of the two ends and is a combinatorial
`0`-sphere, and the link of each end is the middle vertex alone, a combinatorial `0`-ball. So
the path is no combinatorial `1`-manifold. -/
theorem isCombinatorialManifoldWithBoundary_onFinsupp_twoEdges :
    (onFinsupp (𝕜 := ℝ) twoEdges).IsCombinatorialManifoldWithBoundary 1 ∧
      ((onFinsupp (𝕜 := ℝ) twoEdges).link {Finsupp.single 1 1}).IsCombinatorialSphere 0 ∧
      ((onFinsupp (𝕜 := ℝ) twoEdges).link {Finsupp.single 0 1}).IsCombinatorialBall 0 ∧
      ((onFinsupp (𝕜 := ℝ) twoEdges).link {Finsupp.single 2 1}).IsCombinatorialBall 0 ∧
      ¬ (onFinsupp (𝕜 := ℝ) twoEdges).IsCombinatorialManifold 1 := by
  have hne : ∀ i j : Fin 3, i ≠ j →
      ({Finsupp.single i 1} : Finset (Fin 3 →₀ ℝ)) ≠ {Finsupp.single j 1} :=
    fun i j hij h => hij (single_one_injective (Finset.singleton_injective h))
  have hlink1 : ((onFinsupp (𝕜 := ℝ) twoEdges).link {Finsupp.single 1 1}).faces =
      {{Finsupp.single 0 1}, {Finsupp.single 2 1}} := by
    rw [← Finset.image_singleton (fun i : Fin 3 => Finsupp.single i (1 : ℝ)) 1,
      faces_link_onFinsupp, setOf_mem_faces_twoEdges_disjoint.1]
    simp [Set.image_insert_eq]
  have hlink0 : ((onFinsupp (𝕜 := ℝ) twoEdges).link {Finsupp.single 0 1}).faces =
      {{Finsupp.single 1 1}} := by
    rw [← Finset.image_singleton (fun i : Fin 3 => Finsupp.single i (1 : ℝ)) 0,
      faces_link_onFinsupp, setOf_mem_faces_twoEdges_disjoint.2.1]
    simp
  have hlink2 : ((onFinsupp (𝕜 := ℝ) twoEdges).link {Finsupp.single 2 1}).faces =
      {{Finsupp.single 1 1}} := by
    rw [← Finset.image_singleton (fun i : Fin 3 => Finsupp.single i (1 : ℝ)) 2,
      faces_link_onFinsupp, setOf_mem_faces_twoEdges_disjoint.2.2]
    simp
  have hsph : ((onFinsupp (𝕜 := ℝ) twoEdges).link {Finsupp.single 1 1}).IsCombinatorialSphere 0 :=
    (isCombinatorialSphere_zero_iff _).2 ⟨_, _,
      fun h => absurd (single_one_injective h) (by decide), hlink1⟩
  have hball0 : ((onFinsupp (𝕜 := ℝ) twoEdges).link {Finsupp.single 0 1}).IsCombinatorialBall 0 :=
    (isCombinatorialBall_zero_iff _).2 ⟨_, hlink0⟩
  have hball2 : ((onFinsupp (𝕜 := ℝ) twoEdges).link {Finsupp.single 2 1}).IsCombinatorialBall 0 :=
    (isCombinatorialBall_zero_iff _).2 ⟨_, hlink2⟩
  refine ⟨⟨finite_faces_onFinsupp twoEdges, fun v hv => ?_⟩, hsph, hball0, hball2, fun h => ?_⟩
  · obtain ⟨i, -, rfl⟩ := exists_single_eq_of_mem_vertices_onFinsupp hv
    fin_cases i
    · exact Or.inr hball0
    · exact Or.inl hsph
    · exact Or.inr hball2
  · have hv : (Finsupp.single 0 1 : Fin 3 →₀ ℝ) ∈ (onFinsupp (𝕜 := ℝ) twoEdges).vertices :=
      (single_mem_vertices_onFinsupp _ 0).2 ⟨Finset.singleton_nonempty 0, Or.inl (by simp)⟩
    obtain ⟨a, b, hab, hfaces⟩ := ((isCombinatorialManifold_one_iff _).1.1 h).2 _ hv
    rw [hlink0] at hfaces
    have ha : ({a} : Finset (Fin 3 →₀ ℝ)) = {Finsupp.single 1 1} :=
      Set.mem_singleton_iff.1 (hfaces ▸ Set.mem_insert _ _)
    have hb : ({b} : Finset (Fin 3 →₀ ℝ)) = {Finsupp.single 1 1} :=
      Set.mem_singleton_iff.1 (hfaces ▸ Set.mem_insert_of_mem _ rfl)
    exact hab (Finset.singleton_injective (ha.trans hb.symm))

/-- The triod, three edges with a common end, is no combinatorial `1`-manifold with boundary:
the link of the common end consists of three vertices. -/
theorem not_isCombinatorialManifoldWithBoundary_onFinsupp_triod :
    ¬ (onFinsupp (𝕜 := ℝ) triod).IsCombinatorialManifoldWithBoundary 1 := by
  intro h
  have hv : (Finsupp.single 0 1 : Fin 4 →₀ ℝ) ∈ (onFinsupp (𝕜 := ℝ) triod).vertices :=
    (single_mem_vertices_onFinsupp _ 0).2 ⟨Finset.singleton_nonempty 0, Or.inl (by simp)⟩
  have hlink : ((onFinsupp (𝕜 := ℝ) triod).link {Finsupp.single 0 1}).faces =
      {{Finsupp.single 1 1}, {Finsupp.single 2 1}, {Finsupp.single 3 1}} := by
    rw [← Finset.image_singleton (fun i : Fin 4 => Finsupp.single i (1 : ℝ)) 0,
      faces_link_onFinsupp, setOf_mem_faces_triod_disjoint]
    simp [Set.image_insert_eq]
  have hne : ∀ i j : Fin 4, i ≠ j →
      ({Finsupp.single i 1} : Finset (Fin 4 →₀ ℝ)) ≠ {Finsupp.single j 1} :=
    fun i j hij h => hij (single_one_injective (Finset.singleton_injective h))
  rcases ((isCombinatorialManifold_one_iff _).2.1 h).2 _ hv with ⟨a, b, -, hab⟩ | ⟨a, ha⟩
  · rw [hlink] at hab
    have h1 : ({Finsupp.single 1 1} : Finset (Fin 4 →₀ ℝ)) ∈ ({{a}, {b}} : Set _) :=
      hab ▸ Set.mem_insert _ _
    have h2 : ({Finsupp.single 2 1} : Finset (Fin 4 →₀ ℝ)) ∈ ({{a}, {b}} : Set _) :=
      hab ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    have h3 : ({Finsupp.single 3 1} : Finset (Fin 4 →₀ ℝ)) ∈ ({{a}, {b}} : Set _) :=
      hab ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    · exact hne 1 2 (by decide) (h1.trans h2.symm)
    · exact hne 1 2 (by decide) (h1.trans h2.symm)
    · exact hne 1 3 (by decide) (h1.trans h3.symm)
    · exact hne 2 3 (by decide) (h2.trans h3.symm)
    · exact hne 2 3 (by decide) (h2.trans h3.symm)
    · exact hne 1 3 (by decide) (h1.trans h3.symm)
    · exact hne 1 2 (by decide) (h1.trans h2.symm)
    · exact hne 1 2 (by decide) (h1.trans h2.symm)
  · rw [hlink] at ha
    have h1 : ({Finsupp.single 1 1} : Finset (Fin 4 →₀ ℝ)) ∈ ({{a}} : Set _) :=
      ha ▸ Set.mem_insert _ _
    have h2 : ({Finsupp.single 2 1} : Finset (Fin 4 →₀ ℝ)) ∈ ({{a}} : Set _) :=
      ha ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    exact hne 1 2 (by decide) (h1.trans h2.symm)

end Manifold

end Geometry.SimplicialComplex.BasicSanity
