/-
Tests for finite simplicial triangulations.
-/
import Canon.Triangulation.Basic
import Canon.Lemmas.Topology.SimplexBallHomeomorph
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.NoetherianSpace

/-!
# Tests for `TriangulationB` and `TriangulationB.simplex`

Closed faces are convex hulls of basis vectors; the realisation of the full complex is the
standard simplex and that of the complex without edges is the set of vertices; the realisation is
the space of one of Mathlib's geometric simplicial complexes.  The simplices of a triangulation
form one of Mathlib's abstract simplicial complexes, and triangulations are exactly the pairs of
such a complex on the vertices `0, …, n - 1` and a homeomorphism from its realisation.  Examples of
triangulations: the interval, balls (one simplex), spheres (the boundary of a simplex; the
`3`-sphere has five tetrahedra), finite discrete spaces.  Non-example: the Cantor space.
Properties: a triangulated space is compact and Hausdorff; simplices are compact, cover the space,
and two of them meet in the simplex spanned by their common vertices; the simplex of a face is
homeomorphic to a standard simplex, and for the identity triangulation of a realisation it is the
convex hull of the basis vectors of its vertices; the space is the quotient of the disjoint union
of its simplices, glued along their common faces.
-/

namespace TriangulationSanity

open Set AbstractSimplicialComplex

/-! ### Closed faces -/

section ClosedFace

variable {ι : Type*} [Fintype ι]

/-- Property. A closed face lies in the standard simplex. -/
theorem closedFace_subset_stdSimplex (s : Finset ι) : closedFace s ⊆ stdSimplex ℝ ι :=
  fun _ hx => hx.1

/-- Property. A larger vertex set spans a larger closed face. -/
theorem closedFace_mono {s t : Finset ι} (h : s ⊆ t) : closedFace s ⊆ closedFace t :=
  fun _ hx => ⟨hx.1, fun i hi => hx.2 i fun his => hi (h his)⟩

/-- Property. Two closed faces meet in the closed face spanned by the common vertices. -/
theorem closedFace_inter [DecidableEq ι] (s t : Finset ι) :
    closedFace s ∩ closedFace t = closedFace (s ∩ t) := by
  ext x
  constructor
  · rintro ⟨hs, ht⟩
    refine ⟨hs.1, fun i hi => ?_⟩
    by_cases his : i ∈ s
    · exact ht.2 i fun hit => hi (Finset.mem_inter.2 ⟨his, hit⟩)
    · exact hs.2 i his
  · intro hx
    exact ⟨closedFace_mono Finset.inter_subset_left hx,
      closedFace_mono Finset.inter_subset_right hx⟩

/-- Value. The closed face spanned by all vertices is the standard simplex. -/
theorem closedFace_univ : closedFace (Finset.univ : Finset ι) = stdSimplex ℝ ι := by
  ext x
  simp [closedFace]

/-- Value. The closed face spanned by no vertex is empty. -/
theorem closedFace_empty : closedFace (∅ : Finset ι) = ∅ := by
  ext x
  simp only [closedFace, Finset.notMem_empty, not_false_eq_true, forall_const, mem_ofPred_eq,
    mem_empty_iff_false, iff_false, not_and]
  intro hx h
  have := hx.2
  simp [h] at this

/-- Value. The closed face spanned by one vertex is the corresponding basis vector. -/
theorem closedFace_singleton [DecidableEq ι] (i : ι) :
    closedFace ({i} : Finset ι) = {Pi.single i (1 : ℝ)} := by
  ext x
  simp only [closedFace, Finset.mem_singleton, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨hx, h0⟩
    funext j
    by_cases hj : j = i
    · subst hj
      have h1 := hx.2
      rw [Finset.sum_eq_single j (fun b _ hb => h0 b hb)
        (fun h => absurd (Finset.mem_univ j) h)] at h1
      simp [h1]
    · simp [hj, h0 j hj]
  · rintro rfl
    exact ⟨single_mem_stdSimplex ℝ i, fun j hj => by simp [hj]⟩

/-- Property. The closed face spanned by `s` is the convex hull of the basis vectors with index
in `s`. -/
theorem closedFace_eq_convexHull [DecidableEq ι] (s : Finset ι) :
    closedFace s = convexHull ℝ ((fun i : ι => Pi.single i (1 : ℝ)) '' (s : Set ι)) := by
  apply Subset.antisymm
  · rintro x ⟨hx, h0⟩
    have hsum : ∑ i ∈ s, x i = 1 := by
      rw [← hx.2]
      exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => h0 i hi
    have hx' : x = ∑ i ∈ s, x i • (Pi.single i (1 : ℝ) : ι → ℝ) := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_ite_eq]
      split_ifs with hj
      · rfl
      · exact h0 j hj
    rw [hx']
    refine Convex.sum_mem (convex_convexHull ℝ _) (fun i _ => hx.1 i) hsum fun i hi => ?_
    exact subset_convexHull ℝ _ ⟨i, hi, rfl⟩
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨single_mem_stdSimplex ℝ i, fun j hj => by
        have : j ≠ i := fun h => hj (h ▸ hi)
        simp [this]⟩
    · intro x hx y hy a b ha hb hab
      refine ⟨convex_stdSimplex ℝ ι hx.1 hy.1 ha hb hab, fun i hi => ?_⟩
      simp [hx.2 i hi, hy.2 i hi]

/-- Property. A closed face is closed. -/
theorem isClosed_closedFace (s : Finset ι) : IsClosed (closedFace s) := by
  have : closedFace s = stdSimplex ℝ ι ∩ ⋂ i ∈ {i | i ∉ s}, {x : ι → ℝ | x i = 0} := by
    ext x
    simp [closedFace]
  rw [this]
  exact (isClosed_stdSimplex ℝ ι).inter
    (isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const)

end ClosedFace

/-! ### Realisations -/

section Realization

variable {ι : Type*} [Fintype ι]

/-- Example. The realisation of the full simplex on `ι` is the standard simplex. -/
theorem realization_top : (⊤ : AbstractSimplicialComplex ι).stdRealization = stdSimplex ℝ ι := by
  apply Subset.antisymm
  · intro x hx
    simp only [stdRealization, mem_iUnion] at hx
    obtain ⟨s, -, hx⟩ := hx
    exact hx.1
  · intro x hx
    simp only [stdRealization, mem_iUnion]
    refine ⟨Finset.univ, ?_, by rw [closedFace_univ]; exact hx⟩
    show Finset.univ ∈ {s : Finset ι | s.Nonempty}
    by_contra h
    have hι : IsEmpty ι := by
      rw [← not_nonempty_iff]
      intro hne
      exact h Finset.univ_nonempty
    have := hx.2
    simp at this

/-- Example. The realisation of the complex without faces of positive dimension is the set of
basis vectors. -/
theorem realization_bot [DecidableEq ι] :
    (⊥ : AbstractSimplicialComplex ι).stdRealization = range fun i : ι => Pi.single i (1 : ℝ) := by
  ext x
  simp only [stdRealization, mem_iUnion, mem_range]
  constructor
  · rintro ⟨s, ⟨v, rfl⟩, hx⟩
    rw [closedFace_singleton] at hx
    exact ⟨v, hx.symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨{i}, ⟨i, rfl⟩, by rw [closedFace_singleton]; rfl⟩

/-- Property. A point lies in the realisation exactly when it lies in the standard simplex and
the set of indices where it does not vanish is a face. -/
theorem mem_realization_iff_support [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (x : ι → ℝ) :
    x ∈ K.stdRealization ↔
      x ∈ stdSimplex ℝ ι ∧ (Finset.univ.filter fun i => x i ≠ 0) ∈ K.faces := by
  simp only [stdRealization, mem_iUnion]
  constructor
  · rintro ⟨s, hs, hx, h0⟩
    refine ⟨hx, (K.isRelLowerSet_faces hs).2 ?_ ?_⟩
    · intro i hi
      by_contra his
      exact (Finset.mem_filter.1 hi).2 (h0 i his)
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h1 := hx.2
      rw [Finset.sum_eq_zero] at h1
      · exact zero_ne_one h1
      · intro i _
        by_contra hi
        have : i ∈ (Finset.univ.filter fun i => x i ≠ 0) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
        rw [hne] at this
        exact absurd this (Finset.notMem_empty i)
  · rintro ⟨hx, hs⟩
    refine ⟨_, hs, hx, fun i hi => ?_⟩
    by_contra h
    exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)

/-- Property. The realisation lies in the standard simplex. -/
theorem realization_subset_stdSimplex (K : AbstractSimplicialComplex ι) :
    K.stdRealization ⊆ stdSimplex ℝ ι := by
  intro x hx
  simp only [stdRealization, mem_iUnion] at hx
  obtain ⟨s, -, hx⟩ := hx
  exact hx.1

/-- Property. A subcomplex has a smaller realisation. -/
theorem realization_mono {K L : AbstractSimplicialComplex ι} (h : K ≤ L) :
    K.stdRealization ⊆ L.stdRealization := by
  intro x hx
  simp only [stdRealization, mem_iUnion] at hx ⊢
  obtain ⟨s, hs, hx⟩ := hx
  exact ⟨s, h hs, hx⟩

/-- Property. The realisation of a finite complex is closed. -/
theorem isClosed_realization (K : AbstractSimplicialComplex ι) : IsClosed K.stdRealization := by
  classical
  unfold stdRealization
  exact (Set.toFinite K.faces).isClosed_biUnion fun s _ => isClosed_closedFace s

/-- Property. The realisation of a finite complex is compact. -/
theorem isCompact_realization (K : AbstractSimplicialComplex ι) : IsCompact K.stdRealization :=
  (isCompact_stdSimplex ℝ ι).of_isClosed_subset (isClosed_realization K)
    (realization_subset_stdSimplex K)

/-- Property. Every vertex lies in the realisation, as a basis vector. -/
theorem single_mem_realization [DecidableEq ι] (K : AbstractSimplicialComplex ι) (i : ι) :
    Pi.single i (1 : ℝ) ∈ K.stdRealization := by
  simp only [stdRealization, mem_iUnion]
  exact ⟨{i}, K.singleton_mem i, by rw [closedFace_singleton]; rfl⟩

/-- Non-example. The midpoint of the two vertices of the complex with two vertices and no edge is
not in the realisation. -/
theorem midpoint_notMem_realization_bot :
    (fun _ : Fin 2 => (1 / 2 : ℝ)) ∉ (⊥ : AbstractSimplicialComplex (Fin 2)).stdRealization := by
  rw [realization_bot]
  rintro ⟨i, hi⟩
  have := congrFun hi i
  simp at this

/-- Example. The midpoint of the two vertices of an edge lies in the realisation of the edge. -/
theorem midpoint_mem_realization_top :
    (fun _ : Fin 2 => (1 / 2 : ℝ)) ∈ (⊤ : AbstractSimplicialComplex (Fin 2)).stdRealization := by
  rw [realization_top]
  refine ⟨fun _ => by norm_num, ?_⟩
  simp

omit [Fintype ι] in
/-- Property. The basis vectors of `ι → ℝ` are pairwise distinct. -/
theorem single_one_injective [DecidableEq ι] :
    Function.Injective fun i : ι => (Pi.single i (1 : ℝ) : ι → ℝ) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  simp [hij] at this

/-- Link with Mathlib. The realisation of `K` is the underlying space of a geometric simplicial
complex in `ι → ℝ`, in the sense of Mathlib: its faces are the sets of basis vectors with indices
in a face of `K`. -/
theorem exists_simplicialComplex_space_eq [DecidableEq ι] (K : AbstractSimplicialComplex ι) :
    ∃ S : Geometry.SimplicialComplex ℝ (ι → ℝ),
      S.faces = (fun s : Finset ι => s.image fun i => Pi.single i (1 : ℝ)) '' K.faces ∧
        S.space = K.stdRealization := by
  have hinj := single_one_injective (ι := ι)
  have hcoe : ∀ s : Finset ι, ((s.image fun i => (Pi.single i (1 : ℝ) : ι → ℝ) : Finset (ι → ℝ)) :
      Set (ι → ℝ)) = (fun i : ι => (Pi.single i (1 : ℝ) : ι → ℝ)) '' (s : Set ι) := fun s => by
    rw [Finset.coe_image]
  refine ⟨{
    faces := (fun s : Finset ι => s.image fun i => Pi.single i (1 : ℝ)) '' K.faces
    isRelLowerSet_faces := ?_
    indep := ?_
    inter_subset_convexHull := ?_ }, rfl, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨(K.isRelLowerSet_faces hs).1.image _, ?_⟩
    intro t hts ht
    refine ⟨s.filter fun i => (Pi.single i (1 : ℝ) : ι → ℝ) ∈ t, ?_, ?_⟩
    · refine (K.isRelLowerSet_faces hs).2 (Finset.filter_subset _ _) ?_
      obtain ⟨y, hy⟩ := ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (hts hy)
      exact ⟨i, Finset.mem_filter.2 ⟨hi, hy⟩⟩
    · ext y
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨i, ⟨-, hi⟩, rfl⟩
        exact hi
      · intro hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (hts hy)
        exact ⟨i, ⟨hi, hy⟩, rfl⟩
  · rintro _ ⟨s, -, rfl⟩
    have h := ((Pi.linearIndependent_single_one ι ℝ).affineIndependent ℝ).range
    refine h.mono ?_
    rw [hcoe]
    exact image_subset_range _ _
  · rintro _ _ ⟨s, -, rfl⟩ ⟨t, -, rfl⟩
    rw [hcoe, hcoe, ← image_inter hinj, ← closedFace_eq_convexHull, ← closedFace_eq_convexHull,
      ← Finset.coe_inter, ← closedFace_eq_convexHull, closedFace_inter]
  · ext x
    simp only [Geometry.SimplicialComplex.space, stdRealization, mem_iUnion, mem_image,
      exists_prop]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, hx⟩
      rw [hcoe, ← closedFace_eq_convexHull] at hx
      exact ⟨s, hs, hx⟩
    · rintro ⟨s, hs, hx⟩
      refine ⟨_, ⟨s, hs, rfl⟩, ?_⟩
      rw [hcoe, ← closedFace_eq_convexHull]
      exact hx


/-- Property. The realisation carries the quotient topology of the disjoint union of the closed
faces spanned by the faces of the complex: it is obtained from these simplices by gluing them
along their common faces. -/
theorem isQuotientMap_sigma_closedFace (K : AbstractSimplicialComplex ι) :
    Topology.IsQuotientMap fun p : Σ s : K.faces, closedFace (s : Finset ι) =>
      (⟨p.2.1, mem_iUnion₂.2 ⟨p.1.1, p.1.2, p.2.2⟩⟩ : K.stdRealization) := by
  have hc : ∀ s : K.faces, CompactSpace (closedFace (s : Finset ι)) := fun s =>
    isCompact_iff_compactSpace.1 ((isCompact_stdSimplex ℝ ι).of_isClosed_subset
      (isClosed_closedFace _) (closedFace_subset_stdSimplex _))
  have hcont : Continuous fun p : Σ s : K.faces, closedFace (s : Finset ι) =>
      (⟨p.2.1, mem_iUnion₂.2 ⟨p.1.1, p.1.2, p.2.2⟩⟩ : K.stdRealization) :=
    continuous_sigma fun s => Continuous.subtype_mk continuous_subtype_val _
  refine hcont.isClosedMap.isQuotientMap hcont ?_
  rintro ⟨x, hx⟩
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
  exact ⟨⟨⟨s, hs⟩, ⟨x, hxs⟩⟩, rfl⟩

/-- Property. Relabelling the vertices by a bijection `σ` carries the closed face spanned by `s`
onto the closed face spanned by the image of `s`. -/
theorem image_closedFace_equiv {ι' : Type*} [Fintype ι'] (σ : ι ≃ ι') (s : Finset ι) :
    (fun x : ι → ℝ => x ∘ σ.symm) '' closedFace s = closedFace (s.map σ.toEmbedding) := by
  ext y
  constructor
  · rintro ⟨x, ⟨⟨h0, h1⟩, hs⟩, rfl⟩
    refine ⟨⟨fun i' => h0 _, ?_⟩, fun i' hi' => hs _ fun h => hi' ?_⟩
    · rw [← h1]
      exact Equiv.sum_comp σ.symm x
    · rw [Finset.mem_map_equiv]
      exact h
  · rintro ⟨⟨h0, h1⟩, hs⟩
    refine ⟨y ∘ σ, ⟨⟨fun i => h0 _, ?_⟩, fun i hi => hs _ fun h => hi ?_⟩, ?_⟩
    · rw [← h1]
      exact Equiv.sum_comp σ y
    · rw [Finset.mem_map_equiv] at h
      simpa using h
    · ext i'
      simp

/-- Property. A bijection of the vertices that carries the faces of `K` onto the faces of `K'`,
a combinatorial isomorphism, carries the realisation of `K` onto the realisation of `K'`. -/
theorem image_realization_equiv {ι' : Type*} [Fintype ι'] (σ : ι ≃ ι')
    (K : AbstractSimplicialComplex ι) (K' : AbstractSimplicialComplex ι')
    (h : ∀ s : Finset ι, s ∈ K.faces ↔ s.map σ.toEmbedding ∈ K'.faces) :
    (fun x : ι → ℝ => x ∘ σ.symm) '' K.stdRealization = K'.stdRealization := by
  simp only [stdRealization, image_iUnion, image_closedFace_equiv]
  ext y
  simp only [mem_iUnion]
  constructor
  · rintro ⟨s, hs, hy⟩
    exact ⟨_, (h s).1 hs, hy⟩
  · rintro ⟨t, ht, hy⟩
    have ht' : (t.map σ.symm.toEmbedding).map σ.toEmbedding = t := by
      ext i'
      simp
    exact ⟨t.map σ.symm.toEmbedding, (h _).2 (ht'.symm ▸ ht), ht'.symm ▸ hy⟩

/-- Property. Combinatorially isomorphic complexes have homeomorphic realisations. -/
theorem nonempty_homeomorph_realization_of_equiv {ι' : Type*} [Fintype ι'] (σ : ι ≃ ι')
    (K : AbstractSimplicialComplex ι) (K' : AbstractSimplicialComplex ι')
    (h : ∀ s : Finset ι, s ∈ K.faces ↔ s.map σ.toEmbedding ∈ K'.faces) :
    Nonempty (K.stdRealization ≃ₜ K'.stdRealization) := by
  let e : (ι → ℝ) ≃ₜ (ι' → ℝ) := Homeomorph.piCongrLeft (Y := fun _ => ℝ) σ
  have he : ∀ x : ι → ℝ, e x = x ∘ σ.symm := by
    intro x
    ext i'
    obtain ⟨i, rfl⟩ := σ.surjective i'
    change Equiv.piCongrLeft (fun _ => ℝ) σ x (σ i) = x (σ.symm (σ i))
    rw [Equiv.piCongrLeft_apply_apply, Equiv.symm_apply_apply]
  have himg : e '' K.stdRealization = K'.stdRealization := by
    rw [← image_realization_equiv σ K K' h]
    exact image_congr fun x _ => he x
  exact ⟨(e.image K.stdRealization).trans (Homeomorph.setCongr himg)⟩

end Realization

/-! ### Triangulations -/

section Triangulations

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Link. The complex of a triangulation, as one of Mathlib's abstract simplicial complexes, has
the simplices of the triangulation as its faces. -/
theorem faces_complex (T : TriangulationB X) : T.complex.faces = T.faces :=
  rfl

/-- Link. The homeomorphism of a triangulation is defined on the realisation of its complex. -/
theorem realization_complex (T : TriangulationB X) :
    T.complex.stdRealization = ⋃ s ∈ T.faces, closedFace s :=
  rfl

/-- Link. The triangulation given by one of Mathlib's complexes `K` on `n` vertices and a
homeomorphism from its realisation has `n` vertices. -/
theorem numVertices_ofHomeomorph {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (e : K.stdRealization ≃ₜ X) : (TriangulationB.ofHomeomorph K e).numVertices = n :=
  rfl

/-- Link. The simplices of the triangulation given by one of Mathlib's complexes `K` and a
homeomorphism from its realisation are the faces of `K`. -/
theorem faces_ofHomeomorph {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (e : K.stdRealization ≃ₜ X) : (TriangulationB.ofHomeomorph K e).faces = K.faces :=
  rfl

/-- Link. The triangulation given by one of Mathlib's complexes `K` and a homeomorphism from its
realisation has the complex `K`. -/
theorem complex_ofHomeomorph {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (e : K.stdRealization ≃ₜ X) : (TriangulationB.ofHomeomorph K e).complex = K :=
  rfl

/-- Link. The triangulation given by one of Mathlib's complexes and a homeomorphism `e` from its
realisation has the homeomorphism `e`. -/
theorem toHomeomorph_ofHomeomorph {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (e : K.stdRealization ≃ₜ X) : (TriangulationB.ofHomeomorph K e).toHomeomorph = e :=
  rfl

/-- Link. Every triangulation is given by its complex and its homeomorphism. -/
theorem ofHomeomorph_complex (T : TriangulationB X) :
    TriangulationB.ofHomeomorph T.complex T.toHomeomorph = T :=
  rfl

/-- Link. Triangulations of `X` are exactly the pairs of one of Mathlib's abstract simplicial
complexes on the vertices `0, …, n - 1` and a homeomorphism from its realisation onto `X`. -/
theorem exists_eq_ofHomeomorph (T : TriangulationB X) :
    ∃ (n : ℕ) (K : AbstractSimplicialComplex (Fin n)) (e : K.stdRealization ≃ₜ X),
      T = TriangulationB.ofHomeomorph K e :=
  ⟨_, T.complex, T.toHomeomorph, rfl⟩

/-- Property. A set of vertices is a face of the complex of a triangulation exactly when it is a
simplex of the triangulation. -/
theorem mem_complex_iff (T : TriangulationB X) (s : Finset (Fin T.numVertices)) :
    s ∈ T.complex ↔ s ∈ T.faces :=
  Iff.rfl

/-- Property. The complex of a triangulation realises the triangulated space. -/
theorem nonempty_homeomorph_realization_complex (T : TriangulationB X) :
    Nonempty (T.complex.stdRealization ≃ₜ X) :=
  ⟨T.toHomeomorph⟩

/-- Property. The complex of a triangulation determines the triangulated space up to
homeomorphism: two spaces triangulated with the same number of vertices and the same complex are
homeomorphic. -/
theorem nonempty_homeomorph_of_complex_heq (T : TriangulationB X) (T' : TriangulationB Y)
    (hn : T.numVertices = T'.numVertices) (hK : HEq T.complex T'.complex) :
    Nonempty (X ≃ₜ Y) := by
  obtain ⟨n, K, e, rfl⟩ := exists_eq_ofHomeomorph T
  obtain ⟨n', K', e', rfl⟩ := exists_eq_ofHomeomorph T'
  dsimp only at hn hK
  subst hn
  obtain rfl : K = K' := eq_of_heq hK
  exact ⟨e.symm.trans e'⟩

/-- Property. The empty set is not a simplex of a triangulation. -/
theorem empty_notMem_faces (T : TriangulationB X) : (∅ : Finset (Fin T.numVertices)) ∉ T.faces :=
  fun h => Finset.not_nonempty_empty (T.nonempty_of_mem ∅ h)

/-- Property. The common vertices of two simplices, if there are any, span a simplex. -/
theorem inter_mem_faces (T : TriangulationB X) {s t : Finset (Fin T.numVertices)}
    (hs : s ∈ T.faces) (h : (s ∩ t).Nonempty) : s ∩ t ∈ T.faces :=
  T.down_closed s hs _ Finset.inter_subset_left h

/-- Property. The simplices of a triangulation are finite in number, and there are at least as
many of them as vertices. -/
theorem numVertices_le_ncard_faces (T : TriangulationB X) :
    T.faces.Finite ∧ T.numVertices ≤ T.faces.ncard := by
  refine ⟨Set.toFinite _, ?_⟩
  have h := Set.ncard_le_ncard (s := range fun v : Fin T.numVertices => ({v} : Finset _))
    (t := T.faces) (by rintro _ ⟨v, rfl⟩; exact T.singleton_mem v) (Set.toFinite _)
  rwa [Set.ncard_range_of_injective Finset.singleton_injective, Nat.card_fin] at h

/-- Property. A space with a triangulation is compact. -/
theorem compactSpace_of_triangulation (T : TriangulationB X) : CompactSpace X :=
  have : CompactSpace T.complex.stdRealization :=
    isCompact_iff_compactSpace.1 (isCompact_realization T.complex)
  T.toHomeomorph.compactSpace

/-- Non-example. The real line is not compact, so it has no triangulation by a finite complex. -/
theorem isEmpty_triangulation_real : IsEmpty (TriangulationB ℝ) :=
  ⟨fun T => by
    have := compactSpace_of_triangulation T
    exact noncompact_univ ℝ isCompact_univ⟩

/-- Property. A space with a triangulation is Hausdorff. -/
theorem t2Space_of_triangulation (T : TriangulationB X) : T2Space X :=
  T.toHomeomorph.t2Space

/-- Property. A space homeomorphic to a triangulated space is triangulated, by the same
complex. -/
theorem exists_triangulation_of_homeomorph (T : TriangulationB X) (e : X ≃ₜ Y) :
    ∃ T' : TriangulationB Y, T'.numVertices = T.numVertices ∧ HEq T'.complex T.complex :=
  ⟨.ofHomeomorph T.complex (T.toHomeomorph.trans e), rfl, HEq.rfl⟩

/-- Example. Every complex on the vertices `0, …, n - 1` triangulates its own realisation. -/
theorem exists_triangulation_realization {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) :
    ∃ T : TriangulationB K.stdRealization, T.numVertices = n ∧ HEq T.complex K :=
  ⟨.ofHomeomorph K (Homeomorph.refl _), rfl, HEq.rfl⟩

/-- Example. The closed unit ball of `ℝⁿ` is triangulated by one simplex with `n + 1` vertices:
every non-empty set of vertices is a face. -/
theorem exists_triangulation_closedBall (n : ℕ) :
    ∃ T : TriangulationB (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
      T.numVertices = n + 1 ∧ ∀ s : Finset (Fin T.numVertices), s.Nonempty → s ∈ T.complex.faces :=
  ⟨.ofHomeomorph (n := n + 1) ⊤ ((Homeomorph.setCongr realization_top).trans
    (Classical.choice (SimplexBall.nonempty_homeomorph_closedBall n))), rfl, fun _ hs => hs⟩

/-- Example. The closed unit ball of `ℝ³` has a triangulation with exactly one tetrahedron. -/
theorem exists_triangulation_closedBall_three :
    ∃ T : TriangulationB (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1),
      Nat.card {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} = 1 := by
  refine ⟨.ofHomeomorph (n := 4) ⊤ ((Homeomorph.setCongr realization_top).trans
    (Classical.choice (SimplexBall.nonempty_homeomorph_closedBall 3))), ?_⟩
  show Nat.card {s : Finset (Fin 4) // s ∈ (⊤ : AbstractSimplicialComplex (Fin 4)) ∧
    s.card = 4} = 1
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨⟨Finset.univ, Finset.univ_nonempty, by simp⟩⟩⟩
  rintro ⟨s, -, hs⟩ ⟨t, -, ht⟩
  rw [Subtype.mk.injEq, Finset.eq_univ_of_card s (by simpa using hs),
    Finset.eq_univ_of_card t (by simpa using ht)]

/-- The complex of the proper faces of the simplex with `n + 2` vertices. -/
def boundaryComplex (n : ℕ) : AbstractSimplicialComplex (Fin (n + 2)) where
  faces := {s | s.Nonempty ∧ s ≠ Finset.univ}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, fun t hts ht => ⟨ht, fun h => hs.2 ?_⟩⟩
    rw [h] at hts
    exact Finset.univ_subset_iff.1 hts
  singleton_mem v := ⟨Finset.singleton_nonempty v, fun h => by
    have := congrArg Finset.card h
    simp at this⟩

/-- Example. The realisation of the complex of the proper faces of a simplex is the boundary of
the standard simplex: the points with at least one vanishing coordinate. -/
theorem realization_boundaryComplex (n : ℕ) :
    (boundaryComplex n).stdRealization =
      {x : Fin (n + 2) → ℝ | x ∈ stdSimplex ℝ (Fin (n + 2)) ∧ ∃ j, x j = 0} := by
  ext x
  rw [mem_realization_iff_support]
  simp only [mem_ofPred_eq]
  refine and_congr_right fun hx => ?_
  constructor
  · rintro ⟨-, hne⟩
    by_contra hall
    push Not at hall
    exact hne (Finset.eq_univ_of_forall fun j => Finset.mem_filter.2 ⟨Finset.mem_univ j, hall j⟩)
  · rintro ⟨j, hj⟩
    refine ⟨?_, fun h => ?_⟩
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h1 := hx.2
      rw [Finset.sum_eq_zero] at h1
      · exact zero_ne_one h1
      · intro i _
        by_contra hi
        have : i ∈ (Finset.univ.filter fun i => x i ≠ 0) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
        rw [hne] at this
        exact absurd this (Finset.notMem_empty i)
    · have : j ∈ (Finset.univ.filter fun i => x i ≠ 0) := by
        rw [h]
        exact Finset.mem_univ j
      exact (Finset.mem_filter.1 this).2 hj

/-- Example. The unit sphere of `ℝⁿ⁺¹` is triangulated by the boundary of the simplex with
`n + 2` vertices: the faces are the non-empty proper sets of vertices. -/
theorem exists_triangulation_sphere (n : ℕ) :
    ∃ T : TriangulationB (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      T.numVertices = n + 2 ∧
        ∀ s : Finset (Fin T.numVertices), s ∈ T.complex.faces ↔ s.Nonempty ∧ s ≠ Finset.univ :=
  ⟨.ofHomeomorph (boundaryComplex n)
    ((Homeomorph.setCongr (realization_boundaryComplex n)).trans
      (Classical.choice (SimplexBall.nonempty_homeomorph_sphere n))), rfl, fun _ => Iff.rfl⟩

/-- Example. The `3`-sphere has a triangulation with exactly five tetrahedra, the boundary of the
`4`-simplex. -/
theorem exists_triangulation_sphere_three :
    ∃ T : TriangulationB (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Nat.card {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} = 5 := by
  refine ⟨.ofHomeomorph (boundaryComplex 3)
    ((Homeomorph.setCongr (realization_boundaryComplex 3)).trans
      (Classical.choice (SimplexBall.nonempty_homeomorph_sphere 3))), ?_⟩
  show Nat.card {s : Finset (Fin 5) // s ∈ boundaryComplex 3 ∧ s.card = 4} = 5
  have : ∀ s : Finset (Fin 5), (s ∈ boundaryComplex 3 ∧ s.card = 4) ↔
      s ∈ (Finset.univ.filter fun s : Finset (Fin 5) => s.card = 4) := by
    intro s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro hs
      refine ⟨⟨Finset.card_pos.1 (by rw [hs]; norm_num), fun h => ?_⟩, hs⟩
      rw [h] at hs
      simp at hs
  rw [Nat.card_congr (Equiv.subtypeEquivRight this), Nat.card_eq_fintype_card,
    Fintype.card_coe]
  decide

/-- Example. The unit interval is triangulated by one edge. -/
theorem exists_triangulation_unitInterval :
    ∃ T : TriangulationB unitInterval, T.numVertices = 2 ∧
      ∀ s : Finset (Fin T.numVertices), s.Nonempty → s ∈ T.complex.faces :=
  ⟨.ofHomeomorph (n := 2) ⊤
    ((Homeomorph.setCongr realization_top).trans stdSimplexHomeomorphUnitInterval), rfl,
    fun _ hs => hs⟩

/-- Example. The discrete space with two points is triangulated by two vertices and no edge. -/
theorem exists_triangulation_bool :
    ∃ T : TriangulationB Bool,
      ∀ s : Finset (Fin T.numVertices), s ∈ T.complex.faces → s.card = 1 := by
  classical
  let g : Bool → (⊥ : AbstractSimplicialComplex (Fin 2)).stdRealization := fun b =>
    ⟨Pi.single (if b then 1 else 0) 1, by rw [realization_bot]; exact mem_range_self _⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      have h := congrArg (fun x => x.1 (1 : Fin 2)) hab
      cases a <;> cases b <;> simp [g] at h ⊢
    · rintro ⟨x, hx⟩
      rw [realization_bot] at hx
      obtain ⟨i, rfl⟩ := hx
      fin_cases i
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  refine ⟨.ofHomeomorph (n := 2) ⊥
    ((Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg)
      continuous_of_discreteTopology).symm), ?_⟩
  rintro s ⟨v, rfl⟩
  exact Finset.card_singleton v

/-- Property. A triangulation of a finite space has as many vertices as the space has points, and
no simplex of positive dimension. -/
theorem numVertices_eq_card_of_finite [Finite X] (T : TriangulationB X) :
    T.numVertices = Nat.card X ∧ ∀ s ∈ T.complex.faces, s.card = 1 := by
  classical
  have hfin : Finite T.complex.stdRealization := Finite.of_equiv X T.toHomeomorph.symm.toEquiv
  have hfaces : ∀ s ∈ T.complex.faces, s.card = 1 := by
    intro s hs
    by_contra hcard
    have hne := (T.complex.isRelLowerSet_faces hs).1
    have h2 : 1 < s.card := lt_of_le_of_ne (Finset.card_pos.2 hne) (Ne.symm hcard)
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 h2
    -- the segment from vertex `i` to vertex `j` lies in the realisation
    let γ : unitInterval → T.complex.stdRealization := fun t =>
      ⟨(1 - (t : ℝ)) • Pi.single i (1 : ℝ) + (t : ℝ) • Pi.single j (1 : ℝ), by
        simp only [stdRealization, mem_iUnion]
        refine ⟨s, hs, ?_, ?_⟩
        · exact convex_stdSimplex ℝ _ (single_mem_stdSimplex ℝ i) (single_mem_stdSimplex ℝ j)
            (by linarith [t.2.2]) t.2.1 (by ring)
        · intro k hk
          have hki : k ≠ i := fun h => hk (h ▸ hi)
          have hkj : k ≠ j := fun h => hk (h ▸ hj)
          simp [hki, hkj]⟩
    have hγ : Function.Injective γ := by
      intro t t' h
      have := congrFun (congrArg Subtype.val h) j
      simp only [γ, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, hij.symm, if_false,
        mul_zero, zero_add, if_true, mul_one] at this
      exact Subtype.ext this
    have hinf : Infinite unitInterval := (Set.Icc_infinite (zero_lt_one' ℝ)).to_subtype
    have hfin' : Finite unitInterval := Finite.of_injective γ hγ
    exact not_finite unitInterval
  refine ⟨?_, hfaces⟩
  have hreal : T.complex.stdRealization =
      range fun i : Fin T.numVertices => Pi.single i (1 : ℝ) := by
    ext x
    constructor
    · intro hx
      simp only [stdRealization, mem_iUnion] at hx
      obtain ⟨s, hs, hx⟩ := hx
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (hfaces s hs)
      rw [closedFace_singleton] at hx
      exact ⟨v, hx.symm⟩
    · rintro ⟨i, rfl⟩
      exact single_mem_realization _ i
  have e : Fin T.numVertices ≃ T.complex.stdRealization :=
    (Equiv.ofInjective _ single_one_injective).trans (Equiv.setCongr hreal.symm)
  rw [← Nat.card_congr T.toHomeomorph.toEquiv, ← Nat.card_congr e, Nat.card_fin]

end Triangulations

/-! ### Simplices -/

section Simplices

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Property. The simplices spanned by the faces cover the space. -/
theorem iUnion_simplex (T : TriangulationB X) : ⋃ s ∈ T.complex.faces, T.simplex s = univ := by
  rw [eq_univ_iff_forall]
  intro x
  obtain ⟨y, rfl⟩ := T.toHomeomorph.surjective x
  have hy := y.2
  simp only [mem_iUnion] at hy
  obtain ⟨s, hs, hy⟩ := hy
  simp only [mem_iUnion]
  exact ⟨s, hs, y, hy, rfl⟩

/-- Property. Two simplices meet in the simplex spanned by their common vertices. -/
theorem simplex_inter (T : TriangulationB X) (s t : Finset (Fin T.numVertices)) :
    T.simplex s ∩ T.simplex t = T.simplex (s ∩ t) := by
  simp only [TriangulationB.simplex]
  rw [← image_inter T.toHomeomorph.injective, ← preimage_inter, closedFace_inter]

/-- Property. A larger vertex set spans a larger simplex. -/
theorem simplex_mono (T : TriangulationB X) {s t : Finset (Fin T.numVertices)} (h : s ⊆ t) :
    T.simplex s ⊆ T.simplex t :=
  image_mono (preimage_mono (closedFace_mono h))

/-- Property. The simplex spanned by an arbitrary set of vertices is the union of the simplices
spanned by the faces of the complex that are contained in it. -/
theorem simplex_eq_iUnion_subset (T : TriangulationB X) (s : Finset (Fin T.numVertices)) :
    T.simplex s = ⋃ t ∈ {t | t ∈ T.complex.faces ∧ t ⊆ s}, T.simplex t := by
  apply Subset.antisymm
  · rintro x ⟨y, hy, rfl⟩
    classical
    obtain ⟨hstd, hface⟩ := (mem_realization_iff_support T.complex y.1).1 y.2
    simp only [mem_iUnion]
    refine ⟨Finset.univ.filter fun i => y.1 i ≠ 0, ⟨hface, ?_⟩, y, ⟨hstd, ?_⟩, rfl⟩
    · intro i hi
      by_contra his
      exact (Finset.mem_filter.1 hi).2 (hy.2 i his)
    · intro i hi
      by_contra h
      exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
  · exact iUnion₂_subset fun t ht => simplex_mono T ht.2

/-- Value. The simplex spanned by no vertex is empty. -/
theorem simplex_empty (T : TriangulationB X) : T.simplex ∅ = ∅ := by
  simp only [TriangulationB.simplex, closedFace_empty, preimage_empty, image_empty]

/-- Value. The simplex spanned by all vertices is the whole space. -/
theorem simplex_univ (T : TriangulationB X) : T.simplex Finset.univ = univ := by
  simp only [TriangulationB.simplex, closedFace_univ]
  rw [eq_univ_iff_forall]
  intro x
  obtain ⟨y, rfl⟩ := T.toHomeomorph.surjective x
  exact ⟨y, realization_subset_stdSimplex T.complex y.2, rfl⟩

/-- Value. The simplex spanned by one vertex is a point. -/
theorem simplex_singleton (T : TriangulationB X) (i : Fin T.numVertices) :
    ∃ x : X, T.simplex {i} = {x} := by
  have hmem : Pi.single i (1 : ℝ) ∈ T.complex.stdRealization := single_mem_realization _ i
  refine ⟨T.toHomeomorph ⟨_, hmem⟩, ?_⟩
  simp only [TriangulationB.simplex]
  rw [closedFace_singleton]
  ext x
  simp only [mem_image, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    congr 1
    exact Subtype.ext hy
  · rintro rfl
    exact ⟨⟨_, hmem⟩, rfl, rfl⟩

/-- Property. Distinct vertices are distinct points of the space. -/
theorem simplex_singleton_injective (T : TriangulationB X) :
    Function.Injective fun i : Fin T.numVertices => T.simplex {i} := by
  intro i j h
  by_contra hij
  have h1 : T.simplex {i} ∩ T.simplex {j} = ∅ := by
    rw [simplex_inter, Finset.singleton_inter_of_notMem (by simpa using hij),
      simplex_empty]
  obtain ⟨x, hx⟩ := simplex_singleton T i
  have hxi : x ∈ T.simplex {i} := by rw [hx]; rfl
  have hxj : x ∈ T.simplex {j} := by
    rw [← show T.simplex {i} = T.simplex {j} from h]
    exact hxi
  have : x ∈ T.simplex {i} ∩ T.simplex {j} := ⟨hxi, hxj⟩
  rw [h1] at this
  exact this

/-- Property. Every simplex is compact. -/
theorem isCompact_simplex (T : TriangulationB X) (s : Finset (Fin T.numVertices)) :
    IsCompact (T.simplex s) := by
  have : CompactSpace T.complex.stdRealization :=
    isCompact_iff_compactSpace.1 (isCompact_realization T.complex)
  exact ((isClosed_closedFace s).preimage continuous_subtype_val).isCompact.image
    T.toHomeomorph.continuous

/-- Property. Every simplex is closed. -/
theorem isClosed_simplex (T : TriangulationB X) (s : Finset (Fin T.numVertices)) :
    IsClosed (T.simplex s) :=
  (T.toHomeomorph.isClosed_image).2 ((isClosed_closedFace s).preimage continuous_subtype_val)

/-- Value. For the triangulation of the realisation of a complex by the identity map, the simplex
of a face `s` is the geometric simplex spanned by `s`: the convex hull of the basis vectors of the
vertices of `s`. -/
theorem image_val_simplex_ofHomeomorph_refl {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    {s : Finset (Fin n)} (hs : s ∈ K.faces) :
    Subtype.val '' TriangulationB.simplex (.ofHomeomorph K (Homeomorph.refl K.stdRealization)) s =
      convexHull ℝ ((fun i : Fin n => Pi.single i (1 : ℝ)) '' (s : Set (Fin n))) := by
  rw [← closedFace_eq_convexHull]
  ext x
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact hz
  · intro hx
    have hxK : x ∈ K.stdRealization := mem_iUnion₂.2 ⟨s, hs, hx⟩
    exact ⟨⟨x, hxK⟩, ⟨⟨x, hxK⟩, hx, rfl⟩, rfl⟩

/-- Property. A homeomorphism carries the simplices of a triangulation onto the simplices of the
transported triangulation. -/
theorem simplex_trans (T : TriangulationB X) (e : X ≃ₜ Y) (s : Finset (Fin T.numVertices)) :
    TriangulationB.simplex (.ofHomeomorph T.complex (T.toHomeomorph.trans e)) s =
      e '' T.simplex s := by
  simp only [TriangulationB.simplex, Homeomorph.trans_apply]
  rw [← image_comp]
  rfl

/-- The closed face spanned by `s` is homeomorphic to the standard simplex on the vertices in
`s`, by restriction of the coordinates. -/
noncomputable def closedFaceHomeomorph {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) :
    closedFace s ≃ₜ stdSimplex ℝ s where
  toFun x := ⟨fun i => x.1 i, fun i => x.2.1.1 i, by
    rw [Finset.sum_coe_sort s fun i => x.1 i, ← x.2.1.2]
    exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => x.2.2 i hi⟩
  invFun y := ⟨fun i => if h : i ∈ s then y.1 ⟨i, h⟩ else 0, ⟨fun i => by
      by_cases h : i ∈ s
      · simp only [h, dif_pos]
        exact y.2.1 _
      · simp [h], by
      rw [← y.2.2, ← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by simp [hi]),
        ← Finset.sum_coe_sort s]
      exact Finset.sum_congr rfl fun i _ => by simp⟩, fun i hi => by simp [hi]⟩
  left_inv x := by
    ext i
    by_cases h : i ∈ s
    · simp [h]
    · simp [h, x.2.2 i h]
  right_inv y := by
    ext i
    simp
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_apply (i : ι)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    by_cases h : i ∈ s
    · simp only [h, dif_pos]
      exact (continuous_apply (⟨i, h⟩ : s)).comp continuous_subtype_val
    · simp only [h, dif_neg, not_false_eq_true]
      exact continuous_const

/-- Property. The simplex spanned by a face is homeomorphic to the standard simplex on the
vertices of the face. -/
theorem nonempty_homeomorph_simplex (T : TriangulationB X) (s : Finset (Fin T.numVertices))
    (hs : s ∈ T.complex.faces) : Nonempty (T.simplex s ≃ₜ stdSimplex ℝ s) := by
  have hsub : closedFace s ⊆ T.complex.stdRealization := by
    intro x hx
    simp only [stdRealization, mem_iUnion]
    exact ⟨s, hs, hx⟩
  let e₁ : T.simplex s ≃ₜ (Subtype.val ⁻¹' closedFace s : Set T.complex.stdRealization) :=
    (T.toHomeomorph.image _).symm
  let e₂ : (Subtype.val ⁻¹' closedFace s : Set T.complex.stdRealization) ≃ₜ closedFace s :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, hsub x.2⟩, x.2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨(e₁.trans e₂).trans (closedFaceHomeomorph s)⟩

/-- Property. The simplex spanned by a face with `k + 1` vertices is a closed ball of dimension
`k`; in particular every tetrahedron of a triangulation is a closed `3`-ball. -/
theorem nonempty_homeomorph_simplex_closedBall (T : TriangulationB X)
    (s : Finset (Fin T.numVertices)) (hs : s ∈ T.complex.faces) (k : ℕ) (hk : s.card = k + 1) :
    Nonempty (T.simplex s ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) := by
  obtain ⟨e⟩ := nonempty_homeomorph_simplex T s hs
  obtain ⟨b⟩ := SimplexBall.nonempty_homeomorph_closedBall k
  have hcard : Fintype.card s = Fintype.card (Fin (k + 1)) := by simp [hk]
  let σ : s ≃ Fin (k + 1) := Fintype.equivOfCardEq hcard
  let r : (s → ℝ) ≃ₜ (Fin (k + 1) → ℝ) :=
    { toFun := fun x j => x (σ.symm j)
      invFun := fun y i => y (σ i)
      left_inv := fun x => by
        funext i
        simp
      right_inv := fun y => by
        funext j
        simp
      continuous_toFun := continuous_pi fun j => continuous_apply (σ.symm j)
      continuous_invFun := continuous_pi fun i => continuous_apply (σ i) }
  have hr : ∀ x : s → ℝ, x ∈ stdSimplex ℝ s ↔ r x ∈ stdSimplex ℝ (Fin (k + 1)) := by
    intro x
    have hrx : ∀ j, r x j = x (σ.symm j) := fun j => rfl
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨fun j => by rw [hrx]; exact h0 _, ?_⟩
      rw [← h1, ← Equiv.sum_comp σ.symm]
      exact Finset.sum_congr rfl fun j _ => hrx j
    · rintro ⟨h0, h1⟩
      refine ⟨fun i => by simpa [hrx] using h0 (σ i), ?_⟩
      rw [← h1, ← Equiv.sum_comp σ.symm]
      exact Finset.sum_congr rfl fun j _ => (hrx j).symm
  exact ⟨(e.trans (r.subtype hr)).trans b⟩

/-- Property. A triangulated space is the quotient of the disjoint union of its simplices: the map
from the disjoint union of the closed faces spanned by the simplices, which sends a point of a face
to its image under the homeomorphism of the triangulation, is a quotient map. -/
theorem isQuotientMap_sigma_toHomeomorph (T : TriangulationB X) :
    Topology.IsQuotientMap fun p : Σ s : T.faces, closedFace (s : Finset (Fin T.numVertices)) =>
      T.toHomeomorph ⟨p.2.1, mem_iUnion₂.2 ⟨p.1.1, p.1.2, p.2.2⟩⟩ :=
  T.toHomeomorph.isQuotientMap.comp (isQuotientMap_sigma_closedFace T.complex)

/-- Property. Two points of the disjoint union of the simplices are glued in the triangulated
space exactly when they have the same barycentric coordinates, that is, when the face maps
identify them. -/
theorem sigma_toHomeomorph_eq_iff (T : TriangulationB X)
    (p q : Σ s : T.faces, closedFace (s : Finset (Fin T.numVertices))) :
    T.toHomeomorph ⟨p.2.1, mem_iUnion₂.2 ⟨p.1.1, p.1.2, p.2.2⟩⟩ =
        T.toHomeomorph ⟨q.2.1, mem_iUnion₂.2 ⟨q.1.1, q.1.2, q.2.2⟩⟩ ↔
      (p.2 : Fin T.numVertices → ℝ) = q.2 := by
  rw [T.toHomeomorph.injective.eq_iff, Subtype.mk.injEq]

/-- Property. A map out of a triangulated space is continuous exactly when it is continuous on
every simplex. -/
theorem continuous_iff_continuousOn_simplex (T : TriangulationB X) (f : X → Y) :
    Continuous f ↔ ∀ s ∈ T.faces, ContinuousOn f (T.simplex s) := by
  refine ⟨fun h s _ => h.continuousOn, fun h => ?_⟩
  have hfin : Finite T.faces := (numVertices_le_ncard_faces T).1.to_subtype
  refine (locallyFinite_of_finite fun s : T.faces => T.simplex s).continuous ?_
    (fun s => isClosed_simplex T s) (fun s => h s s.2)
  rw [← iUnion_simplex T, iUnion_subtype]

/-- Property. The simplex of a face is connected. -/
theorem isConnected_simplex (T : TriangulationB X) (s : Finset (Fin T.numVertices))
    (hs : s ∈ T.faces) : IsConnected (T.simplex s) := by
  obtain ⟨e⟩ := nonempty_homeomorph_simplex T s hs
  have : ConnectedSpace (stdSimplex ℝ s) := by
    have hne : (stdSimplex ℝ s).Nonempty := by
      obtain ⟨i, hi⟩ := T.nonempty_of_mem s hs
      exact ⟨_, single_mem_stdSimplex ℝ (⟨i, hi⟩ : s)⟩
    exact Subtype.connectedSpace ((convex_stdSimplex ℝ s).isConnected hne)
  have : ConnectedSpace (T.simplex s) := e.symm.surjective.connectedSpace e.symm.continuous
  exact isConnected_iff_connectedSpace.2 this

/-- Property. A totally disconnected space with a triangulation is finite: each simplex is
connected, hence a point. -/
theorem finite_of_totallyDisconnectedSpace (T : TriangulationB X) [TotallyDisconnectedSpace X] :
    Finite X := by
  have hfin : Finite T.faces := (numVertices_le_ncard_faces T).1.to_subtype
  have huniv : (univ : Set X) = ⋃ s : T.faces, T.simplex s := by
    rw [← iUnion_simplex T, iUnion_subtype]
  have hf : (univ : Set X).Finite := by
    rw [huniv]
    exact finite_iUnion fun s => (isConnected_simplex T s s.2).isPreconnected.subsingleton.finite
  exact finite_univ_iff.1 hf

/-- Non-example. The Cantor space, the product of countably many two-point spaces, is compact and
Hausdorff and has no triangulation. -/
theorem isEmpty_triangulation_cantor : IsEmpty (TriangulationB (ℕ → Bool)) :=
  ⟨fun T => by
    have := finite_of_totallyDisconnectedSpace T
    exact not_finite (ℕ → Bool)⟩

end Simplices

end TriangulationSanity
