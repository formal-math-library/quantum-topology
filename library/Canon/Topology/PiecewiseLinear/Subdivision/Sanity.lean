/-
Tests for `Geometry.SimplicialComplex.Subdivision`.
-/
import Canon.Topology.PiecewiseLinear.Subdivision
import Canon.Lemmas.PiecewiseLinear.WeakTopology

/-!
# Tests for subdivisions of a simplicial complex

* The weak topology: every simplex lies continuously in the underlying space, a map out of it
  is continuous when it is so on every simplex, the weak topology is finer than the topology of
  a subset of the normed space and equal to it for a complex with finitely many simplices,
  whose underlying space is then compact; for the complex of all the points of a set of reals
  the weak topology is discrete.
* Examples: every complex subdivides itself by the identity; a complex with finitely many
  simplices and the same underlying space, each of whose simplices lies in a simplex of `K`,
  subdivides `K` by the identity, and every subdivision by the identity is of this kind; the
  unit interval broken at its midpoint (the stellar subdivision of the standard `1`-simplex)
  subdivides the unit interval.
* What fails: the unit interval does not subdivide the broken unit interval by the identity,
  its edge lying in no edge of the broken interval; the squaring map of the unit interval is a
  homeomorphism which is not linear on the edge, so it is no subdivision; the complex of all
  the points of the unit interval subdivides the unit interval by no map at all, its
  weak topology being discrete.
* Properties: the homeomorphism of a subdivision carries each simplex of the subdividing
  complex into a simplex of `K`, it preserves midpoints on each simplex, and a subdivision of
  the subdividing complex gives a subdivision of `K` by composition.
-/

namespace Geometry.SimplicialComplex.Subdivision.Sanity

open Set Topology Geometry.SimplicialComplex

variable {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']

/-! ### The weak topology -/

/-- Every simplex of `K` lies continuously in the underlying space with its weak topology. -/
theorem continuous_simplex (K : SimplicialComplex ℝ E) (s : Finset E) (hs : s ∈ K.faces) :
    Continuous[inferInstance, K.weakTopology] fun x : convexHull ℝ (s : Set E) =>
      (⟨x.1, convexHull_subset_space hs x.2⟩ : K.space) :=
  continuous_iSup_rng (i := (⟨s, hs⟩ : K.faces)) continuous_coinduced_rng

/-- A map out of the underlying space with its weak topology is continuous when it is
continuous on every simplex. -/
theorem continuous_of_forall_simplex {X : Type*} [TopologicalSpace X]
    (K : SimplicialComplex ℝ E) (f : K.space → X)
    (hf : ∀ s (hs : s ∈ K.faces), Continuous fun x : convexHull ℝ (s : Set E) =>
      f ⟨x.1, convexHull_subset_space hs x.2⟩) : Continuous[K.weakTopology, inferInstance] f :=
  continuous_iSup_dom.2 fun s => continuous_coinduced_dom.2 (hf s.1 s.2)

/-- The weak topology is finer than the topology of a subset of the normed space. -/
theorem weakTopology_le (K : SimplicialComplex ℝ E) :
    K.weakTopology ≤ instTopologicalSpaceSubtype :=
  iSup_coinduced_le K

/-- **Finitely many simplices.** The weak topology of a complex with finitely many simplices
is the topology of a subset of the normed space. -/
theorem weakTopology_eq_of_finite (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) :
    K.weakTopology = instTopologicalSpaceSubtype :=
  iSup_coinduced_eq_of_finite hK

/-- The underlying space of a complex with finitely many simplices is compact for the weak
topology. -/
theorem compactSpace_of_finite (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) :
    @CompactSpace K.space K.weakTopology := by
  rw [weakTopology_eq_of_finite K hK]
  exact isCompact_iff_compactSpace.1
    (hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ)

/-- **Infinitely many simplices.** The weak topology of the complex of all the points of a set
of reals is discrete, whatever the set. -/
theorem weakTopology_realPoints (S : Set ℝ) : (realPoints S).weakTopology = ⊥ :=
  iSup_coinduced_realPoints S

/-! ### Examples -/

/-- Every simplicial complex subdivides itself, by the identity. -/
def refl (K : SimplicialComplex ℝ E) : Subdivision K E where
  complex := K
  toHomeomorph := @Homeomorph.refl _ K.weakTopology
  exists_affineMap s hs := ⟨s, hs, AffineMap.id ℝ E, fun _ hx => ⟨rfl, hx⟩⟩

/-- **The classical form.** A simplicial complex `K'` with finitely many simplices and the
same underlying space as `K`, each of whose simplices lies in a simplex of `K`, subdivides `K`
by the identity. -/
def ofSpaceEq {K K' : SimplicialComplex ℝ E} (h : K'.space = K.space) (hfin : K'.faces.Finite)
    (hf : ∀ s ∈ K'.faces, ∃ t ∈ K.faces,
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)) : Subdivision K E where
  complex := K'
  toHomeomorph := @Homeomorph.mk _ _ K'.weakTopology K.weakTopology (Equiv.setCongr h)
    (continuous_iSup_dom.2 fun s => continuous_coinduced_dom.2 <| by
      obtain ⟨t, ht, hst⟩ := hf s.1 s.2
      have hc := @Continuous.comp _ _ _ _ _ K.weakTopology _ _ (continuous_simplex K t ht)
        (continuous_inclusion hst)
      exact hc)
    (by
      rw [weakTopology_eq_of_finite K' hfin]
      exact continuous_of_forall_simplex K _ fun s hs => continuous_subtype_val.subtype_mk _)
  exists_affineMap s hs :=
    (hf s hs).imp fun _ ht => ⟨ht.1, AffineMap.id ℝ E, fun _ hx => ⟨rfl, ht.2 hx⟩⟩

/-- The complex of `ofSpaceEq` is the given one and its homeomorphism is the identity. -/
theorem ofSpaceEq_apply {K K' : SimplicialComplex ℝ E} (h : K'.space = K.space)
    (hfin : K'.faces.Finite) (hf : ∀ s ∈ K'.faces, ∃ t ∈ K.faces,
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)) :
    (ofSpaceEq h hfin hf).complex = K' ∧
      ∀ x, ((ofSpaceEq h hfin hf).toHomeomorph x : E) = x :=
  ⟨rfl, fun _ => rfl⟩

/-- **The classical form, conversely.** If the homeomorphism of a subdivision of `K` is the
identity, then the subdividing complex has the same underlying space as `K` and each of its
simplices lies in a simplex of `K`. -/
theorem space_eq_of_coe_eq {K : SimplicialComplex ℝ E} (S : Subdivision K E)
    (hS : ∀ x, (S.toHomeomorph x : E) = x) :
    S.complex.space = K.space ∧ ∀ s ∈ S.complex.faces, ∃ t ∈ K.faces,
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  refine ⟨Subset.antisymm (fun x hx => ?_) fun y hy => ?_, fun s hs => ?_⟩
  · have h : (S.toHomeomorph ⟨x, hx⟩ : E) = x := hS ⟨x, hx⟩
    rw [← h]
    exact (S.toHomeomorph ⟨x, hx⟩).2
  · obtain ⟨x, hx⟩ := (@Homeomorph.surjective _ _ S.complex.weakTopology K.weakTopology
      S.toHomeomorph) ⟨y, hy⟩
    have h : (x : E) = y := by rw [← hS x, hx]
    rw [← h]
    exact x.2
  · obtain ⟨t, ht, g, hg⟩ := S.exists_affineMap s hs
    refine ⟨t, ht, fun x hx => ?_⟩
    have h := hg ⟨x, convexHull_subset_space hs hx⟩ hx
    rw [← h.1, hS] at h
    exact h.2

/-- **The midpoint subdivision of the unit interval**, the stellar subdivision of the standard
`1`-simplex: the complex with the vertices `0`, `1/2`, `1` and the edges `[0, 1/2]`,
`[1/2, 1]` subdivides the complex with the vertices `0`, `1` and the edge `[0, 1]`. -/
noncomputable def midpointSubdivision : Subdivision (realSegment 0 1 zero_lt_one) ℝ :=
  ofSpaceEq (K' := realBrokenSegment 0 (1 / 2) 1 one_half_pos one_half_lt_one)
    ((space_realBrokenSegment _ _).trans (space_realSegment _).symm)
    (finite_faces_realBrokenSegment _ _) fun _ hs =>
      ⟨{0, 1}, pair_mem_faces_realSegment _, fun _ hx =>
        (convexHull_coe_pair zero_le_one).ge
          (space_realBrokenSegment one_half_pos one_half_lt_one ▸
            convexHull_subset_space hs hx)⟩

/-- The midpoint subdivision has three vertices, where the unit interval has two: `1/2` is a
vertex of the subdividing complex and not of the unit interval. -/
theorem midpointSubdivision_vertices :
    (1 / 2 : ℝ) ∈ midpointSubdivision.complex.vertices ∧
      (1 / 2 : ℝ) ∉ (realSegment 0 1 zero_lt_one).vertices := by
  refine ⟨⟨Finset.singleton_nonempty _, Or.inl ?_⟩, fun h => ?_⟩
  · exact Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · have h2 := h.2 (Finset.mem_singleton_self _)
    rw [Finset.mem_insert, Finset.mem_singleton] at h2
    norm_num at h2

/-! ### What fails -/

/-- **Simplices must go into simplices.** The unit interval does not subdivide the unit
interval broken at its midpoint by the identity: the edge `[0, 1]` lies in neither `[0, 1/2]`
nor `[1/2, 1]`. -/
theorem not_coarsening :
    ¬ ∃ S : Subdivision (realBrokenSegment 0 (1 / 2) 1 one_half_pos one_half_lt_one) ℝ,
      S.complex = realSegment 0 1 zero_lt_one ∧ ∀ x, (S.toHomeomorph x : ℝ) = x := by
  rintro ⟨S, hS, hid⟩
  obtain ⟨t, ht, hsub⟩ := (space_eq_of_coe_eq S hid).2 {0, 1}
    (by rw [hS]; exact pair_mem_faces_realSegment zero_lt_one)
  rw [convexHull_coe_pair zero_le_one] at hsub
  rcases ht.2 with h | h
  · have h1 := convexHull_subset_Icc_of_subset_pair one_half_pos.le h
      (hsub ⟨zero_le_one, le_rfl⟩)
    norm_num at h1
  · have h0 := convexHull_subset_Icc_of_subset_pair one_half_lt_one.le h
      (hsub ⟨le_rfl, zero_le_one⟩)
    norm_num at h0

/-- **The map must be linear on simplices.** The squaring map is a homeomorphism of the
underlying space `[0, 1]` of the unit interval, and no subdivision of the unit interval by
itself has it as homeomorphism: it sends `0`, `1/2`, `1` to `0`, `1/4`, `1`. -/
theorem not_sq :
    ¬ ∃ S : Subdivision (realSegment 0 1 zero_lt_one) ℝ,
      S.complex = realSegment 0 1 zero_lt_one ∧
        ∀ x, (S.toHomeomorph x : ℝ) = (x : ℝ) ^ 2 := by
  rintro ⟨S, hS, hsq⟩
  obtain ⟨t, -, g, hg⟩ := S.exists_affineMap {0, 1}
    (by rw [hS]; exact pair_mem_faces_realSegment zero_lt_one)
  have hsp : S.complex.space = Icc 0 1 := by rw [hS]; exact space_realSegment zero_lt_one
  have key : ∀ x : ℝ, x ∈ Icc (0 : ℝ) 1 → g x = x ^ 2 := fun x hx => by
    have h := (hg ⟨x, hsp ▸ hx⟩ ((convexHull_coe_pair zero_le_one).ge hx)).1
    rw [hsq] at h
    exact h.symm
  have h0 := key 0 ⟨le_rfl, zero_le_one⟩
  have h1 := key 1 ⟨zero_le_one, le_rfl⟩
  have h2 := key (midpoint ℝ 0 1) (by rw [midpoint_eq_smul_add]; norm_num)
  rw [AffineMap.map_midpoint, h0, h1] at h2
  simp only [midpoint_eq_smul_add, smul_eq_mul] at h2
  norm_num at h2

/-- **The underlying spaces carry the weak topology.** The complex whose simplices are all the
points of `[0, 1]` has the underlying set of the unit interval, and each of its simplices lies
in the edge; it subdivides the unit interval by no map: its weak topology is discrete on an
infinite set, that of the unit interval is compact. -/
theorem not_realPoints :
    ¬ ∃ S : Subdivision (realSegment 0 1 zero_lt_one) ℝ, S.complex = realPoints (Icc 0 1) := by
  rintro ⟨⟨K', e, -⟩, rfl⟩
  rw [weakTopology_realPoints] at e
  have hc : @CompactSpace (realPoints (Icc 0 1)).space ⊥ :=
    @Homeomorph.compactSpace _ _ (realSegment 0 1 zero_lt_one).weakTopology ⊥
      (compactSpace_of_finite _ (finite_faces_realSegment _))
      (@Homeomorph.symm _ _ ⊥ (realSegment 0 1 zero_lt_one).weakTopology e)
  have hfin : Finite (realPoints (Icc 0 1)).space :=
    @finite_of_compact_of_discrete _ ⊥ hc (@DiscreteTopology.mk _ ⊥ rfl)
  have hI : (Icc (0 : ℝ) 1).Finite := by
    have h := Set.finite_coe_iff.1 hfin
    rwa [space_realPoints] at h
  exact Icc_infinite zero_lt_one hI

/-! ### Properties -/

/-- The homeomorphism of a subdivision carries every simplex of the subdividing complex into
a simplex of `K`. -/
theorem exists_image_subset {K : SimplicialComplex ℝ E} (S : Subdivision K E') (s : Finset E')
    (hs : s ∈ S.complex.faces) :
    ∃ t ∈ K.faces, ∀ x : S.complex.space, (x : E') ∈ convexHull ℝ (s : Set E') →
      (S.toHomeomorph x : E) ∈ convexHull ℝ (t : Set E) := by
  obtain ⟨t, ht, g, hg⟩ := S.exists_affineMap s hs
  exact ⟨t, ht, fun x hx => (hg x hx).1 ▸ (hg x hx).2⟩

/-- The homeomorphism of a subdivision preserves midpoints on every simplex of the subdividing
complex. -/
theorem map_midpoint {K : SimplicialComplex ℝ E} (S : Subdivision K E') (s : Finset E')
    (hs : s ∈ S.complex.faces) (x y z : S.complex.space)
    (hx : (x : E') ∈ convexHull ℝ (s : Set E')) (hy : (y : E') ∈ convexHull ℝ (s : Set E'))
    (hz : (z : E') = midpoint ℝ (x : E') (y : E')) :
    (S.toHomeomorph z : E) = midpoint ℝ (S.toHomeomorph x : E) (S.toHomeomorph y : E) := by
  obtain ⟨t, -, g, hg⟩ := S.exists_affineMap s hs
  have hzs : (z : E') ∈ convexHull ℝ (s : Set E') :=
    hz ▸ (convex_convexHull ℝ _).midpoint_mem hx hy
  rw [(hg z hzs).1, (hg x hx).1, (hg y hy).1, hz, AffineMap.map_midpoint]

/-- The midpoint subdivision is the identity on points: it fixes `1/2`. -/
theorem midpointSubdivision_apply (x : midpointSubdivision.complex.space) :
    (midpointSubdivision.toHomeomorph x : ℝ) = x :=
  rfl

/-- **Subdivisions compose.** A subdivision of the subdividing complex of a subdivision of `K`
gives a subdivision of `K`, whose homeomorphism is the composite. -/
def trans {K : SimplicialComplex ℝ E} (S : Subdivision K E') (T : Subdivision S.complex E'') :
    Subdivision K E'' where
  complex := T.complex
  toHomeomorph := @Homeomorph.trans _ _ _ T.complex.weakTopology S.complex.weakTopology
    K.weakTopology T.toHomeomorph S.toHomeomorph
  exists_affineMap s hs := by
    obtain ⟨t', ht', g', hg'⟩ := T.exists_affineMap s hs
    obtain ⟨t, ht, g, hg⟩ := S.exists_affineMap t' ht'
    refine ⟨t, ht, g.comp g', fun x hx => ?_⟩
    have h1 := hg' x hx
    have h2 := hg (T.toHomeomorph x) (h1.1 ▸ h1.2)
    rw [h1.1] at h2
    exact h2

/-- The complex and the homeomorphism of a composite subdivision. -/
theorem trans_apply {K : SimplicialComplex ℝ E} (S : Subdivision K E')
    (T : Subdivision S.complex E'') :
    (trans S T).complex = T.complex ∧
      ∀ x, (trans S T).toHomeomorph x = S.toHomeomorph (T.toHomeomorph x) :=
  ⟨rfl, fun _ => rfl⟩

end Geometry.SimplicialComplex.Subdivision.Sanity
