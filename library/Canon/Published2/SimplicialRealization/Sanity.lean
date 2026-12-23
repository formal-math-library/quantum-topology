/-
Tests for the geometric realisation of a simplicial complex.
-/
import Canon.Lemmas.Links2.SimplicialRealization
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Published2.OrderedSimplex.Sanity
import Canon.Published2.SimplicialRealization
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# Tests for the geometric realisation

The realisation is the disjoint union of the closed simplices with faces glued.  Its points are
those of the standard geometric complex, and a complex with finitely many vertices is realised by a
union of faces of a standard simplex.  The characteristic maps of the ordered simplices cover the
realisation and determine its topology.
-/

namespace Published2.SimplicialRealization.Sanity

open Convexity

universe u

variable {V : Type u} {W : Type*}

/-! ### The space -/

/-- The realisation is the quotient of the disjoint union of the closed simplices. -/
theorem nonempty_homeomorph_quotient (K : AbstractSimplicialComplex V) :
    Nonempty (K.realization ≃ₜ SimplicialRealization K.toPreAbstractSimplicialComplex) :=
  ⟨quotientHomeomorph K⟩

/-- The points of the realisation, as vectors, form the polyhedron of the standard geometric
complex. -/
theorem range_weights [DecidableEq V] (K : PreAbstractSimplicialComplex V) :
    Set.range (fun x : SimplicialRealization K => x.1.weights) = K.realization.space := by
  ext y
  rw [PreAbstractSimplicialComplex.realization, Geometry.SimplicialComplex.mem_space_onFinsupp]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, x.2, fun v => x.1.nonneg v, x.1.total, fun _ => Finsupp.notMem_support_iff.1⟩
  · rintro ⟨s, hs, h₀, h₁, h⟩
    have hsub : y.support ⊆ s := fun v hv => by
      by_contra hvs
      exact Finsupp.mem_support_iff.1 hv (h v hvs)
    have hy : y.sum (fun _ t => t) = 1 :=
      (Finsupp.sum_of_support_subset y hsub (fun _ t => t) fun _ _ => rfl).trans h₁
    exact ⟨⟨⟨y, h₀, hy⟩, (K.isRelLowerSet_faces hs).2 hsub
      (StdSimplex.support_weights_nonempty ⟨y, h₀, hy⟩)⟩, rfl⟩

/-- A complex with finitely many vertices is realised by the union of the corresponding faces of a
standard simplex, with the topology of the coordinate space. -/
theorem exists_homeomorph_std [Fintype V] (K : PreAbstractSimplicialComplex V) :
    ∃ e : SimplicialRealization K ≃ₜ ↥(⋃ s ∈ K.faces, AbstractSimplicialComplex.closedFace s),
      ∀ x, (e x).1 = x.1.weights :=
  ⟨stdHomeomorph K, fun _ => rfl⟩

/-- Two points do not form a connected space. -/
theorem not_preconnectedSpace_two_points (K : PreAbstractSimplicialComplex (Fin 2))
    (hK : K.faces = {{0}, {1}}) : ¬ PreconnectedSpace (SimplicialRealization K) := by
  intro h
  have h₀ : {0} ∈ K.faces := hK ▸ Or.inl rfl
  have h₁ : {1} ∈ K.faces := hK ▸ Or.inr rfl
  have hv₁ : (vertexPoint 1 h₁).1.weights 0 = 0 := Finsupp.single_eq_of_ne (by decide)
  have hv₀ : (vertexPoint 0 h₀).1.weights 0 = 1 := Finsupp.single_eq_same
  obtain ⟨x, hx⟩ := (isPreconnected_range (continuous_weights (K := K) 0)).ordConnected.out
    ⟨_, hv₁⟩ ⟨_, hv₀⟩ (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num)
  have hs : x.1.weights.support = {0} ∨ x.1.weights.support = {1} := (Set.ext_iff.1 hK _).1 x.2
  rcases hs with hs | hs <;>
  · rw [StdSimplex.support_weights_eq_singleton] at hs
    simp [hs] at hx

/-- The realisation is a Hausdorff space. -/
theorem t2Space (K : PreAbstractSimplicialComplex V) : T2Space (SimplicialRealization K) :=
  inferInstance

/-! ### Vertices -/

/-- The point of a vertex `v` is the only point with weight one at `v`. -/
theorem weights_eq_one_iff {K : PreAbstractSimplicialComplex V} {v : V} (hv : {v} ∈ K.faces)
    (x : SimplicialRealization K) : x.1.weights v = 1 ↔ x = vertexPoint v hv := by
  constructor
  · intro h
    refine Subtype.ext (StdSimplex.support_weights_eq_singleton.1 ?_)
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨by simp [h], fun w hw => ?_⟩
    by_contra hwv
    have hpos : 0 < x.1.weights w := (x.1.nonneg w).lt_of_ne' (Finsupp.mem_support_iff.1 hw)
    have hsum : x.1.weights v + x.1.weights w ≤ 1 := by
      classical
      rw [← x.1.total, ← Finset.sum_pair (Ne.symm hwv)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ => x.1.nonneg u
      simp [Finset.insert_subset_iff, h, hpos.ne']
    linarith
  · rintro rfl
    exact Finsupp.single_eq_same

/-- Different vertices have different points. -/
theorem vertexPoint_inj {K : PreAbstractSimplicialComplex V} {v w : V} (hv : {v} ∈ K.faces)
    (hw : {w} ∈ K.faces) : vertexPoint v hv = vertexPoint w hw ↔ v = w := by
  classical
  rw [eq_comm, ← weights_eq_one_iff hv]
  simp [vertexPoint, Finsupp.single_apply, eq_comm]

/-! ### Maps -/

section Map

variable {U : Type*} [DecidableEq W] [DecidableEq U]
  {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
  {M : PreAbstractSimplicialComplex U}

/-- The identity induces the identity. -/
theorem map_id [DecidableEq V] (h : K.IsCombinatorial K id) : map id h = ContinuousMap.id _ :=
  ContinuousMap.ext fun x => Subtype.ext (StdSimplex.map_id x.1)

/-- A composite of combinatorial maps induces the composite. -/
theorem map_comp {f : V → W} {g : W → U} (hf : K.IsCombinatorial L f) (hg : L.IsCombinatorial M g)
    (h : K.IsCombinatorial M (g ∘ f)) : map (g ∘ f) h = (map g hg).comp (map f hf) :=
  ContinuousMap.ext fun x => Subtype.ext (StdSimplex.map_comp x.1 f g)

/-- The map of realisations extends the map of the vertices. -/
theorem map_vertexPoint {f : V → W} (hf : K.IsCombinatorial L f) {v : V} (hv : {v} ∈ K.faces)
    (hfv : {f v} ∈ L.faces) : map f hf (vertexPoint v hv) = vertexPoint (f v) hfv :=
  Subtype.ext (StdSimplex.map_single v f)

/-- The inclusion of a subcomplex is injective, and its image is the union of the simplices of the
subcomplex. -/
theorem range_map_id [DecidableEq V] {K L : PreAbstractSimplicialComplex V}
    (h : K.IsCombinatorial L id) :
    Function.Injective (map id h) ∧
      Set.range (map id h) = {x | x.1.weights.support ∈ K.faces} := by
  have key (x : SimplicialRealization K) : (map id h x).1 = x.1 := StdSimplex.map_id x.1
  refine ⟨fun x y hxy => Subtype.ext ?_, Set.ext fun x => ⟨?_, fun hx => ⟨⟨x.1, hx⟩, ?_⟩⟩⟩
  · rw [← key x, hxy, key y]
  · rintro ⟨x, rfl⟩
    change (map id h x).1.weights.support ∈ K.faces
    rw [key]
    exact x.2
  · exact Subtype.ext (key _)

/-- The map of realisations is affine on every simplex: if `z` divides the segment from `x` to `y`
in the ratio `b : a`, then so does the image of `z` with the images of `x` and `y`. -/
theorem map_affine {f : V → W} (hf : K.IsCombinatorial L f) {x y z : SimplicialRealization K}
    {a b : ℝ} (h : z.1.weights = a • x.1.weights + b • y.1.weights) :
    (map f hf z).1.weights = a • (map f hf x).1.weights + b • (map f hf y).1.weights := by
  change z.1.weights.mapDomain f = a • x.1.weights.mapDomain f + b • y.1.weights.mapDomain f
  rw [h, Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul]

/-- A map of the vertices with only one value `w` induces the constant map to the point of `w`. -/
theorem map_const {w : W} (hf : K.IsCombinatorial L fun _ => w) (hw : {w} ∈ L.faces)
    (x : SimplicialRealization K) : map (fun _ => w) hf x = vertexPoint w hw :=
  Subtype.ext (StdSimplex.map_const x.1 w)

/-- An isomorphism of complexes induces a homeomorphism of the realisations. -/
theorem isHomeomorph_map [DecidableEq V] (e : V ≃ W) (he : K.IsCombinatorial L e)
    (he' : L.IsCombinatorial K e.symm) : IsHomeomorph (map e he) := by
  refine (Homeomorph.mk ⟨map e he, map e.symm he', fun x => ?_, fun y => ?_⟩
    (map e he).continuous (map e.symm he').continuous).isHomeomorph
  · exact Subtype.ext ((StdSimplex.map_comp x.1 e e.symm).symm.trans
      (e.symm_comp_self ▸ StdSimplex.map_id x.1))
  · exact Subtype.ext ((StdSimplex.map_comp y.1 e.symm e).symm.trans
      (e.self_comp_symm ▸ StdSimplex.map_id y.1))

end Map

/-! ### Ordered simplices -/

section Ordered

variable {K : OrderedSimplicialComplex V} {n : ℕ}

/-- The characteristic map sends the vertices of the standard simplex to those of `σ`, in order. -/
theorem characteristicMap_vertex (σ : K.OrderedSimplex n) (i : Fin (n + 1))
    (h : {σ.1 i} ∈ K.faces) :
    characteristicMap σ (stdSimplex.vertex i) = vertexPoint (σ.1 i) h := by
  refine Subtype.ext (StdSimplex.ext ?_)
  change (Finsupp.equivFunOnFinite.symm (Pi.single i 1)).mapDomain σ.1 = Finsupp.single (σ.1 i) 1
  rw [Finsupp.equivFunOnFinite_symm_single, Finsupp.mapDomain_single]

/-- The characteristic map of a face is the restriction to the corresponding face of the standard
simplex. -/
theorem characteristicMap_face (σ : K.OrderedSimplex (n + 1)) (i : Fin (n + 2))
    (x : stdSimplex ℝ (Fin (n + 1))) :
    characteristicMap (OrderedSimplex.face σ i) x =
      characteristicMap σ (stdSimplex.map i.succAbove x) :=
  (affineMap_map σ.1 σ.2.2 i.succAbove x).symm

/-- The weight of the vertex `vᵢ` of `σ` at the image of a point is its coordinate number `i`. -/
theorem weights_characteristicMap (σ : K.OrderedSimplex n) (x : stdSimplex ℝ (Fin (n + 1)))
    (i : Fin (n + 1)) : (characteristicMap σ x).1.weights (σ.1 i) = x.1 i :=
  Finsupp.mapDomain_apply (OrderedSimplex.injective σ) _ i

theorem exists_characteristicMap_eq_of_forall (σ : K.OrderedSimplex n)
    (x : SimplicialRealization K.toPreAbstractSimplicialComplex)
    (hx : ∀ v, x.1.weights v ≠ 0 → v ∈ OrderedSimplex.vertices σ) :
    ∃ y, characteristicMap σ y = x := by
  have hsub : x.1.weights.support ⊆ OrderedSimplex.vertices σ := fun v hv =>
    hx v (Finsupp.mem_support_iff.1 hv)
  refine ⟨⟨fun i => x.1.weights (σ.1 i), fun i => x.1.nonneg _, ?_⟩,
    Subtype.ext (StdSimplex.ext (Finsupp.ext fun v => ?_))⟩
  · rw [← x.1.total, Finsupp.sum_of_support_subset _ hsub (fun _ t => t) fun _ _ => rfl]
    exact (Finset.sum_map Finset.univ ⟨σ.1, OrderedSimplex.injective σ⟩ x.1.weights).symm
  · by_cases hv : v ∈ OrderedSimplex.vertices σ
    · obtain ⟨i, rfl⟩ := (OrderedSimplex.Sanity.mem_vertices σ v).1 hv
      exact weights_characteristicMap σ _ i
    · rw [of_not_not fun h => hv (hx v h)]
      exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ =>
        hv ((OrderedSimplex.Sanity.mem_vertices σ v).2 ⟨i, hi⟩)

/-- The characteristic map of `σ` is a closed embedding onto the points whose vertices of positive
weight are vertices of `σ`. -/
theorem isClosedEmbedding_characteristicMap (σ : K.OrderedSimplex n) :
    Topology.IsClosedEmbedding (characteristicMap σ) ∧
      Set.range (characteristicMap σ) =
        {x | ∀ v, x.1.weights v ≠ 0 → v ∈ OrderedSimplex.vertices σ} := by
  refine ⟨(characteristicMap σ).continuous.isClosedEmbedding fun x y h => ?_, ?_⟩
  · refine Subtype.ext (funext fun i => ?_)
    rw [← weights_characteristicMap σ x, h, weights_characteristicMap]
  · refine Set.ext fun x => ⟨?_, exists_characteristicMap_eq_of_forall σ x⟩
    rintro ⟨y, rfl⟩ v hv
    by_contra h
    exact hv (Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ =>
      h ((OrderedSimplex.Sanity.mem_vertices σ v).2 ⟨i, hi⟩))

/-- Every simplex of the complex is the vertex set of an ordered simplex. -/
theorem exists_vertices_eq {s : Finset V} (hs : s ∈ K.faces) :
    ∃ (n : ℕ) (σ : K.OrderedSimplex n), OrderedSimplex.vertices σ = s := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (K.isRelLowerSet_faces hs).1.card_ne_zero
  exact ⟨n, (OrderedSimplex.Sanity.existsUnique_vertices_eq hs hn).exists⟩

/-- Every point lies in the image of a characteristic map. -/
theorem exists_characteristicMap_eq (x : SimplicialRealization K.toPreAbstractSimplicialComplex) :
    ∃ (n : ℕ) (σ : K.OrderedSimplex n) (y : stdSimplex ℝ (Fin (n + 1))),
      characteristicMap σ y = x := by
  obtain ⟨n, σ, hσ⟩ := exists_vertices_eq x.2
  exact ⟨n, σ, exists_characteristicMap_eq_of_forall σ x fun v hv =>
    hσ ▸ Finsupp.mem_support_iff.2 hv⟩

/-- A subset of the realisation is open when its preimages under all characteristic maps are. -/
theorem isOpen_iff (U : Set (SimplicialRealization K.toPreAbstractSimplicialComplex)) :
    IsOpen U ↔ ∀ (n : ℕ) (σ : K.OrderedSimplex n), IsOpen (characteristicMap σ ⁻¹' U) := by
  refine ⟨fun h n σ => h.preimage (characteristicMap σ).continuous, fun h => ?_⟩
  refine isOpen_iff_ofFace.2 fun s => ?_
  obtain ⟨n, σ, hσ⟩ := exists_vertices_eq s.2
  have (v : s.1) : ∃ i, σ.1 i = v :=
    (OrderedSimplex.Sanity.mem_vertices σ v).1 (hσ.symm.subset v.2)
  choose e he using this
  convert (h n σ).preimage (stdSimplex.continuous_map (S := ℝ) e) using 1
  ext x
  refine iff_of_eq (congrArg (· ∈ U) (Eq.trans ?_ (affineMap_map σ.1 σ.2.2 e x).symm))
  simp only [ofFace, Function.comp_def, he]

end Ordered

/-- The standard simplex is the realisation of the complex of all its faces. -/
theorem exists_homeomorph_stdSimplex (n : ℕ) :
    ∃ e : SimplicialRealization (⊤ : PreAbstractSimplicialComplex (Fin (n + 1))) ≃ₜ
      stdSimplex ℝ (Fin (n + 1)), ∀ x, (e x).1 = x.1.weights := by
  refine ⟨(stdHomeomorph ⊤).trans (.setCongr (Set.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩)),
    fun _ => rfl⟩
  · obtain ⟨s, -, hy⟩ := Set.mem_iUnion₂.1 hy
    exact hy.1
  · exact Set.mem_biUnion (show Finset.univ ∈ _ from Finset.univ_nonempty)
      ⟨hy, fun i hi => absurd (Finset.mem_univ i) hi⟩

end Published2.SimplicialRealization.Sanity
