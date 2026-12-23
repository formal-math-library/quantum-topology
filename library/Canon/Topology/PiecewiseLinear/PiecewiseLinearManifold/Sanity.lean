import Canon.Lemmas.SimplicialComplex.BasisRealization
import Canon.Lemmas.SimplicialComplex.Segments
import Canon.Lemmas.SimplicialComplex.ThreeBranches
import Canon.Lemmas.SimplicialComplex.TriangleCircle
import Canon.Topology.PiecewiseLinear.CombinatorialManifold
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic.Sanity
import Canon.Topology.PiecewiseLinear.PiecewiseLinearManifold
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.UnitInterval

/-!
# Tests for piecewise linear manifolds

The standard realisation of a complex is the image in `V → ℝ` of Mathlib's realisation on the
basis vectors of `V →₀ ℝ`, so the facts about combinatorial balls, spheres and manifolds proved
for the latter carry over. The tests give the polyhedron of a piecewise linear manifold in
barycentric coordinates, the law on the links in terms of the links of the abstract complex, the
examples of the simplex and of its boundary in every dimension, of the unit interval and of
the circle, the piecewise linear `0`-manifolds, the absence of isolated points in positive
dimension, spaces that carry no such structure, and the structure with the complex in a
Euclidean space (`PLManifold`) that each structure gives. In dimension `1` a vertex lies on one
edge or on two, so a complex with three edges at a vertex is refused, and the union of three
segments with a common end carries no structure at all.
-/

namespace PiecewiseLinearManifoldSanity

open Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.BasicSanity Topology

/-- The standard realisation of `K` realises `K` on the basis vectors. -/
theorem isBasisRealization_standardRealization {V : Type*} [Fintype V] [DecidableEq V]
    (K : PreAbstractSimplicialComplex V) : IsBasisRealization (standardRealization K) K :=
  rfl

/-- The faces of the standard realisation are those of Mathlib's realisation on the basis
vectors of `V →₀ ℝ`, read as functions. -/
theorem faces_standardRealization {V : Type*} [Fintype V] [DecidableEq V]
    (K : PreAbstractSimplicialComplex V) :
    (standardRealization K).faces =
      (fun s : Finset (V →₀ ℝ) => s.image (Finsupp.linearEquivFunOnFinite ℝ ℝ V)) ''
        (onFinsupp (𝕜 := ℝ) K).faces :=
  (isBasisRealization_standardRealization K).isImage

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-! ### The polyhedron and the links -/

/-- The polyhedron of the complex of a piecewise linear manifold, in the barycentric coordinates
of `ℝ^Vertex`: its points are the vectors with nonnegative coordinates that vanish off some
simplex and sum to `1` over it. -/
theorem mem_space_iff (X : PiecewiseLinearManifold n M) (x : X.Vertex → ℝ) :
    x ∈ (standardRealization X.complex.toPreAbstractSimplicialComplex).space ↔
      ∃ s ∈ X.complex.faces, (∀ i, 0 ≤ x i) ∧ ∑ i ∈ s, x i = 1 ∧ ∀ i, i ∉ s → x i = 0 :=
  (isBasisRealization_standardRealization _).mem_space_iff x

/-- A point of a piecewise linear manifold has nonnegative barycentric coordinates of sum `1`,
one for each vertex. -/
theorem sum_homeo_symm_eq_one (X : PiecewiseLinearManifold n M) (p : M) :
    (∀ v, 0 ≤ (X.homeo.symm p : X.Vertex → ℝ) v) ∧ ∑ v, (X.homeo.symm p : X.Vertex → ℝ) v = 1 :=
  (isBasisRealization_standardRealization _).sum_eq_one (X.homeo.symm p).2

/-- Every vertex of the complex gives a point of the manifold, and distinct vertices give
distinct points. -/
theorem exists_injective_vertex (X : PiecewiseLinearManifold n M) :
    ∃ f : X.Vertex → M, Function.Injective f ∧
      ∀ v, (X.homeo.symm (f v) : X.Vertex → ℝ) = Pi.single v 1 := by
  have hmem : ∀ v : X.Vertex, (Pi.single v 1 : X.Vertex → ℝ) ∈
      (standardRealization X.complex.toPreAbstractSimplicialComplex).space := fun v =>
    (mem_space_iff X _).2 ⟨{v}, X.complex.singleton_mem v, fun i => by
      by_cases hi : i = v
      · rw [hi, Pi.single_eq_same]
        exact zero_le_one
      · rw [Pi.single_eq_of_ne hi], by simp, fun i hi => Pi.single_eq_of_ne (by simpa using hi) _⟩
  refine ⟨fun v => X.homeo ⟨_, hmem v⟩, fun v w h => ?_, fun v => ?_⟩
  · exact single_one_injective' (congrArg Subtype.val (X.homeo.injective h))
  · rw [X.homeo.symm_apply_apply]

/-- The law on the links in the words of the source: in a piecewise linear manifold of dimension
`m + 1` the link of every vertex `v`, the complex of the simplices `σ` without `v` for which
`σ ∪ {v}` is a simplex, is a combinatorial `m`-sphere or a combinatorial `m`-ball. -/
theorem isCombinatorialSphere_or_isCombinatorialBall_link {m : ℕ}
    (X : PiecewiseLinearManifold (m + 1) M) (v : X.Vertex) :
    (standardRealization
        (X.complex.toPreAbstractSimplicialComplex.link {v})).IsCombinatorialSphere m ∨
      (standardRealization
        (X.complex.toPreAbstractSimplicialComplex.link {v})).IsCombinatorialBall m := by
  have hK := isBasisRealization_standardRealization X.complex.toPreAbstractSimplicialComplex
  have hlink : (standardRealization X.complex.toPreAbstractSimplicialComplex).link
      {Pi.single v 1} = standardRealization (X.complex.toPreAbstractSimplicialComplex.link {v}) :=
    SimplicialComplex.ext (hK.link v)
  rw [← hlink]
  exact X.isCombinatorialManifoldWithBoundary.2 _
    ((hK.single_mem_vertices_iff v).2 (X.complex.singleton_mem v))

/-- The law on the links is the one of Mathlib's realisation of the complex on the basis vectors
of `Vertex →₀ ℝ`. -/
theorem isCombinatorialManifoldWithBoundary_onFinsupp (X : PiecewiseLinearManifold n M) :
    (onFinsupp (𝕜 := ℝ)
      X.complex.toPreAbstractSimplicialComplex).IsCombinatorialManifoldWithBoundary n :=
  ((isBasisRealization_standardRealization _).isCombinatorialManifoldWithBoundary_iff n).1
    X.isCombinatorialManifoldWithBoundary

/-! ### Topology -/

/-- A piecewise linear manifold is compact, Hausdorff and second countable. -/
theorem compactSpace_and_t2Space_and_secondCountableTopology (X : PiecewiseLinearManifold n M) :
    CompactSpace M ∧ T2Space M ∧ SecondCountableTopology M := by
  have := isCompact_iff_compactSpace.1 (isBasisRealization_standardRealization
    X.complex.toPreAbstractSimplicialComplex).isCompact_space
  exact ⟨X.homeo.compactSpace, X.homeo.t2Space, X.homeo.symm.secondCountableTopology⟩

/-- The structures of piecewise linear manifold pass along homeomorphisms, with the same
complex. -/
theorem exists_of_homeomorph (X : PiecewiseLinearManifold n M) (h : M ≃ₜ N) :
    ∃ Y : PiecewiseLinearManifold n N, Fintype.card Y.Vertex = Fintype.card X.Vertex :=
  ⟨⟨X.Vertex, X.complex, X.isCombinatorialManifoldWithBoundary, X.homeo.trans h⟩, rfl⟩

/-- The real line, which is not compact, carries no structure of piecewise linear manifold:
the complex is finite. -/
theorem isEmpty_piecewiseLinearManifold_real (n : ℕ) : IsEmpty (PiecewiseLinearManifold n ℝ) :=
  ⟨fun X => not_compactSpace_iff.2 inferInstance
    (compactSpace_and_t2Space_and_secondCountableTopology X).1⟩

/-- The Sierpiński space, two points of which one is not closed, carries no structure of
piecewise linear manifold, although a complex of two vertices has as many points: the map from
the polyhedron is a homeomorphism. -/
theorem isEmpty_piecewiseLinearManifold_Prop (n : ℕ) :
    IsEmpty (PiecewiseLinearManifold n Prop) := by
  refine ⟨fun X => ?_⟩
  have := (compactSpace_and_t2Space_and_secondCountableTopology X).2.1
  have hopen : IsOpen ({True}ᶜ : Set Prop) := isClosed_singleton.isOpen_compl
  have hmem : ({True}ᶜ : Set Prop) ∈ 𝓝 False := hopen.mem_nhds (by simp)
  rw [nhds_false, Filter.mem_top] at hmem
  exact (hmem ▸ Set.mem_univ True : True ∈ ({True}ᶜ : Set Prop)) rfl

/-! ### Dimension zero -/

/-- In a piecewise linear manifold of dimension `0` every simplex is a vertex. -/
theorem card_eq_one_of_mem_complex (X : PiecewiseLinearManifold 0 M) {u : Finset X.Vertex}
    (hu : u ∈ X.complex.faces) : u.card = 1 := by
  have h := ((isCombinatorialManifold_zero_iff _).1.1
    ((isCombinatorialManifold_zero_iff _).2.1 X.isCombinatorialManifoldWithBoundary)).2 _
    (((isBasisRealization_standardRealization _).image_mem_faces_iff u).2 hu)
  rwa [Finset.card_image_of_injective _ single_one_injective'] at h

/-- A piecewise linear manifold of dimension `0` has as many points as its complex has
vertices. -/
theorem card_eq_card_vertex (X : PiecewiseLinearManifold 0 M) :
    Nat.card M = Fintype.card X.Vertex := by
  obtain ⟨e⟩ := (isBasisRealization_standardRealization _).nonempty_equiv_space
    (fun u hu => card_eq_one_of_mem_complex X hu) X.complex.singleton_mem
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (e.trans X.homeo.toEquiv).symm

/-- The piecewise linear manifolds of dimension `0` are the finite discrete spaces. -/
theorem nonempty_piecewiseLinearManifold_zero_iff :
    Nonempty (PiecewiseLinearManifold 0 M) ↔ Finite M ∧ DiscreteTopology M := by
  constructor
  · rintro ⟨X⟩
    obtain ⟨e⟩ := (isBasisRealization_standardRealization _).nonempty_equiv_space
      (fun u hu => card_eq_one_of_mem_complex X hu) X.complex.singleton_mem
    have hfin : Finite M := Finite.of_equiv X.Vertex (e.trans X.homeo.toEquiv)
    have := (compactSpace_and_t2Space_and_secondCountableTopology X).2.1
    exact ⟨hfin, inferInstance⟩
  · rintro ⟨_, _⟩
    have h1 : ∀ u ∈ (⊥ : AbstractSimplicialComplex (Fin (Nat.card M))).faces, u.card = 1 := by
      rintro u ⟨v, rfl⟩
      exact Finset.card_singleton v
    have hK := isBasisRealization_standardRealization
      (⊥ : AbstractSimplicialComplex (Fin (Nat.card M))).toPreAbstractSimplicialComplex
    obtain ⟨e⟩ := hK.nonempty_equiv_space h1
      (⊥ : AbstractSimplicialComplex (Fin (Nat.card M))).singleton_mem
    have : Finite (standardRealization
      (⊥ : AbstractSimplicialComplex (Fin (Nat.card M))).toPreAbstractSimplicialComplex).space :=
      Finite.of_equiv _ e
    exact ⟨⟨Fin (Nat.card M), ⊥, hK.isCombinatorialManifoldWithBoundary_zero h1,
      (e.symm.trans (Finite.equivFin M).symm).toHomeomorphOfDiscrete⟩⟩

/-- The unit interval is no piecewise linear manifold of dimension `0`. -/
theorem isEmpty_piecewiseLinearManifold_zero_unitInterval :
    IsEmpty (PiecewiseLinearManifold 0 unitInterval) :=
  ⟨fun X => by
    have := (nonempty_piecewiseLinearManifold_zero_iff.1 ⟨X⟩).1
    have : Infinite unitInterval := Set.Icc.infinite zero_lt_one
    exact not_finite unitInterval⟩

/-- A point is a piecewise linear manifold of dimension `0` only: in positive dimension the
link of a vertex is a ball or a sphere, hence has a point. -/
theorem nonempty_piecewiseLinearManifold_unit_iff (n : ℕ) :
    Nonempty (PiecewiseLinearManifold n Unit) ↔ n = 0 := by
  constructor
  · rintro ⟨X⟩
    cases n with
    | zero => rfl
    | succ m =>
      refine absurd X.isCombinatorialManifoldWithBoundary
        (not_isCombinatorialManifoldWithBoundary_succ_of_subsingleton
          ⟨_, (X.homeo.symm ()).2⟩ (fun a ha b hb => ?_) m)
      exact congrArg Subtype.val
        (X.homeo.injective (Subsingleton.elim (X.homeo ⟨a, ha⟩) (X.homeo ⟨b, hb⟩)))
  · rintro rfl
    exact nonempty_piecewiseLinearManifold_zero_iff.2 ⟨inferInstance, inferInstance⟩

/-! ### Positive dimension -/

/-- A piecewise linear manifold of positive dimension has no isolated point: every point of the
polyhedron is an end of a segment of the polyhedron, inside a simplex or towards a vertex of the
link. -/
theorem not_isOpen_singleton (X : PiecewiseLinearManifold (n + 1) M) (x : M) :
    ¬ IsOpen ({x} : Set M) := by
  intro hx
  obtain ⟨w, hw, hseg⟩ :=
    exists_ne_segment_subset_space X.isCombinatorialManifoldWithBoundary (X.homeo.symm x).2
  refine not_isOpen_singleton_of_segment_subset (X.homeo.symm x).2 hw hseg ?_
  have hset : X.homeo ⁻¹' {x} = {X.homeo.symm x} := by
    ext p
    rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff,
      Homeomorph.eq_symm_apply]
  exact hset ▸ hx.preimage X.homeo.continuous

/-- A nonempty finite space is a piecewise linear manifold in dimension `0` alone, and is one
exactly when it is discrete. -/
theorem nonempty_piecewiseLinearManifold_iff_of_finite [Finite M] [Nonempty M] (n : ℕ) :
    Nonempty (PiecewiseLinearManifold n M) ↔ n = 0 ∧ DiscreteTopology M := by
  constructor
  · rintro ⟨X⟩
    have := (compactSpace_and_t2Space_and_secondCountableTopology X).2.1
    cases n with
    | zero => exact ⟨rfl, inferInstance⟩
    | succ m => exact absurd (isOpen_discrete _) (not_isOpen_singleton X (Classical.arbitrary M))
  · rintro ⟨rfl, h⟩
    exact nonempty_piecewiseLinearManifold_zero_iff.2 ⟨inferInstance, h⟩

/-! ### Dimension one: complexes and spaces that are no manifolds -/

/-- In a piecewise linear manifold of dimension `1` every vertex lies on one edge or on two: its
link is a combinatorial `0`-ball, one vertex, or a combinatorial `0`-sphere, two vertices. So a
complex in which three edges have a common end is the complex of no piecewise linear manifold of
dimension `1`, although each of its simplices lies in an edge. -/
theorem ncard_edges_of_vertex (X : PiecewiseLinearManifold 1 M) (v : X.Vertex) :
    {w | w ≠ v ∧ {v, w} ∈ X.complex.faces}.ncard = 1 ∨
      {w | w ≠ v ∧ {v, w} ∈ X.complex.faces}.ncard = 2 := by
  have hK := isBasisRealization_standardRealization X.complex.toPreAbstractSimplicialComplex
  have hv := (hK.single_mem_vertices_iff v).2 (X.complex.singleton_mem v)
  have hinj : Function.Injective fun w : X.Vertex =>
      ({Pi.single w 1} : Finset (X.Vertex → ℝ)) := fun a b h =>
    single_one_injective' (Finset.singleton_injective h)
  -- the faces of the link are the basis vectors of the other ends of the edges at `v`
  have hfaces : (∀ f ∈ ((standardRealization
        X.complex.toPreAbstractSimplicialComplex).link {Pi.single v 1}).faces, f.card = 1) →
      ((standardRealization X.complex.toPreAbstractSimplicialComplex).link
        {Pi.single v 1}).faces = (fun w : X.Vertex => ({Pi.single w 1} : Finset (X.Vertex → ℝ))) ''
          {w | w ≠ v ∧ {v, w} ∈ X.complex.faces} := by
    intro hcard
    have hmem : ∀ w : X.Vertex, ({Pi.single w 1} : Finset (X.Vertex → ℝ)) ∈
        ((standardRealization X.complex.toPreAbstractSimplicialComplex).link
          {Pi.single v 1}).faces ↔ w ≠ v ∧ {v, w} ∈ X.complex.faces := by
      intro w
      rw [← Finset.image_singleton (fun v : X.Vertex => (Pi.single v 1 : X.Vertex → ℝ)) w,
        (hK.link v).image_mem_faces_iff]
      show (({w} : Finset X.Vertex).Nonempty ∧ Disjoint {w} {v} ∧ {w} ∪ {v} ∈ X.complex.faces) ↔ _
      rw [Finset.disjoint_singleton, Finset.union_comm, ← Finset.insert_eq]
      exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨Finset.singleton_nonempty w, h.1, h.2⟩⟩
    refine Set.ext fun f => ⟨fun hf => ?_, ?_⟩
    · have hf' := hf
      rw [(hK.link v : _ = _)] at hf'
      obtain ⟨u, -, rfl⟩ := hf'
      have hu := hcard _ hf
      rw [Finset.card_image_of_injective _ single_one_injective'] at hu
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 hu
      have himage : (fun u : Finset X.Vertex =>
          u.image fun v => (Pi.single v 1 : X.Vertex → ℝ)) {w} = {Pi.single w 1} :=
        Finset.image_singleton _ w
      rw [himage] at hf ⊢
      exact ⟨w, (hmem w).1 hf, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact (hmem w).2 hw
  rcases ((isCombinatorialManifold_one_iff _).2.1 X.isCombinatorialManifoldWithBoundary).2 _ hv
    with ⟨a, b, hab, hF⟩ | ⟨a, hF⟩
  · refine Or.inr ?_
    rw [← Set.ncard_image_of_injective _ hinj, ← hfaces fun f hf => ?_, hF,
      Set.ncard_pair fun h => hab (Finset.singleton_injective h)]
    rw [hF] at hf
    rcases hf with rfl | rfl <;> exact Finset.card_singleton _
  · refine Or.inl ?_
    rw [← Set.ncard_image_of_injective _ hinj, ← hfaces fun f hf => ?_, hF, Set.ncard_singleton]
    rw [hF] at hf
    rw [Set.mem_singleton_iff.1 hf, Finset.card_singleton]

/-- The union of three segments of the plane with a common end carries no structure of piecewise
linear manifold of dimension `1`, whatever the complex: the complement of the common end falls
into three open pieces that all have this end in their closure, while a point of a piecewise
linear manifold of dimension `1` has a neighbourhood that lies in two segments starting at
the point. -/
theorem isEmpty_piecewiseLinearManifold_one_three_segments :
    IsEmpty (PiecewiseLinearManifold 1
      {p : ℝ × ℝ | p.2 = 0 ∧ |p.1| ≤ 1 ∨ p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}) := by
  refine ⟨fun X => ?_⟩
  obtain ⟨c, hc⟩ := exists_hasThreeBranches_three_segments
  exact not_hasThreeBranches_space (isBasisRealization_standardRealization _).finite_faces
    ((isCombinatorialManifold_one_iff _).2.1 X.isCombinatorialManifoldWithBoundary).2 _
    (hc.map X.homeo.symm)

/-! ### The simplex, its boundary, the unit interval and the circle -/

/-- The standard `n`-simplex is a piecewise linear manifold of dimension `n`, with the complex
of all nonempty sets of its `n + 1` vertices: the link of a vertex is a combinatorial
`(n - 1)`-ball. -/
theorem exists_piecewiseLinearManifold_stdSimplex (n : ℕ) :
    ∃ X : PiecewiseLinearManifold n (_root_.stdSimplex ℝ (Fin (n + 1))),
      Fintype.card X.Vertex = n + 1 := by
  have hK := isBasisRealization_standardRealization
    (⊤ : AbstractSimplicialComplex (Fin (n + 1))).toPreAbstractSimplicialComplex
  have hspace : (standardRealization
      (⊤ : AbstractSimplicialComplex (Fin (n + 1))).toPreAbstractSimplicialComplex).space =
        _root_.stdSimplex ℝ (Fin (n + 1)) := by
    ext x
    constructor
    · exact fun hx => hK.sum_eq_one hx
    · rintro ⟨h0, h1⟩
      exact (hK.mem_space_iff x).2 ⟨Finset.univ, Finset.univ_nonempty, h0, h1,
        fun i hi => absurd (Finset.mem_univ i) hi⟩
  exact ⟨⟨Fin (n + 1), ⊤, (hK.isCombinatorialManifoldWithBoundary_iff n).2
    (isCombinatorialManifoldWithBoundary_stdSimplex n), Homeomorph.setCongr hspace⟩,
    Fintype.card_fin _⟩

/-- The boundary of the standard `(n + 1)`-simplex, the set of its points with a vanishing
coordinate, is a piecewise linear manifold of dimension `n`, with the complex of the nonempty
proper sets of its `n + 2` vertices: the link of a vertex is a combinatorial `(n - 1)`-sphere. -/
theorem exists_piecewiseLinearManifold_stdSimplexBoundary (n : ℕ) :
    ∃ X : PiecewiseLinearManifold n
        {x : Fin (n + 2) → ℝ | x ∈ _root_.stdSimplex ℝ (Fin (n + 2)) ∧ ∃ k, x k = 0},
      Fintype.card X.Vertex = n + 2 := by
  have hsingle : ∀ v : Fin (n + 2), {v} ∈ (properFaces (n + 1)).faces := fun v =>
    ⟨Finset.singleton_nonempty v, fun h => by
      have hcard := congrArg Finset.card h
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hcard
      omega⟩
  have hK := isBasisRealization_standardRealization (properFaces (n + 1))
  have hspace : (standardRealization (properFaces (n + 1))).space =
      {x : Fin (n + 2) → ℝ | x ∈ _root_.stdSimplex ℝ (Fin (n + 2)) ∧ ∃ k, x k = 0} := by
    ext x
    constructor
    · intro hx
      obtain ⟨s, ⟨-, hs⟩, -, -, hoff⟩ := (hK.mem_space_iff x).1 hx
      refine ⟨hK.sum_eq_one hx, ?_⟩
      by_contra hne
      push Not at hne
      exact hs (Finset.eq_univ_iff_forall.2 fun k => by_contra fun hk => hne k (hoff k hk))
    · rintro ⟨⟨h0, h1⟩, k, hk⟩
      have hsum : ∑ i ∈ Finset.univ.erase k, x i = 1 := by
        rw [← h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hk, zero_add]
      refine (hK.mem_space_iff x).2 ⟨Finset.univ.erase k, ⟨?_, ?_⟩, h0, hsum, fun i hi => ?_⟩
      · by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.sum_empty] at hsum
        exact zero_ne_one hsum
      · exact fun h => Finset.notMem_erase k _ (h ▸ Finset.mem_univ k)
      · have hik : i = k := by
          by_contra h
          exact hi (Finset.mem_erase.2 ⟨h, Finset.mem_univ i⟩)
        rw [hik, hk]
  have hlaw : (standardRealization (properFaces (n + 1))).IsCombinatorialManifoldWithBoundary n :=
    (hK.isCombinatorialManifoldWithBoundary_iff n).2
      (isCombinatorialManifoldWithBoundary_of_isCombinatorialManifold
        (isCombinatorialManifold_stdSimplexBoundary n))
  exact ⟨⟨Fin (n + 2), { properFaces (n + 1) with singleton_mem := hsingle }, hlaw,
    Homeomorph.setCongr hspace⟩, Fintype.card_fin _⟩

/-- The unit interval is a piecewise linear manifold of dimension `1` with two vertices, its
ends, each of which has the other as its link: a combinatorial `0`-ball and no sphere. -/
theorem exists_piecewiseLinearManifold_unitInterval :
    ∃ X : PiecewiseLinearManifold 1 unitInterval, Fintype.card X.Vertex = 2 := by
  obtain ⟨X, hX⟩ := exists_piecewiseLinearManifold_stdSimplex 1
  obtain ⟨Y, hY⟩ := exists_of_homeomorph X stdSimplexHomeomorphUnitInterval
  exact ⟨Y, hY.trans hX⟩

/-- The unit circle of the complex plane is a piecewise linear manifold of dimension `1`,
triangulated by the boundary of a triangle, with three vertices. -/
theorem exists_piecewiseLinearManifold_circle :
    ∃ X : PiecewiseLinearManifold 1 Circle, Fintype.card X.Vertex = 3 := by
  obtain ⟨X, hX⟩ := exists_piecewiseLinearManifold_stdSimplexBoundary 1
  obtain ⟨h⟩ := Complex.nonempty_homeomorph_stdSimplex_boundary_circle
  obtain ⟨Y, hY⟩ := exists_of_homeomorph X h
  exact ⟨Y, hY.trans hX⟩

/-! ### The complex in a Euclidean space -/

/-- The standard realisation of a complex on a finite vertex set `V` is carried by a linear
equivalence onto a complex in the Euclidean space with one coordinate for each vertex, which is
a combinatorial manifold with boundary when the standard realisation is one. -/
theorem exists_complex_of_standardRealization {V : Type} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) {n : ℕ}
    (hK : (standardRealization
      K.toPreAbstractSimplicialComplex).IsCombinatorialManifoldWithBoundary n) :
    ∃ L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (Fintype.card V))),
      L.IsCombinatorialManifoldWithBoundary n ∧ L.vertices.ncard = Fintype.card V ∧
        Nonempty ((standardRealization K.toPreAbstractSimplicialComplex).space ≃ₜ L.space) := by
  let Φ : (V → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card V)) :=
    (LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin V).symm).trans
      (WithLp.linearEquiv 2 ℝ (Fin (Fintype.card V) → ℝ)).symm
  have hKL : IsImage Φ (standardRealization K.toPreAbstractSimplicialComplex)
      ((standardRealization K.toPreAbstractSimplicialComplex).imageOfInjOn Φ.toLinearMap
        Φ.injective.injOn) := rfl
  have hBR : IsBasisRealization (standardRealization K.toPreAbstractSimplicialComplex)
      K.toPreAbstractSimplicialComplex := rfl
  have hmem : ∀ x : V → ℝ, x ∈ (standardRealization K.toPreAbstractSimplicialComplex).space ↔
      Φ x ∈ ((standardRealization K.toPreAbstractSimplicialComplex).imageOfInjOn Φ.toLinearMap
        Φ.injective.injOn).space := fun x => by
    rw [hKL.space_eq, Φ.injective.mem_set_image]
  have hΦ : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ.toLinearMap
  have hΦ' : Continuous Φ.symm := LinearMap.continuous_of_finiteDimensional Φ.symm.toLinearMap
  exact ⟨_, hKL.isCombinatorialManifoldWithBoundary hK,
    hKL.ncard_vertices.trans (hBR.ncard_vertices K.singleton_mem),
    ⟨(Homeomorph.mk Φ.toEquiv hΦ hΦ').subtype hmem⟩⟩

/-- A structure of piecewise linear manifold gives a structure whose complex lies in a Euclidean
space (`PLManifold`), that with one coordinate for each vertex: the standard realisation is
carried there by a linear equivalence, and the complex keeps its number of vertices. -/
theorem exists_pLManifold (X : PiecewiseLinearManifold n M) :
    ∃ Y : PLManifold n M, Y.N = Fintype.card X.Vertex ∧
      Y.complex.vertices.ncard = Fintype.card X.Vertex := by
  obtain ⟨L, hL, hcard, ⟨φ⟩⟩ :=
    exists_complex_of_standardRealization X.complex X.isCombinatorialManifoldWithBoundary
  exact ⟨⟨Fintype.card X.Vertex, L, hL, φ.symm.trans X.homeo⟩, rfl, hcard⟩

end PiecewiseLinearManifoldSanity
