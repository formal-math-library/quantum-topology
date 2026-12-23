import Canon.Lemmas.SimplicialComplex.BasisRealization
import Canon.Lemmas.SimplicialComplex.Segments
import Canon.Topology.PiecewiseLinear.CombinatorialManifold
import Canon.Topology.PiecewiseLinear.PiecewiseDifferentiable.Sanity
import Canon.Topology.PiecewiseLinear.PiecewiseLinearManifold.Sanity
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests for piecewise linear manifolds triangulated in a Euclidean space

A structure `PiecewiseLinearManifold n M`, whose complex is given by its simplices on a finite
vertex set, gives a structure `PLManifold n M`
(`PiecewiseLinearManifoldSanity.exists_pLManifold`). The examples of the simplex, of its
boundary, of the unit interval and of the circle come this way. The other tests give the topology
of a space with such a structure, the piecewise linear `0`-manifolds, the absence of isolated
points in positive dimension, and spaces that carry no such structure. In dimension one a space
with such a structure is locally a piece of the line, so the triod, which is compact, carries none.

The last tests are on piecewise differentiable maps. More of them stand beside
`Geometry.SimplicialComplex.IsPiecewiseSmoothImmersion`, which is the same notion.
-/

namespace PLManifoldSanity

open Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.BasicSanity Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M]

/-! ### Topology -/

/-- A space with a structure of piecewise linear manifold is compact, Hausdorff and second
countable. -/
theorem compactSpace_and_t2Space_and_secondCountableTopology (Y : PLManifold n M) :
    CompactSpace M ∧ T2Space M ∧ SecondCountableTopology M := by
  have := isCompact_iff_compactSpace.1
    (isCompact_space_of_finite_faces Y.isCombinatorialManifoldWithBoundary.1)
  exact ⟨Y.homeo.compactSpace, Y.homeo.t2Space, Y.homeo.symm.secondCountableTopology⟩

/-- The real line, which is not compact, carries no structure of piecewise linear manifold:
the complex is finite. -/
theorem isEmpty_pLManifold_real (n : ℕ) : IsEmpty (PLManifold n ℝ) :=
  ⟨fun Y => not_compactSpace_iff.2 inferInstance
    (compactSpace_and_t2Space_and_secondCountableTopology Y).1⟩

/-- The Sierpiński space, two points of which one is not closed, carries no structure of
piecewise linear manifold, although a complex of two vertices has as many points: the map from
the polyhedron is a homeomorphism. -/
theorem isEmpty_pLManifold_Prop (n : ℕ) : IsEmpty (PLManifold n Prop) := by
  refine ⟨fun Y => ?_⟩
  have := (compactSpace_and_t2Space_and_secondCountableTopology Y).2.1
  have hopen : IsOpen ({True}ᶜ : Set Prop) := isClosed_singleton.isOpen_compl
  have hmem : ({True}ᶜ : Set Prop) ∈ 𝓝 False := hopen.mem_nhds (by simp)
  rw [nhds_false, Filter.mem_top] at hmem
  exact (hmem ▸ Set.mem_univ True : True ∈ ({True}ᶜ : Set Prop)) rfl

/-! ### Dimension zero -/

/-- In dimension `0` the polyhedron of the complex is the set of its vertices. -/
theorem space_eq_vertices (Y : PLManifold 0 M) : Y.complex.space = Y.complex.vertices := by
  have h1 : ∀ s ∈ Y.complex.faces, s.card = 1 := ((isCombinatorialManifold_zero_iff _).1.1
    ((isCombinatorialManifold_zero_iff _).2.1 Y.isCombinatorialManifoldWithBoundary)).2
  refine space_eq_of_faces_eq_image_singleton (Set.ext fun s => ⟨fun hs => ?_, ?_⟩)
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 (h1 s hs)
    exact ⟨x, hs, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx

/-- A piecewise linear manifold of dimension `0` has as many points as its complex has
vertices. -/
theorem card_eq_ncard_vertices (Y : PLManifold 0 M) : Nat.card M = Y.complex.vertices.ncard := by
  rw [← Nat.card_coe_set_eq, ← space_eq_vertices Y]
  exact Nat.card_congr Y.homeo.symm.toEquiv

/-- The piecewise linear manifolds of dimension `0` are the finite discrete spaces. -/
theorem nonempty_pLManifold_zero_iff :
    Nonempty (PLManifold 0 M) ↔ Finite M ∧ DiscreteTopology M := by
  constructor
  · rintro ⟨Y⟩
    have hvert : Y.complex.vertices.Finite :=
      (Y.isCombinatorialManifoldWithBoundary.1.subset (Set.image_subset_iff.2 fun x hx => hx)
        ).of_finite_image Finset.singleton_injective.injOn
    have hfin : Finite Y.complex.space := by
      rw [space_eq_vertices Y]
      exact hvert.to_subtype
    have hM : Finite M := Finite.of_equiv _ Y.homeo.toEquiv
    have := (compactSpace_and_t2Space_and_secondCountableTopology Y).2.1
    exact ⟨hM, inferInstance⟩
  · intro h
    obtain ⟨X⟩ := PiecewiseLinearManifoldSanity.nonempty_piecewiseLinearManifold_zero_iff.2 h
    obtain ⟨Y, -⟩ := PiecewiseLinearManifoldSanity.exists_pLManifold X
    exact ⟨Y⟩

/-- The unit interval is no piecewise linear manifold of dimension `0`. -/
theorem isEmpty_pLManifold_zero_unitInterval : IsEmpty (PLManifold 0 unitInterval) :=
  ⟨fun Y => by
    have := (nonempty_pLManifold_zero_iff.1 ⟨Y⟩).1
    have : Infinite unitInterval := Set.Icc.infinite zero_lt_one
    exact not_finite unitInterval⟩

/-- A point is a piecewise linear manifold of dimension `0` only: in positive dimension the
link of a vertex is a ball or a sphere, hence has a point. -/
theorem nonempty_pLManifold_unit_iff (n : ℕ) : Nonempty (PLManifold n Unit) ↔ n = 0 := by
  constructor
  · rintro ⟨Y⟩
    cases n with
    | zero => rfl
    | succ m =>
      refine absurd Y.isCombinatorialManifoldWithBoundary
        (not_isCombinatorialManifoldWithBoundary_succ_of_subsingleton
          ⟨_, (Y.homeo.symm ()).2⟩ (fun a ha b hb => ?_) m)
      exact congrArg Subtype.val
        (Y.homeo.injective (Subsingleton.elim (Y.homeo ⟨a, ha⟩) (Y.homeo ⟨b, hb⟩)))
  · rintro rfl
    exact nonempty_pLManifold_zero_iff.2 ⟨inferInstance, inferInstance⟩

/-! ### Positive dimension -/

/-- A piecewise linear manifold of positive dimension has no isolated point: every point of the
polyhedron is an end of a segment of the polyhedron, inside a simplex or towards a vertex of the
link. -/
theorem not_isOpen_singleton (Y : PLManifold (n + 1) M) (x : M) : ¬ IsOpen ({x} : Set M) := by
  intro hx
  obtain ⟨w, hw, hseg⟩ :=
    exists_ne_segment_subset_space Y.isCombinatorialManifoldWithBoundary (Y.homeo.symm x).2
  refine not_isOpen_singleton_of_segment_subset (Y.homeo.symm x).2 hw hseg ?_
  have hset : Y.homeo ⁻¹' {x} = {Y.homeo.symm x} := by
    ext p
    rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff,
      Homeomorph.eq_symm_apply]
  exact hset ▸ hx.preimage Y.homeo.continuous

/-- A nonempty finite space is a piecewise linear manifold in dimension `0` alone, and is one
exactly when it is discrete. -/
theorem nonempty_pLManifold_iff_of_finite [Finite M] [Nonempty M] (n : ℕ) :
    Nonempty (PLManifold n M) ↔ n = 0 ∧ DiscreteTopology M := by
  constructor
  · rintro ⟨Y⟩
    have := (compactSpace_and_t2Space_and_secondCountableTopology Y).2.1
    cases n with
    | zero => exact ⟨rfl, inferInstance⟩
    | succ m => exact absurd (isOpen_discrete _) (not_isOpen_singleton Y (Classical.arbitrary M))
  · rintro ⟨rfl, h⟩
    exact nonempty_pLManifold_zero_iff.2 ⟨inferInstance, h⟩

/-! ### The simplex, its boundary, the unit interval and the circle -/

/-- The standard `n`-simplex is a piecewise linear manifold of dimension `n`, triangulated by a
complex with `n + 1` vertices in `ℝ^(n + 1)`. -/
theorem exists_pLManifold_stdSimplex (n : ℕ) :
    ∃ Y : PLManifold n (_root_.stdSimplex ℝ (Fin (n + 1))),
      Y.N = n + 1 ∧ Y.complex.vertices.ncard = n + 1 := by
  obtain ⟨X, hX⟩ := PiecewiseLinearManifoldSanity.exists_piecewiseLinearManifold_stdSimplex n
  obtain ⟨Y, hN, hcard⟩ := PiecewiseLinearManifoldSanity.exists_pLManifold X
  exact ⟨Y, hN.trans hX, hcard.trans hX⟩

/-- The boundary of the standard `(n + 1)`-simplex, the set of its points with a vanishing
coordinate, is a piecewise linear manifold of dimension `n`, triangulated by a complex with
`n + 2` vertices in `ℝ^(n + 2)`. -/
theorem exists_pLManifold_stdSimplexBoundary (n : ℕ) :
    ∃ Y : PLManifold n
        {x : Fin (n + 2) → ℝ | x ∈ _root_.stdSimplex ℝ (Fin (n + 2)) ∧ ∃ k, x k = 0},
      Y.N = n + 2 ∧ Y.complex.vertices.ncard = n + 2 := by
  obtain ⟨X, hX⟩ :=
    PiecewiseLinearManifoldSanity.exists_piecewiseLinearManifold_stdSimplexBoundary n
  obtain ⟨Y, hN, hcard⟩ := PiecewiseLinearManifoldSanity.exists_pLManifold X
  exact ⟨Y, hN.trans hX, hcard.trans hX⟩

/-- The unit interval is a piecewise linear manifold of dimension `1`, triangulated by a complex
with two vertices, its ends, each of which has the other as its link: a combinatorial `0`-ball
and no sphere. -/
theorem exists_pLManifold_unitInterval :
    ∃ Y : PLManifold 1 unitInterval, Y.complex.vertices.ncard = 2 := by
  obtain ⟨X, hX⟩ := PiecewiseLinearManifoldSanity.exists_piecewiseLinearManifold_unitInterval
  obtain ⟨Y, -, hcard⟩ := PiecewiseLinearManifoldSanity.exists_pLManifold X
  exact ⟨Y, hcard.trans hX⟩

/-- The unit circle of the complex plane is a piecewise linear manifold of dimension `1`,
triangulated by the boundary of a triangle: a complex with three vertices in `ℝ^3`. -/
theorem exists_pLManifold_circle :
    ∃ Y : PLManifold 1 Circle, Y.N = 3 ∧ Y.complex.vertices.ncard = 3 := by
  obtain ⟨X, hX⟩ := PiecewiseLinearManifoldSanity.exists_piecewiseLinearManifold_circle
  obtain ⟨Y, hN, hcard⟩ := PiecewiseLinearManifoldSanity.exists_pLManifold X
  exact ⟨Y, hN.trans hX, hcard.trans hX⟩

/-! ### Piecewise linear maps -/

/-- The identity is piecewise linear. -/
theorem isPLMap_id (Y : PLManifold n M) : Y.IsPLMap Y id := by
  have := isPLMap_affineMap Y.complex Y.isCombinatorialManifoldWithBoundary.1 (AffineMap.id ℝ _)
  simpa [PLManifold.IsPLMap] using this

/-- A composite of piecewise linear maps is piecewise linear. -/
theorem isPLMap_trans {m k : ℕ} {M' M'' : Type*} [TopologicalSpace M'] [TopologicalSpace M'']
    {X : PLManifold n M} {Y : PLManifold m M'} {Z : PLManifold k M''} {f : M → M'} {g : M' → M''}
    (hf : X.IsPLMap Y f) (hg : Y.IsPLMap Z g) : X.IsPLMap Z (g ∘ f) := by
  have := Geometry.SimplicialComplex.BasicSanity.isPLMap_comp
    (f := fun x => Y.homeo.symm (f (X.homeo x))) hf hg
  simpa [PLManifold.IsPLMap, Function.comp_def] using this

/-- A piecewise linear map is continuous. -/
theorem continuous_of_pLManifold_isPLMap {m : ℕ} {M' : Type*} [TopologicalSpace M']
    {X : PLManifold n M} {Y : PLManifold m M'} {f : M → M'} (hf : X.IsPLMap Y f) :
    Continuous f := by
  have h : Continuous fun x => Y.homeo.symm (f (X.homeo x)) :=
    Topology.IsInducing.subtypeVal.continuous_iff.2 (continuous_of_isPLMap hf)
  simpa [Function.comp_def] using Y.homeo.continuous.comp (h.comp X.homeo.symm.continuous)

/-- A piecewise linear map that needs a subdivision: on the interval, triangulated by one edge,
the fold at the midpoint is piecewise linear and is affine on no ambient space. -/
theorem exists_isPLMap_not_affine :
    ∃ (Y : PLManifold 1 unitInterval) (f : unitInterval → unitInterval),
      Y.complex.vertices.ncard = 2 ∧ Y.IsPLMap Y f ∧
      ¬ ∃ g : EuclideanSpace ℝ (Fin Y.N) →ᵃ[ℝ] EuclideanSpace ℝ (Fin Y.N),
        ∀ x : Y.complex.space,
          (Y.homeo.symm (f (Y.homeo x)) : EuclideanSpace ℝ (Fin Y.N)) = g x := by
  classical
  obtain ⟨Y, hv⟩ := exists_pLManifold_unitInterval
  have hinf : Y.complex.space.Infinite := by
    have : Infinite unitInterval := Set.Icc.infinite zero_lt_one
    exact Set.infinite_coe_iff.1 (Infinite.of_injective _ Y.homeo.symm.injective)
  obtain ⟨a, b, hab, -, hspace⟩ := exists_space_eq_segment hv hinf
  -- the coordinate along the edge
  obtain ⟨l, hl⟩ := LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule ℝ _) →ₗ[ℝ] ℝ)
    (v := b - a) (by simpa [sub_eq_zero] using hab.symm) 1
  let c : EuclideanSpace ℝ (Fin Y.N) →ᵃ[ℝ] ℝ := l.toAffineMap - AffineMap.const ℝ _ (l a)
  have hc : ∀ t : ℝ, c (AffineMap.lineMap a b t) = t := fun t => by
    simp [c, AffineMap.lineMap_apply_module', hl.2]
  let A : EuclideanSpace ℝ (Fin Y.N) →ᵃ[ℝ] Fin 2 →₀ ℝ :=
    (AffineMap.lineMap (Finsupp.single 0 1) (Finsupp.single 1 1)).comp c
  have hAt : ∀ t : ℝ, A (AffineMap.lineMap a b t) 0 = 1 - t ∧
      A (AffineMap.lineMap a b t) 1 = t := fun t => by
    simp only [A, AffineMap.comp_apply, hc]
    simp [AffineMap.lineMap_apply_module]
  have hA : ∀ x ∈ Y.complex.space, A x ∈ (stdSimplex 1).space := by
    intro x hx
    rw [hspace, segment_eq_image_lineMap] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [mem_space_stdSimplex]
    have := ht.1
    have := ht.2
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · change 0 ≤ A (AffineMap.lineMap a b t) 0
        rw [(hAt t).1]
        linarith
      · change 0 ≤ A (AffineMap.lineMap a b t) 1
        rw [(hAt t).2]
        linarith
    · rw [Fin.sum_univ_two, (hAt t).1, (hAt t).2]
      ring
  let T : Y.complex.space → EuclideanSpace ℝ (Fin Y.N) := fun x =>
    AffineMap.lineMap a b |A x 0 - A x 1|
  have hA' : Y.complex.IsPLMap fun x : Y.complex.space => A x :=
    isPLMap_affineMap Y.complex Y.isCombinatorialManifoldWithBoundary.1 A
  have habs : Y.complex.IsPLMap fun x : Y.complex.space => |A x 0 - A x 1| :=
    isPLMap_comp (f := fun x : Y.complex.space => (⟨A x, hA x x.2⟩ : (stdSimplex 1).space))
      (g := fun z : (stdSimplex 1).space => |(z : Fin 2 →₀ ℝ) 0 - (z : Fin 2 →₀ ℝ) 1|)
      hA' isPLMap_abs_sub_and_not_affineMap.1
  have hT : Y.complex.IsPLMap T := isPLMap_affineMap_comp habs (AffineMap.lineMap a b)
  have hmem : ∀ x, T x ∈ Y.complex.space := by
    intro x
    obtain ⟨h0, h1⟩ := (mem_space_stdSimplex 1 _).1 (hA x x.2)
    rw [Fin.sum_univ_two] at h1
    rw [hspace, segment_eq_image_lineMap]
    have := h0 0
    have := h0 1
    exact ⟨_, ⟨abs_nonneg _, abs_le.2 ⟨by linarith, by linarith⟩⟩, rfl⟩
  refine ⟨Y, fun y => Y.homeo ⟨T (Y.homeo.symm y), hmem _⟩, hv,
    by simpa [PLManifold.IsPLMap] using hT, ?_⟩
  rintro ⟨g, hg⟩
  have hval : ∀ t ∈ Set.Icc (0 : ℝ) 1, g (AffineMap.lineMap a b t) =
      AffineMap.lineMap a b |1 - 2 * t| := by
    intro t ht
    have hx : AffineMap.lineMap a b t ∈ Y.complex.space := by
      rw [hspace, segment_eq_image_lineMap]
      exact ⟨t, ht, rfl⟩
    rw [← hg ⟨_, hx⟩]
    simp only [T, Homeomorph.symm_apply_apply, (hAt t).1, (hAt t).2]
    ring_nf
  have h0 := hval 0 (by norm_num)
  have h1 := hval 1 (by norm_num)
  have hm := hval (1 / 2) (by norm_num)
  rw [AffineMap.apply_lineMap] at h0 h1 hm
  norm_num at h0 h1 hm
  rw [h0, h1] at hm
  simp at hm
  exact hab hm.symm

/-- A structure `(M, K, φ)` carried along a homeomorphism `e` to `(M', K, e ∘ φ)`: the
homeomorphism and its inverse are piecewise linear between the two, being the identity of `|K|`
read through the triangulations. -/
theorem isPLMap_transport {M' : Type*} [TopologicalSpace M'] (Y : PLManifold n M) (e : M ≃ₜ M') :
    Y.IsPLMap ⟨Y.N, Y.complex, Y.isCombinatorialManifoldWithBoundary, Y.homeo.trans e⟩ e ∧
      PLManifold.IsPLMap ⟨Y.N, Y.complex, Y.isCombinatorialManifoldWithBoundary, Y.homeo.trans e⟩
        Y e.symm := by
  have := isPLMap_affineMap Y.complex Y.isCombinatorialManifoldWithBoundary.1 (AffineMap.id ℝ _)
  exact ⟨by simpa [PLManifold.IsPLMap] using this, by simpa [PLManifold.IsPLMap] using this⟩

/-- Being piecewise linear is more than being continuous: on the interval, triangulated by one
edge, the square of the coordinate along the edge is continuous and not piecewise linear. -/
theorem exists_continuous_not_isPLMap :
    ∃ (Y : PLManifold 1 unitInterval) (f : unitInterval → unitInterval),
      Continuous f ∧ ¬ Y.IsPLMap Y f := by
  classical
  obtain ⟨Y, hv⟩ := exists_pLManifold_unitInterval
  have hinf : Y.complex.space.Infinite := by
    have : Infinite unitInterval := Set.Icc.infinite zero_lt_one
    exact Set.infinite_coe_iff.1 (Infinite.of_injective _ Y.homeo.symm.injective)
  obtain ⟨a, b, hab, -, hspace⟩ := exists_space_eq_segment hv hinf
  obtain ⟨l, hl⟩ := LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule ℝ _) →ₗ[ℝ] ℝ)
    (v := b - a) (by simpa [sub_eq_zero] using hab.symm) 1
  let c : EuclideanSpace ℝ (Fin Y.N) →ᵃ[ℝ] ℝ := l.toAffineMap - AffineMap.const ℝ _ (l a)
  have hc : ∀ t : ℝ, c (AffineMap.lineMap a b t) = t := fun t => by
    simp [c, AffineMap.lineMap_apply_module', hl.2]
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap a b t ∈ Y.complex.space := by
    intro t ht
    rw [hspace, segment_eq_image_lineMap]
    exact ⟨t, ht, rfl⟩
  have hsq : ∀ x : Y.complex.space, c x ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    have hx : (x : EuclideanSpace ℝ (Fin Y.N)) ∈ AffineMap.lineMap a b '' Set.Icc (0 : ℝ) 1 :=
      segment_eq_image_lineMap ℝ a b ▸ hspace.subset x.2
    obtain ⟨t, ⟨h0, h1⟩, hxt⟩ := hx
    rw [← hxt, hc]
    exact ⟨sq_nonneg t, pow_le_one₀ h0 h1⟩
  let T : Y.complex.space → Y.complex.space := fun x => ⟨_, hmem _ (hsq x)⟩
  refine ⟨Y, fun y => Y.homeo (T (Y.homeo.symm y)), ?_, fun h => ?_⟩
  · have hcT : Continuous T := (AffineMap.lineMap_continuous.comp
      ((c.continuous_of_finiteDimensional.comp continuous_subtype_val).pow 2)).subtype_mk _
    exact Y.homeo.continuous.comp (hcT.comp Y.homeo.symm.continuous)
  · have hT : Y.complex.IsPLMap fun x => (T x : EuclideanSpace ℝ (Fin Y.N)) := by
      simpa [PLManifold.IsPLMap] using h
    have hB : ∀ p : (stdSimplex 1).space, (p : Fin 2 →₀ ℝ) 0 ∈ Set.Icc (0 : ℝ) 1 := fun p => by
      obtain ⟨h0, h1⟩ := (mem_space_stdSimplex 1 _).1 p.2
      rw [Fin.sum_univ_two] at h1
      have := h0 1
      exact ⟨h0 0, by linarith⟩
    refine not_isPLMap_sq ?_
    have := isPLMap_comp
      (f := fun p : (stdSimplex 1).space => (⟨_, hmem _ (hB p)⟩ : Y.complex.space))
      (isPLMap_affineMap (stdSimplex 1) (finite_faces_stdSimplex_and_boundary 1).1
        ((AffineMap.lineMap a b).comp (Finsupp.lapply 0).toAffineMap))
      (isPLMap_affineMap_comp hT c)
    simpa [T, Function.comp_def, hc] using this

/-- A map of the interval that jumps at an end is not piecewise linear. -/
theorem not_isPLMap_jump (Y : PLManifold 1 unitInterval) :
    ¬ Y.IsPLMap Y (fun t => if t = 1 then 1 else 0) := by
  intro h
  have hc := continuous_of_pLManifold_isPLMap h
  have hr := intermediate_value_univ (0 : unitInterval) 1 (continuous_subtype_val.comp hc)
  obtain ⟨t, ht⟩ := hr (show (1 / 2 : ℝ) ∈ _ by simp; norm_num)
  by_cases h1 : t = 1 <;> norm_num [h1] at ht

/-! ### Curves: local shape, and the triod -/

/-- In a piecewise linear `1`-manifold the link of a vertex has at most two points. -/
theorem exists_link_subset_pair (Y : PLManifold 1 M) {v : EuclideanSpace ℝ (Fin Y.N)}
    (hv : v ∈ Y.complex.vertices) :
    ∃ a b, {v, a} ∈ Y.complex.faces ∧ {v, b} ∈ Y.complex.faces ∧ a ≠ v ∧ b ≠ v ∧
      ∀ t ∈ (Y.complex.link {v}).faces, t = {a} ∨ t = {b} := by
  classical
  have hmem : ∀ a, {a} ∈ (Y.complex.link {v}).faces → {v, a} ∈ Y.complex.faces ∧ a ≠ v :=
    fun a ha => ⟨ha.2.2, fun h => Finset.disjoint_left.1 ha.2.1 (Finset.mem_singleton_self v)
      (h ▸ Finset.mem_singleton_self a)⟩
  rcases ((isCombinatorialManifold_one_iff _).2.1 Y.isCombinatorialManifoldWithBoundary).2 v hv
    with ⟨a, b, -, h⟩ | ⟨a, h⟩
  · have ha := hmem a (h ▸ Set.mem_insert _ _)
    have hb := hmem b (h ▸ Set.mem_insert_of_mem _ rfl)
    exact ⟨a, b, ha.1, hb.1, ha.2, hb.2, fun t ht => by rw [h] at ht; exact ht⟩
  · have ha := hmem a (h ▸ rfl)
    exact ⟨a, a, ha.1, ha.1, ha.2, ha.2, fun t ht => Or.inl (by rw [h] at ht; exact ht)⟩

/-- The distance from an end is injective on a segment. -/
theorem injOn_dist_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : E} :
    Set.InjOn (fun q => dist a q) (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ h
  simp only [dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg ht.1, abs_of_nonneg ht'.1] at h
  rcases eq_or_ne (dist a b) 0 with h0 | h0
  · rw [dist_eq_zero.1 h0]
    simp
  · rw [mul_right_cancel₀ h0 h]

/-- A piecewise linear `1`-manifold is locally a piece of the line: every point has a
neighbourhood with a continuous injective map to `ℝ`. -/
theorem exists_nhds_injOn_real (Y : PLManifold 1 M) (x : M) :
    ∃ U ∈ 𝓝 x, ∃ f : M → ℝ, ContinuousOn f U ∧ Set.InjOn f U := by
  classical
  set K := Y.complex with hKdef
  set p : EuclideanSpace ℝ (Fin Y.N) := (Y.homeo.symm x : EuclideanSpace ℝ (Fin Y.N)) with hpdef
  set S : Set (EuclideanSpace ℝ (Fin Y.N)) :=
    ⋃ t ∈ {t ∈ K.faces | p ∉ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin Y.N)))},
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin Y.N))) with hS
  have hSclosed : IsClosed S :=
    (Y.isCombinatorialManifoldWithBoundary.1.subset fun t ht => ht.1).isClosed_biUnion
      fun t _ => t.finite_toSet.isClosed_convexHull ℝ
  have hpS : p ∉ S := by
    rw [hS, Set.mem_iUnion₂]
    rintro ⟨t, ht, hpt⟩
    exact ht.2 hpt
  -- near `p` only the simplices through `p` are met
  have hnear : ∀ q ∈ K.space, q ∉ S → ∃ t ∈ K.faces,
      p ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin Y.N))) ∧
        q ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin Y.N))) := by
    intro q hq hqS
    obtain ⟨t, ht, hqt⟩ := mem_space_iff.1 hq
    refine ⟨t, ht, ?_, hqt⟩
    by_contra hpt
    exact hqS (Set.mem_iUnion₂.2 ⟨t, ⟨ht, hpt⟩, hqt⟩)
  have hcard : ∀ t ∈ K.faces, t.card ≤ 2 := by
    intro t ht
    by_contra hlt
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces ht
    have hne : (t.erase v).Nonempty :=
      Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hv]; omega)
    have hl : t.erase v ∈ (K.link {v}).faces :=
      ⟨K.down_closed ht (Finset.erase_subset v t) hne,
        Finset.disjoint_singleton_left.2 (Finset.notMem_erase v t), by
          rw [← Finset.insert_eq, Finset.insert_erase hv]; exact ht⟩
    obtain ⟨a, b, -, -, -, -, hab⟩ := exists_link_subset_pair Y
      (K.down_closed ht (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v))
    have := Finset.card_erase_of_mem hv
    rcases hab _ hl with h | h <;> rw [h, Finset.card_singleton] at this <;> omega
  suffices key : ∃ g : EuclideanSpace ℝ (Fin Y.N) → ℝ,
      ContinuousOn g (K.space \ S) ∧ Set.InjOn g (K.space \ S) by
    obtain ⟨g, hg, hinj⟩ := key
    have hcont : Continuous fun y => (Y.homeo.symm y : EuclideanSpace ℝ (Fin Y.N)) :=
      continuous_subtype_val.comp Y.homeo.symm.continuous
    refine ⟨(fun y => (Y.homeo.symm y : EuclideanSpace ℝ (Fin Y.N))) ⁻¹' Sᶜ,
      (hSclosed.isOpen_compl.preimage hcont).mem_nhds hpS, fun y => g (Y.homeo.symm y),
      hg.comp hcont.continuousOn fun y hy => ⟨(Y.homeo.symm y).2, hy⟩, fun y hy z hz h => ?_⟩
    exact Y.homeo.symm.injective
      (Subtype.ext (hinj ⟨(Y.homeo.symm y).2, hy⟩ ⟨(Y.homeo.symm z).2, hz⟩ h))
  by_cases hvp : p ∈ K.vertices
  · -- at a vertex: at most two segments, one on each side of `0`
    obtain ⟨a, b, ha, hb, hav, hbv, hab⟩ := exists_link_subset_pair Y hvp
    have hsub : K.space \ S ⊆ segment ℝ p a ∪ segment ℝ p b := by
      rintro q ⟨hq, hqS⟩
      obtain ⟨t, ht, hpt, hqt⟩ := hnear q hq hqS
      have hp : p ∈ t := by
        have hi := K.inter_subset_convexHull hvp ht ⟨subset_convexHull ℝ _ (by simp), hpt⟩
        by_contra hp
        rw [show ((({p} : Finset _) : Set (EuclideanSpace ℝ (Fin Y.N))) ∩ ↑t) = ∅ by
          simpa using hp, convexHull_empty] at hi
        exact hi
      rcases (t.erase p).eq_empty_or_nonempty with he | hne
      · rw [← Finset.insert_erase hp, he] at hqt
        simp only [insert_empty_eq, Finset.coe_singleton, convexHull_singleton,
          Set.mem_singleton_iff] at hqt
        exact Or.inl (hqt ▸ left_mem_segment ℝ p a)
      · have hl : t.erase p ∈ (K.link {p}).faces :=
          ⟨K.down_closed ht (Finset.erase_subset p t) hne,
            Finset.disjoint_singleton_left.2 (Finset.notMem_erase p t), by
              rw [← Finset.insert_eq, Finset.insert_erase hp]; exact ht⟩
        rw [← Finset.insert_erase hp] at hqt
        rcases hab _ hl with h | h <;> rw [h, Finset.coe_insert, Finset.coe_singleton,
          convexHull_pair] at hqt
        · exact Or.inl hqt
        · exact Or.inr hqt
    set g : EuclideanSpace ℝ (Fin Y.N) → ℝ :=
      fun q => if q ∈ segment ℝ p a then dist p q else -dist p q with hg
    have hA : ∀ q ∈ segment ℝ p a, g q = dist p q := fun q hq => if_pos hq
    have hmeet : a ≠ b → ∀ q ∈ segment ℝ p b, q ∈ segment ℝ p a → q = p := by
      intro hne q hqb hqa
      have hi := K.inter_subset_convexHull ha hb ⟨by simpa [convexHull_pair] using hqa,
        by simpa [convexHull_pair] using hqb⟩
      have hset : ((({p, a} : Finset _) : Set (EuclideanSpace ℝ (Fin Y.N))) ∩
          ↑({p, b} : Finset (EuclideanSpace ℝ (Fin Y.N)))) = {p} := by
        ext z
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_inter_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2⟩
          rcases h1 with h1 | h1
          · exact h1
          · rcases h2 with h2 | h2
            · exact h2
            · exact absurd (h1.symm.trans h2) hne
        · rintro rfl
          exact ⟨Or.inl rfl, Or.inl rfl⟩
      rw [hset, convexHull_singleton] at hi
      exact hi
    have hdist : Continuous fun q => dist p q := continuous_const.dist continuous_id
    refine ⟨g, ?_, ?_⟩
    · refine ContinuousOn.mono ?_ hsub
      refine ContinuousOn.union_of_isClosed
        (hdist.continuousOn.congr hA) ?_ ?_ ?_
      · rcases eq_or_ne a b with rfl | hne
        · exact hdist.continuousOn.congr hA
        · refine hdist.neg.continuousOn.congr fun q hq => ?_
          by_cases hqa : q ∈ segment ℝ p a
          · rw [hA q hqa, hmeet hne q hq hqa]; simp
          · exact if_neg hqa
      all_goals
        rw [← convexHull_pair]
        exact (Set.toFinite _).isClosed_convexHull ℝ
    · intro q hq r hr h
      by_cases hqa : q ∈ segment ℝ p a <;> by_cases hra : r ∈ segment ℝ p a
      · rw [hA q hqa, hA r hra] at h
        exact injOn_dist_segment hqa hra h
      · rw [hA q hqa, show g r = -dist p r from if_neg hra] at h
        have h1 : dist p r = 0 := le_antisymm (by linarith [dist_nonneg (x := p) (y := q)])
          dist_nonneg
        exact absurd ((dist_eq_zero.1 h1) ▸ left_mem_segment ℝ p a) hra
      · rw [hA r hra, show g q = -dist p q from if_neg hqa] at h
        have h1 : dist p q = 0 := le_antisymm (by linarith [dist_nonneg (x := p) (y := r)])
          dist_nonneg
        exact absurd ((dist_eq_zero.1 h1) ▸ left_mem_segment ℝ p a) hqa
      · rw [show g q = -dist p q from if_neg hqa, show g r = -dist p r from if_neg hra,
          neg_inj] at h
        exact injOn_dist_segment ((hsub hq).resolve_left hqa) ((hsub hr).resolve_left hra) h
  · -- inside an edge: only that edge
    obtain ⟨s, hs, hps⟩ := mem_space_iff.1 (Y.homeo.symm x).2
    have hs2 : s.card = 2 := by
      refine le_antisymm (hcard s hs) ?_
      by_contra hlt
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1
        (le_antisymm (by omega) (Finset.card_pos.2 (K.nonempty_of_mem_faces hs)))
      rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hps
      exact hvp (by rw [hpdef, hps]; exact hs)
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hs2
    have hsub : K.space \ S ⊆ segment ℝ a b := by
      rintro q ⟨hq, hqS⟩
      obtain ⟨t, ht, hpt, hqt⟩ := hnear q hq hqS
      have hst : ({a, b} : Finset _) ⊆ t := by
        have hi := K.inter_subset_convexHull hs ht ⟨hps, hpt⟩
        rw [← Finset.coe_inter] at hi
        have hne : (({a, b} : Finset (EuclideanSpace ℝ (Fin Y.N))) ∩ t).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h
          rw [h, Finset.coe_empty, convexHull_empty] at hi
          exact hi
        have hface := K.down_closed hs Finset.inter_subset_left hne
        have h2 : 2 ≤ (({a, b} : Finset (EuclideanSpace ℝ (Fin Y.N))) ∩ t).card := by
          by_contra hlt
          obtain ⟨v, hv⟩ :=
            Finset.card_eq_one.1 (le_antisymm (by omega) (Finset.card_pos.2 hne))
          rw [hv, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hi
          rw [hv] at hface
          exact hvp (by rw [hpdef, hi]; exact hface)
        have := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hs2 ▸ h2)
        exact this ▸ Finset.inter_subset_right
      rw [← Finset.eq_of_subset_of_card_le hst (by rw [hs2]; exact hcard t ht), Finset.coe_insert,
        Finset.coe_singleton, convexHull_pair] at hqt
      exact hqt
    exact ⟨fun q => dist a q, (continuous_const.dist continuous_id).continuousOn,
      injOn_dist_segment.mono hsub⟩

/-- The triod: three segments of the plane with one common end. -/
def triodSpace : Set (ℝ × ℝ) :=
  {p | (p.2 = 0 ∧ p.1 ∈ Set.Icc (-1) 1) ∨ (p.1 = 0 ∧ p.2 ∈ Set.Icc 0 1)}

/-- The triod is compact, but no piecewise linear `1`-manifold: at the common end it is no piece
of a line. -/
theorem isEmpty_pLManifold_one_triod : IsEmpty (PLManifold 1 triodSpace) := by
  refine ⟨fun Y => ?_⟩
  let c : triodSpace := ⟨(0, 0), Or.inl ⟨rfl, by simp⟩⟩
  obtain ⟨U, hU, f, hf, hinj⟩ := exists_nhds_injOn_real Y c
  let d : Fin 3 → ℝ × ℝ := ![(1, 0), (-1, 0), (0, 1)]
  have hd : ∀ (k : Fin 3) (t : unitInterval), (t : ℝ) • d k ∈ triodSpace := by
    intro k t
    have := t.2.1
    have := t.2.2
    fin_cases k
    · exact Or.inl (by simp [d]; constructor <;> linarith)
    · exact Or.inl (by simp [d]; constructor <;> linarith)
    · exact Or.inr (by simp [d])
  let arm : Fin 3 → unitInterval → triodSpace := fun k t => ⟨(t : ℝ) • d k, hd k t⟩
  have hcont : ∀ k, Continuous (arm k) := fun k => by
    exact (continuous_subtype_val.smul continuous_const).subtype_mk _
  have harm0 : ∀ k, arm k 0 = c := fun k => Subtype.ext (by simp [arm, c, Prod.zero_eq_mk])
  have hne : ∀ k l (t t' : unitInterval), t ≠ 0 → arm k t = arm l t' → k = l := by
    intro k l t t' ht h
    have h' : (t : ℝ) • d k = (t' : ℝ) • d l := congrArg Subtype.val h
    have htpos : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun e => ht (Subtype.ext e.symm)
    have := t'.2.1
    have h1 := congrArg Prod.fst h'
    have h2 := congrArg Prod.snd h'
    fin_cases k <;> fin_cases l <;> simp [d] at h1 h2 <;>
      first
      | rfl
      | (exfalso; linarith)
      | exact absurd h1 ht
      | exact absurd h2 ht
  have hev : ∀ᶠ t in 𝓝 (0 : unitInterval), ∀ k, arm k t ∈ U :=
    Filter.eventually_all.2 fun k =>
      (hcont k).continuousAt.preimage_mem_nhds (by rw [harm0 k]; exact hU)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  let T : unitInterval := ⟨min (ε / 2) 1, le_min (by linarith) zero_le_one, min_le_right _ _⟩
  have hTpos : (0 : unitInterval) < T := by
    change (0 : ℝ) < min (ε / 2) 1
    exact lt_min (by linarith) one_pos
  have hmem : ∀ k, ∀ t ∈ Set.Icc (0 : unitInterval) T, arm k t ∈ U := by
    intro k t ht
    refine hball ?_ k
    have h1 : (t : ℝ) ≤ min (ε / 2) 1 := ht.2
    have h2 : (t : ℝ) ≤ ε / 2 := h1.trans (min_le_left _ _)
    rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero, abs_of_nonneg t.2.1]
    linarith
  let g : Fin 3 → unitInterval → ℝ := fun k t => f (arm k t) - f c
  have hg0 : ∀ k, g k 0 = 0 := fun k => by simp [g, harm0 k]
  have hgc : ∀ k, ContinuousOn (g k) (Set.Icc 0 T) := fun k =>
    (hf.comp (hcont k).continuousOn (hmem k)).sub continuousOn_const
  have hgT : ∀ k, g k T ≠ 0 := by
    intro k hk
    have h := hinj (hmem k T ⟨bot_le, le_rfl⟩) (mem_of_mem_nhds hU) (sub_eq_zero.1 hk)
    rw [← harm0 k] at h
    exact hTpos.ne' (Subtype.ext (by
      have h' : (T : ℝ) • d k = ((0 : unitInterval) : ℝ) • d k := congrArg Subtype.val h
      fin_cases k <;> simpa [d] using h'))
  -- two arms leave `c` to the same side of the line
  obtain ⟨k, l, hkl, hside⟩ : ∃ k l, k ≠ l ∧ (0 < g k T ↔ 0 < g l T) := by
    by_cases h01 : (0 < g 0 T ↔ 0 < g 1 T)
    · exact ⟨0, 1, by decide, h01⟩
    by_cases h02 : (0 < g 0 T ↔ 0 < g 2 T)
    · exact ⟨0, 2, by decide, h02⟩
    exact ⟨1, 2, by decide, by tauto⟩
  obtain ⟨m, hm0, hmk, hml⟩ : ∃ m, m ≠ 0 ∧ m ∈ Set.uIcc (g k 0) (g k T) ∧
      m ∈ Set.uIcc (g l 0) (g l T) := by
    rw [hg0, hg0]
    by_cases hp : 0 < g k T
    · have hq := hside.1 hp
      exact ⟨min (g k T) (g l T), (lt_min hp hq).ne',
        Set.mem_uIcc.2 (Or.inl ⟨(lt_min hp hq).le, min_le_left _ _⟩),
        Set.mem_uIcc.2 (Or.inl ⟨(lt_min hp hq).le, min_le_right _ _⟩)⟩
    · have hk' : g k T < 0 := lt_of_le_of_ne (not_lt.1 hp) (hgT k)
      have hl' : g l T < 0 := lt_of_le_of_ne (not_lt.1 (fun hq => hp (hside.2 hq))) (hgT l)
      exact ⟨max (g k T) (g l T), (max_lt hk' hl').ne,
        Set.mem_uIcc.2 (Or.inr ⟨le_max_left _ _, (max_lt hk' hl').le⟩),
        Set.mem_uIcc.2 (Or.inr ⟨le_max_right _ _, (max_lt hk' hl').le⟩)⟩
  obtain ⟨t, ht, htm⟩ := intermediate_value_uIcc
    (by rw [Set.uIcc_of_le hTpos.le]; exact hgc k) hmk
  obtain ⟨t', ht', htm'⟩ := intermediate_value_uIcc
    (by rw [Set.uIcc_of_le hTpos.le]; exact hgc l) hml
  rw [Set.uIcc_of_le hTpos.le] at ht ht'
  have ht0 : t ≠ 0 := fun h => hm0 (by rw [← htm, h, hg0])
  exact hkl (hne k l t t' ht0 (hinj (hmem k t ht) (hmem l t' ht')
    (sub_left_inj.1 (htm.trans htm'.symm))))

end PLManifoldSanity

namespace AdditionalLemmas.PiecewiseDifferentiable

open Set Geometry
open scoped Manifold

/-- The interval `[0, 1]`, a manifold with boundary, is triangulated by one edge, and the
triangulation is piecewise differentiable although the edge ends on the boundary. -/
theorem exists_isPiecewiseDifferentiable_Icc :
    ∃ (K : SimplicialComplex ℝ ℝ) (φ : K.space ≃ₜ Icc (0 : ℝ) 1), {0, 1} ∈ K.faces ∧
      (∀ x, (φ x : ℝ) = x) ∧ K.IsPiecewiseDifferentiable (𝓡∂ 1) φ := by
  obtain ⟨K, hK⟩ := PiecewiseDifferentiableSanity.exists_faces_eq_segment01
  exact ⟨K, .setCongr (PiecewiseDifferentiableSanity.space_eq_Icc_of_faces K hK),
    (hK _).2 ⟨subset_rfl, Finset.insert_ne_empty _ _⟩, fun _ => rfl,
    PiecewiseDifferentiableSanity.isPiecewiseSmoothImmersion_Icc01 K _ fun _ => rfl⟩

/-- A map to a vector space that is affine on every closed simplex, with a linear part that is
injective on the directions of the simplex, is piecewise differentiable. It may be creased where
two simplices meet. -/
theorem isPiecewiseDifferentiable_of_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : SimplicialComplex ℝ E) (φ : K.space → F)
    (h : ∀ s ∈ K.faces, ∃ (A : E →L[ℝ] F) (c : F),
      (∀ x : K.space, (x : E) ∈ convexHull ℝ (s : Set E) → φ x = A x + c) ∧
      ∀ v ∈ vectorSpan ℝ (s : Set E), A v = 0 → v = 0) :
    K.IsPiecewiseDifferentiable 𝓘(ℝ, F) φ := by
  intro s hs x _
  obtain ⟨A, c, hg, hinj⟩ := h s hs
  refine ⟨fun y => A y + c, univ, Filter.univ_mem, (A.contDiff.add contDiff_const).contDiffOn,
    fun y hy => ⟨?_, ?_⟩, fun v hv h0 => hinj v hv ?_⟩
  · simp [chartAt_self_eq]
  · simp [chartAt_self_eq, hg y hy.2]
  · simpa using h0

/-- The kink `x ↦ |x|` is not piecewise differentiable if `[-1, 1]` is one edge. -/
theorem not_isPiecewiseDifferentiable_abs (K : SimplicialComplex ℝ ℝ) (h : {-1, 1} ∈ K.faces) :
    ¬ K.IsPiecewiseDifferentiable 𝓘(ℝ, ℝ) fun x => |(x : ℝ)| :=
  PiecewiseDifferentiableSanity.not_isPiecewiseSmoothImmersion_abs K _ h (by simp) (by simp) _
    fun _ => rfl

end AdditionalLemmas.PiecewiseDifferentiable
