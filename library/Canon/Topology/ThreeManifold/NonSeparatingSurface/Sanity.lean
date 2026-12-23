/-
Tests for surfaces in a 3-manifold and non-separating surfaces.
-/
import Canon.Topology.ThreeManifold.NonSeparatingSurface
import Canon.Topology.ThreeManifold.TwoSided
import Canon.Bordism.Unoriented.Witnesses.KleinBottle
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace
import Canon.Manifold.Orientation.Sum
import Canon.Manifold3.Models.CircleProduct
import Canon.Manifold3.Models.SolidTorusBoundary
import Canon.Manifold3.Models.Standard

/-!
# Tests for surfaces in a 3-manifold and non-separating surfaces

The models are the products `S¹ × D` of the circle and a surface `D`
(`Manifold3.CircleProd D`), in which the fibre `{w} × D` is a properly embedded copy of `D` with
a bicollar that fills the complement of the opposite fibre:

* the meridian disc of the solid torus, the torus fibre of the 3-torus and the annulus fibre of
  the thickened torus are non-separating surfaces;
* two opposite meridian discs of the solid torus, and the torus at the middle level of the
  thickened torus, are surfaces that separate;
* the plane fibre of `S¹ × ℝ²` (not compact), the Klein bottle fibre of `S¹ × K` (not
  orientable), a meridian disc covered twice (not an embedding) and the empty surface are not
  surfaces in the sense of the definition, although their complements are connected;
* the boundary torus of the solid torus is not properly embedded.
-/

namespace NonSeparatingSurfaceSanity

open Set Topology Manifold Manifold3 ContinuousMap
open scoped Manifold ContDiff

noncomputable section

/-! ### General properties -/

/-- A bicollar of the whole surface is a local bicollar at each of its points.
(`ContinuousMap.IsTwoSided` asks for a closed embedding with an open embedding of `F × ℝ`
extending it.) -/
theorem exists_bicollar_of_isTwoSided {F M : Type*} [TopologicalSpace F] [TopologicalSpace M]
    {f : C(F, M)} (h : f.IsTwoSided) (x : F) :
    ∃ U : Set F, IsOpen U ∧ x ∈ U ∧ ∃ C : C(U × ℝ, M), IsOpenEmbedding C ∧
      (∀ y : U, C (y, 0) = f y) ∧ ∀ p : U × ℝ, C p ∈ range f → p.2 = 0 := by
  obtain ⟨-, ⟨B⟩⟩ := h
  let e : ↥(univ : Set F) × ℝ ≃ₜ F × ℝ := (Homeomorph.Set.univ F).prodCongr (Homeomorph.refl ℝ)
  refine ⟨univ, isOpen_univ, mem_univ x, B.toFun.comp ⟨e, e.continuous⟩,
    B.isOpenEmbedding.comp e.isOpenEmbedding, fun y => B.zero y, ?_⟩
  rintro p ⟨y, hy⟩
  have h1 : B.toFun (y, 0) = B.toFun (e p) := (B.zero y).trans hy
  have h2 := B.isOpenEmbedding.injective h1
  exact (congrArg Prod.snd h2).symm

section General

variable {F M : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) 1 F] [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡∂ 3) 1 M] {f : C(F, M)}

/-- A non-separating surface is a surface. -/
theorem isSurfaceIn_of_isNonSeparatingSurface (h : f.IsNonSeparatingSurface) : f.IsSurfaceIn :=
  h.1

/-- The image of a surface is a compact subset of the 3-manifold. -/
theorem isCompact_range_of_isSurfaceIn (h : f.IsSurfaceIn) : IsCompact (range f) :=
  haveI := h.compactSpace
  isCompact_range f.continuous

/-- A surface in `M` sends its boundary points, and no other points, into the boundary of
`M`. -/
theorem mem_boundary_iff_of_isSurfaceIn (h : f.IsSurfaceIn) (x : F) :
    f x ∈ (𝓡∂ 3).boundary M ↔ x ∈ (𝓡∂ 2).boundary F := by
  rw [← h.preimage_boundary]
  rfl

/-- A closed surface in `M` lies in the interior of `M`. -/
theorem disjoint_range_boundary_of_isSurfaceIn (h : f.IsSurfaceIn)
    (hF : (𝓡∂ 2).boundary F = ∅) : Disjoint (range f) ((𝓡∂ 3).boundary M) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ hx
  have := (mem_boundary_iff_of_isSurfaceIn h x).1 hx
  rw [hF] at this
  exact this

/-- A surface in `M` has no interior point in `M`: next to each of its points there are points
of its bicollar off the surface. -/
theorem interior_range_eq_empty_of_isSurfaceIn (h : f.IsSurfaceIn) : interior (range f) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨x, rfl⟩ := interior_subset hy
  obtain ⟨U, -, hxU, C, -, hC0, hCr⟩ := h.locallyBicollared x
  have hcont : Continuous fun t : ℝ => C ((⟨x, hxU⟩ : U), t) :=
    C.continuous.comp (continuous_const.prodMk continuous_id)
  have hopen : IsOpen ((fun t : ℝ => C ((⟨x, hxU⟩ : U), t)) ⁻¹' interior (range f)) :=
    isOpen_interior.preimage hcont
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => C ((⟨x, hxU⟩ : U), t)) ⁻¹' interior (range f) := by
    change C ((⟨x, hxU⟩ : U), 0) ∈ interior (range f)
    rw [hC0]
    exact hy
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have h2 : ε / 2 = 0 := hCr ((⟨x, hxU⟩ : U), ε / 2) (interior_subset (hball hmem))
  linarith

/-- The complement of a surface in `M` is dense in `M`. -/
theorem dense_compl_range_of_isSurfaceIn (h : f.IsSurfaceIn) : Dense (range f)ᶜ :=
  interior_eq_empty_iff_dense_compl.1 (interior_range_eq_empty_of_isSurfaceIn h)

/-- A 3-manifold with a non-separating surface is connected: it is the closure of the
complement of the surface. -/
theorem connectedSpace_of_isNonSeparatingSurface (h : f.IsNonSeparatingSurface) :
    ConnectedSpace M := by
  have h1 := h.2.closure
  rw [(dense_compl_range_of_isSurfaceIn h.1).closure_eq] at h1
  exact connectedSpace_iff_univ.2 h1

/-- A surface in a 3-manifold that is not connected separates it. -/
theorem not_isNonSeparatingSurface_of_not_connectedSpace (hM : ¬ ConnectedSpace M) :
    ¬ f.IsNonSeparatingSurface := fun h =>
  hM (connectedSpace_of_isNonSeparatingSurface h)

/-- A two-sided map from a nonempty, compact, orientable surface that meets the boundary of `M`
exactly in its own boundary is a surface in `M`. -/
theorem isSurfaceIn_of_isTwoSided [Nonempty F] [CompactSpace F]
    (ho : IsOrientableB (𝓡∂ 2) F) (h : f.IsTwoSided)
    (hb : f ⁻¹' (𝓡∂ 3).boundary M = (𝓡∂ 2).boundary F) : f.IsSurfaceIn :=
  ⟨inferInstance, inferInstance, ho, h.1, exists_bicollar_of_isTwoSided h, hb⟩

end General

/-! ### The fibres of `S¹ × D` -/

section Slice

variable {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]

/-- The fibre of `S¹ × D` over a point of the circle is two-sided: its bicollar fills the
complement of the opposite fibre. -/
theorem isTwoSided_slice (w : Circle) : (CircleProd.slice (D := D) w).IsTwoSided :=
  ⟨CircleProd.isClosedEmbedding_slice w,
    ⟨⟨CircleProd.collar w, CircleProd.isOpenEmbedding_collar w, CircleProd.collar_zero w⟩⟩⟩

/-- The fibre of `S¹ × D` over a point of the circle is a surface in `S¹ × D` when `D` is
nonempty, compact and orientable. -/
theorem isSurfaceIn_slice [IsManifold (𝓡∂ 2) 1 D] [T2Space D] [SecondCountableTopology D]
    [Nonempty D] [CompactSpace D] (hD : IsOrientableB (𝓡∂ 2) D) (w : Circle) :
    (CircleProd.slice (D := D) w).IsSurfaceIn :=
  isSurfaceIn_of_isTwoSided hD (isTwoSided_slice w) (CircleProd.preimage_boundary_slice w)

/-- One fibre of `S¹ × D` does not separate it when `D` is connected: the rest is an open
interval times `D`. -/
theorem isNonSeparatingSurface_slice [IsManifold (𝓡∂ 2) 1 D] [T2Space D]
    [SecondCountableTopology D] [ConnectedSpace D] [CompactSpace D]
    (hD : IsOrientableB (𝓡∂ 2) D) (w : Circle) :
    (CircleProd.slice (D := D) w).IsNonSeparatingSurface :=
  ⟨isSurfaceIn_slice hD w, CircleProd.isConnected_compl_range_slice w⟩

/-- Two fibres of `S¹ × D`, as a map from the disjoint union of two copies of `D`. -/
def slicePair (w w' : Circle) : C(D ⊕ D, CircleProd D) :=
  ⟨Sum.elim (CircleProd.slice w) (CircleProd.slice w'),
    (CircleProd.slice w).continuous.sumElim (CircleProd.slice w').continuous⟩

theorem range_slicePair (w w' : Circle) :
    range (slicePair (D := D) w w') =
      range (CircleProd.slice (D := D) w) ∪ range (CircleProd.slice (D := D) w') :=
  Set.Sum.elim_range _ _

/-- The two fibres meet the boundary of `S¹ × D` exactly in the boundary of `D ⊕ D`. -/
theorem preimage_boundary_slicePair [IsManifold (𝓡∂ 2) 1 D] (w w' : Circle) :
    slicePair (D := D) w w' ⁻¹' (𝓡∂ 3).boundary (CircleProd D) = (𝓡∂ 2).boundary (D ⊕ D) := by
  rw [ModelWithCorners.boundary_disjointUnion]
  ext x
  cases x with
  | inl a =>
    have h : slicePair (D := D) w w' (Sum.inl a) ∈ (𝓡∂ 3).boundary (CircleProd D) ↔
        a ∈ (𝓡∂ 2).boundary D := by
      rw [← CircleProd.preimage_boundary_slice w]
      rfl
    simp [h]
  | inr a =>
    have h : slicePair (D := D) w w' (Sum.inr a) ∈ (𝓡∂ 3).boundary (CircleProd D) ↔
        a ∈ (𝓡∂ 2).boundary D := by
      rw [← CircleProd.preimage_boundary_slice w']
      rfl
    simp [h]

/-- An open embedding of `D × ℝ`, carried to the image of `D` under an open embedding `ι`. -/
theorem exists_isOpenEmbedding_range_prod {D X M : Type*} [TopologicalSpace D]
    [TopologicalSpace X] [TopologicalSpace M] {ι : D → X} (hι : IsOpenEmbedding ι)
    (g : C(D × ℝ, M)) (hg : IsOpenEmbedding g) :
    ∃ C : C(range ι × ℝ, M), IsOpenEmbedding C ∧
      ∀ (a : D) (t : ℝ), C (⟨ι a, mem_range_self a⟩, t) = g (a, t) := by
  let e : range ι × ℝ ≃ₜ D × ℝ := hι.isEmbedding.toHomeomorph.symm.prodCongr (Homeomorph.refl ℝ)
  refine ⟨g.comp ⟨e, e.continuous⟩, hg.comp e.isOpenEmbedding, fun a t => ?_⟩
  have h : hι.isEmbedding.toHomeomorph.symm ⟨ι a, mem_range_self a⟩ = a :=
    hι.isEmbedding.toHomeomorph.symm_apply_apply a
  change g (hι.isEmbedding.toHomeomorph.symm ⟨ι a, mem_range_self a⟩, t) = g (a, t)
  rw [h]

/-- The two fibres have a local bicollar at every point when the bicollar of each fibre meets
the other fibre at most at the level `0`. -/
theorem exists_bicollar_slicePair {w w' : Circle}
    (h : ∀ q : D × ℝ, CircleProd.collar w q ∈ range (CircleProd.slice (D := D) w') → q.2 = 0)
    (h' : ∀ q : D × ℝ, CircleProd.collar w' q ∈ range (CircleProd.slice (D := D) w) → q.2 = 0)
    (x : D ⊕ D) :
    ∃ U : Set (D ⊕ D), IsOpen U ∧ x ∈ U ∧
      ∃ C : C(U × ℝ, CircleProd D), IsOpenEmbedding C ∧ (∀ y : U, C (y, 0) = slicePair w w' y) ∧
        ∀ p : U × ℝ, C p ∈ range (slicePair (D := D) w w') → p.2 = 0 := by
  cases x with
  | inl a =>
    obtain ⟨C, hC, hCg⟩ := exists_isOpenEmbedding_range_prod (IsOpenEmbedding.inl (Y := D))
      (CircleProd.collar (D := D) w) (CircleProd.isOpenEmbedding_collar w)
    refine ⟨range Sum.inl, isOpen_range_inl, mem_range_self a, C, hC, ?_, ?_⟩
    · rintro ⟨_, b, rfl⟩
      rw [hCg]
      exact CircleProd.collar_zero w b
    · rintro ⟨⟨_, b, rfl⟩, t⟩ hp
      rw [hCg, range_slicePair] at hp
      rcases hp with hp | hp
      · exact CircleProd.eq_zero_of_collar_mem_range_slice (q := (b, t)) hp
      · exact h (b, t) hp
  | inr a =>
    obtain ⟨C, hC, hCg⟩ := exists_isOpenEmbedding_range_prod (IsOpenEmbedding.inr (X := D))
      (CircleProd.collar (D := D) w') (CircleProd.isOpenEmbedding_collar w')
    refine ⟨range Sum.inr, isOpen_range_inr, mem_range_self a, C, hC, ?_, ?_⟩
    · rintro ⟨_, b, rfl⟩
      rw [hCg]
      exact CircleProd.collar_zero w' b
    · rintro ⟨⟨_, b, rfl⟩, t⟩ hp
      rw [hCg, range_slicePair] at hp
      rcases hp with hp | hp
      · exact h' (b, t) hp
      · exact CircleProd.eq_zero_of_collar_mem_range_slice (q := (b, t)) hp

/-- A point of the circle is different from its opposite. -/
theorem circle_ne_neg (w : Circle) : w ≠ -w := by
  intro h
  have h1 : (w : ℂ) = -(w : ℂ) := by
    conv_lhs => rw [h]
    simp
  have h2 : (w : ℂ) = 0 := by linear_combination h1 / 2
  exact Circle.coe_ne_zero w h2

/-- Two opposite fibres of `S¹ × D` form a surface in `S¹ × D`, which is not connected. -/
theorem isSurfaceIn_slicePair_neg [IsManifold (𝓡∂ 2) 1 D] [T2Space D]
    [SecondCountableTopology D] [Nonempty D] [CompactSpace D] (hD : IsOrientableB (𝓡∂ 2) D)
    (w : Circle) : (slicePair (D := D) w (-w)).IsSurfaceIn := by
  obtain ⟨o⟩ := hD
  refine ⟨inferInstance, inferInstance, ⟨o.sum o⟩, ?_, ?_, preimage_boundary_slicePair w (-w)⟩
  · refine (slicePair (D := D) w (-w)).continuous.isClosedEmbedding ?_
    have hne : ∀ a b : D, CircleProd.slice (D := D) w a ≠ CircleProd.slice (D := D) (-w) b :=
      fun a b hab => circle_ne_neg w (congrArg CircleProd.angle hab)
    intro x y hxy
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl ((CircleProd.isClosedEmbedding_slice w).injective hxy)
      | inr b => exact absurd hxy (hne a b)
    | inr a =>
      cases y with
      | inl b => exact absurd hxy.symm (hne b a)
      | inr b => exact congrArg Sum.inr ((CircleProd.isClosedEmbedding_slice (-w)).injective hxy)
  · refine exists_bicollar_slicePair (fun q hq => ?_) fun q hq => ?_
    · exact absurd hq (CircleProd.collar_notMem_range_slice_neg w q)
    · have := CircleProd.collar_notMem_range_slice_neg (D := D) (-w) q
      rw [neg_neg] at this
      exact absurd hq this

/-- Two opposite fibres of `S¹ × D` separate it: the rest consists of two open intervals times
`D`. -/
theorem not_isNonSeparatingSurface_slicePair_neg [IsManifold (𝓡∂ 2) 1 D] [T2Space D]
    [SecondCountableTopology D] [Nonempty D] (w : Circle) :
    ¬ (slicePair (D := D) w (-w)).IsNonSeparatingSurface := by
  intro h
  have h2 := h.2.isPreconnected
  rw [range_slicePair] at h2
  exact CircleProd.not_isPreconnected_compl_range_slice_union w h2

/-- A fibre of `S¹ × D` covered twice is not a surface in `S¹ × D`: the map is not injective. -/
theorem not_isSurfaceIn_slicePair_self [IsManifold (𝓡∂ 2) 1 D] [T2Space D]
    [SecondCountableTopology D] [Nonempty D] (w : Circle) :
    ¬ (slicePair (D := D) w w).IsSurfaceIn := by
  intro h
  obtain ⟨a⟩ := ‹Nonempty D›
  exact Sum.inl_ne_inr (h.isClosedEmbedding.injective
    (show slicePair (D := D) w w (Sum.inl a) = slicePair (D := D) w w (Sum.inr a) from rfl))

end Slice

/-! ### Examples -/

section Examples

/-- The meridian disc `{1} × D²` of the solid torus `S¹ × D²` is a non-separating surface. -/
theorem isNonSeparatingSurface_meridianDisc :
    (CircleProd.slice (D := ClosedBall 2) 1 :
      C(ClosedBall 2, SolidTorus)).IsNonSeparatingSurface :=
  isNonSeparatingSurface_slice ClosedBall.isOrientable 1

/-- The meridian disc of the solid torus meets the boundary torus. -/
theorem range_meridianDisc_inter_boundary_nonempty :
    (range (CircleProd.slice (D := ClosedBall 2) 1) ∩ (𝓡∂ 3).boundary SolidTorus).Nonempty := by
  have hv : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp
  let a : ClosedBall 2 := ⟨_, hv⟩
  refine ⟨CircleProd.slice (D := ClosedBall 2) 1 a, mem_range_self _, ?_⟩
  refine (mem_boundary_iff_of_isSurfaceIn isNonSeparatingSurface_meridianDisc.1 a).2 ?_
  rw [ClosedBall.boundary_eq]
  change ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1
  simp

/-- The torus fibre `{1} × T²` of the 3-torus `S¹ × T²` is a non-separating surface without
boundary. -/
theorem isNonSeparatingSurface_torusFibre :
    (CircleProd.slice (D := TorusOverHalfSpace) 1 :
      C(TorusOverHalfSpace, ThreeTorus)).IsNonSeparatingSurface :=
  isNonSeparatingSurface_slice TorusOverHalfSpace.isOrientable 1

/-- The annulus fibre `{1} × S¹ × [0, 1]` of the thickened torus is a non-separating surface. -/
theorem isNonSeparatingSurface_annulusFibre :
    (CircleProd.slice (D := Surface.CutExamples.Annulus) 1 :
      C(Surface.CutExamples.Annulus, TorusIcc)).IsNonSeparatingSurface :=
  isNonSeparatingSurface_slice ⟨TorusIcc.annulusOrientation⟩ 1

/-- Two opposite meridian discs of the solid torus form a surface in it. -/
theorem isSurfaceIn_meridianDiscPair : (slicePair (D := ClosedBall 2) 1 (-1)).IsSurfaceIn :=
  isSurfaceIn_slicePair_neg ClosedBall.isOrientable 1

/-- Two opposite meridian discs separate the solid torus. -/
theorem not_isNonSeparatingSurface_meridianDiscPair :
    ¬ (slicePair (D := ClosedBall 2) 1 (-1)).IsNonSeparatingSurface :=
  not_isNonSeparatingSurface_slicePair_neg 1

/-- The torus at the middle level of the thickened torus `T² × [0, 1]`, as a map from the torus
charted over the half-plane. -/
def midTorus : C(TorusOverHalfSpace, TorusIcc) :=
  (TorusIcc.torus TorusIcc.midLevel).comp
    ⟨TorusOverHalfSpace.ofProd.symm, TorusOverHalfSpace.ofProd.symm.continuous⟩

theorem range_midTorus : range midTorus = range (TorusIcc.torus TorusIcc.midLevel) :=
  TorusOverHalfSpace.ofProd.symm.surjective.range_comp _

/-- The torus at the middle level is a connected surface in the thickened torus. -/
theorem isSurfaceIn_midTorus : midTorus.IsSurfaceIn := by
  let e : TorusOverHalfSpace × ℝ ≃ₜ (Circle × Circle) × ℝ :=
    TorusOverHalfSpace.ofProd.symm.toHomeomorph.prodCongr (Homeomorph.refl ℝ)
  refine isSurfaceIn_of_isTwoSided TorusOverHalfSpace.isOrientable
    ⟨(TorusIcc.isClosedEmbedding_torus _).comp
      TorusOverHalfSpace.ofProd.symm.toHomeomorph.isClosedEmbedding,
      ⟨⟨TorusIcc.midCollar.comp ⟨e, e.continuous⟩,
        TorusIcc.isOpenEmbedding_midCollar.comp e.isOpenEmbedding,
        fun x => TorusIcc.midCollar_zero _⟩⟩⟩ ?_
  rw [TorusOverHalfSpace.boundary_eq_empty, eq_empty_iff_forall_notMem]
  exact fun x => TorusIcc.torus_midLevel_notMem_boundary _

theorem isConnected_range_midTorus : IsConnected (range midTorus) :=
  isConnected_range midTorus.continuous

/-- The torus at the middle level separates the thickened torus. -/
theorem not_isNonSeparatingSurface_midTorus : ¬ midTorus.IsNonSeparatingSurface := by
  intro h
  have h2 := h.2.isPreconnected
  rw [range_midTorus] at h2
  exact TorusIcc.not_isPreconnected_compl_range_torus_midLevel h2

/-- The plane `ℝ²`, charted over the half-plane: a surface without boundary that is not
compact. -/
abbrev Plane : Type := OverHalfSpace 2 (EuclideanSpace ℝ (Fin 2))

theorem not_compactSpace_plane : ¬ CompactSpace Plane := by
  intro h
  have : CompactSpace (EuclideanSpace ℝ (Fin 2)) :=
    (OverHalfSpace.diffeomorph 2 (EuclideanSpace ℝ (Fin 2)) ∞).toHomeomorph.symm.compactSpace
  exact not_compactSpace_iff.2 inferInstance this

theorem isOrientable_plane : IsOrientableB (𝓡∂ 2) Plane :=
  ⟨OverHalfSpace.orientation 2 (Orientation.euclidean 2)⟩

/-- The plane fibre of `S¹ × ℝ²` is not a surface in the sense of the definition: it is not
compact. -/
theorem not_isSurfaceIn_planeFibre : ¬ (CircleProd.slice (D := Plane) 1).IsSurfaceIn := fun h =>
  not_compactSpace_plane h.compactSpace

/-- The Klein bottle fibre of `S¹ × K` is not a surface in the sense of the definition: it is
not orientable. -/
theorem not_isSurfaceIn_kleinBottleFibre :
    ¬ (CircleProd.slice (D := KleinBottle) 1).IsSurfaceIn := fun h =>
  KleinBottle.not_isOrientable h.isOrientable

/-- The boundary torus of the solid torus, as a map from the torus charted over the
half-plane. -/
def boundaryTorus : C(TorusOverHalfSpace, SolidTorus) :=
  SolidTorus.boundaryTorus.comp
    ⟨TorusOverHalfSpace.ofProd.symm, TorusOverHalfSpace.ofProd.symm.continuous⟩

/-- The boundary torus is a closed embedding of a nonempty, compact, orientable surface. -/
theorem isClosedEmbedding_boundaryTorus : IsClosedEmbedding boundaryTorus :=
  boundaryTorus.continuous.isClosedEmbedding
    (SolidTorus.isEmbedding_boundaryTorus.injective.comp TorusOverHalfSpace.ofProd.symm.injective)

/-- The boundary torus of the solid torus is not a surface in it: it is not properly embedded,
since it lies in the boundary and has no boundary of its own. -/
theorem not_isSurfaceIn_boundaryTorus : ¬ boundaryTorus.IsSurfaceIn := by
  intro h
  have h1 := disjoint_range_boundary_of_isSurfaceIn h TorusOverHalfSpace.boundary_eq_empty
  have hx : boundaryTorus (TorusOverHalfSpace.mk 1 1) ∈ (𝓡∂ 3).boundary SolidTorus := by
    rw [← SolidTorus.range_boundaryTorus]
    exact mem_range_self _
  exact Set.disjoint_left.1 h1 (mem_range_self _) hx

end Examples

/-! ### Existence statements

Each of the following statements names the properties of one of the examples above without
naming the example. -/

section Existence

/-- There is a non-separating surface that meets the boundary of the 3-manifold: the meridian
disc of the solid torus. -/
theorem exists_isNonSeparatingSurface_inter_boundary_nonempty :
    ∃ (F M : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F)
      (_ : IsManifold (𝓡∂ 2) 1 F) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : T2Space M)
      (_ : SecondCountableTopology M) (_ : IsManifold (𝓡∂ 3) 1 M) (f : C(F, M)),
      f.IsNonSeparatingSurface ∧ IsConnected (range f)ᶜ ∧
        (range f ∩ (𝓡∂ 3).boundary M).Nonempty :=
  ⟨ClosedBall 2, SolidTorus, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, CircleProd.slice 1,
    isNonSeparatingSurface_meridianDisc, isNonSeparatingSurface_meridianDisc.2,
    range_meridianDisc_inter_boundary_nonempty⟩

/-- There is a surface in a 3-manifold that separates it: two meridian discs of the solid
torus. -/
theorem exists_isSurfaceIn_not_isNonSeparatingSurface :
    ∃ (F M : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F)
      (_ : IsManifold (𝓡∂ 2) 1 F) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : T2Space M)
      (_ : SecondCountableTopology M) (_ : IsManifold (𝓡∂ 3) 1 M) (f : C(F, M)),
      f.IsSurfaceIn ∧ ¬ f.IsNonSeparatingSurface :=
  ⟨ClosedBall 2 ⊕ ClosedBall 2, SolidTorus, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, slicePair 1 (-1),
    isSurfaceIn_meridianDiscPair, not_isNonSeparatingSurface_meridianDiscPair⟩

/-- There is a connected surface in a 3-manifold that separates it: the torus at the middle
level of the thickened torus. -/
theorem exists_isSurfaceIn_isConnected_range_not_isNonSeparatingSurface :
    ∃ (F M : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F)
      (_ : IsManifold (𝓡∂ 2) 1 F) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : T2Space M)
      (_ : SecondCountableTopology M) (_ : IsManifold (𝓡∂ 3) 1 M) (f : C(F, M)),
      f.IsSurfaceIn ∧ IsConnected (range f) ∧ ¬ f.IsNonSeparatingSurface :=
  ⟨TorusOverHalfSpace, TorusIcc, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, midTorus, isSurfaceIn_midTorus,
    isConnected_range_midTorus, not_isNonSeparatingSurface_midTorus⟩

/-- The surface is asked to be nonempty: the empty surface in the 3-torus has every other
property of a non-separating surface. -/
theorem exists_isEmpty_not_isNonSeparatingSurface :
    ∃ (F M : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F)
      (_ : IsManifold (𝓡∂ 2) 1 F) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : T2Space M)
      (_ : SecondCountableTopology M) (_ : IsManifold (𝓡∂ 3) 1 M) (f : C(F, M)),
      IsEmpty F ∧ CompactSpace F ∧ IsOrientableB (𝓡∂ 2) F ∧ IsClosedEmbedding f ∧
        (∀ x : F, ∃ U : Set F, IsOpen U ∧ x ∈ U ∧ ∃ C : C(U × ℝ, M), IsOpenEmbedding C ∧
          (∀ y : U, C (y, 0) = f y) ∧ ∀ p : U × ℝ, C p ∈ range f → p.2 = 0) ∧
        f ⁻¹' (𝓡∂ 3).boundary M = (𝓡∂ 2).boundary F ∧ IsConnected (range f)ᶜ ∧
        ¬ f.IsSurfaceIn ∧ ¬ f.IsNonSeparatingSurface := by
  let _ : ChartedSpace (EuclideanHalfSpace 2) Empty := ChartedSpace.empty _ _
  have : IsManifold (𝓡∂ 2) 1 Empty :=
    isManifold_of_contDiffOn _ _ _ fun e _ he => absurd he (Set.notMem_empty e)
  let f : C(Empty, ThreeTorus) := ⟨Empty.elim, continuous_of_discreteTopology⟩
  have hf : ¬ f.IsSurfaceIn := fun h => IsEmpty.false h.nonempty.some
  refine ⟨Empty, ThreeTorus, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, f, inferInstance, inferInstance,
    ⟨Orientation.ofIsEmpty⟩, f.continuous.isClosedEmbedding fun x => x.elim, fun x => x.elim,
    Subsingleton.elim _ _, ?_, hf, fun h => hf h.1⟩
  rw [range_eq_empty, compl_empty]
  exact isConnected_univ

/-- Compactness is needed: the plane fibre of `S¹ × ℝ²` has every other property of a
non-separating surface. -/
theorem exists_not_compactSpace_not_isNonSeparatingSurface :
    ∃ (F M : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F)
      (_ : IsManifold (𝓡∂ 2) 1 F) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : T2Space M)
      (_ : SecondCountableTopology M) (_ : IsManifold (𝓡∂ 3) 1 M) (f : C(F, M)),
      Nonempty F ∧ IsOrientableB (𝓡∂ 2) F ∧ IsClosedEmbedding f ∧
        (∀ x : F, ∃ U : Set F, IsOpen U ∧ x ∈ U ∧ ∃ C : C(U × ℝ, M), IsOpenEmbedding C ∧
          (∀ y : U, C (y, 0) = f y) ∧ ∀ p : U × ℝ, C p ∈ range f → p.2 = 0) ∧
        f ⁻¹' (𝓡∂ 3).boundary M = (𝓡∂ 2).boundary F ∧ IsConnected (range f)ᶜ ∧
        ¬ f.IsSurfaceIn ∧ ¬ f.IsNonSeparatingSurface :=
  ⟨Plane, CircleProd Plane, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    CircleProd.slice 1, inferInstance, isOrientable_plane,
    CircleProd.isClosedEmbedding_slice 1, exists_bicollar_of_isTwoSided (isTwoSided_slice 1),
    CircleProd.preimage_boundary_slice 1, CircleProd.isConnected_compl_range_slice 1,
    not_isSurfaceIn_planeFibre, fun h => not_isSurfaceIn_planeFibre h.1⟩

/-- Orientability is needed: the Klein bottle fibre of `S¹ × K` has every other property of a
non-separating surface. -/
theorem exists_not_isOrientable_not_isNonSeparatingSurface :
    ∃ (F M : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F)
      (_ : IsManifold (𝓡∂ 2) 1 F) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : T2Space M)
      (_ : SecondCountableTopology M) (_ : IsManifold (𝓡∂ 3) 1 M) (f : C(F, M)),
      Nonempty F ∧ CompactSpace F ∧ IsClosedEmbedding f ∧
        (∀ x : F, ∃ U : Set F, IsOpen U ∧ x ∈ U ∧ ∃ C : C(U × ℝ, M), IsOpenEmbedding C ∧
          (∀ y : U, C (y, 0) = f y) ∧ ∀ p : U × ℝ, C p ∈ range f → p.2 = 0) ∧
        f ⁻¹' (𝓡∂ 3).boundary M = (𝓡∂ 2).boundary F ∧ IsConnected (range f)ᶜ ∧
        ¬ f.IsSurfaceIn ∧ ¬ f.IsNonSeparatingSurface :=
  ⟨KleinBottle, CircleProd KleinBottle, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    CircleProd.slice 1, inferInstance, inferInstance,
    CircleProd.isClosedEmbedding_slice 1, exists_bicollar_of_isTwoSided (isTwoSided_slice 1),
    CircleProd.preimage_boundary_slice 1, CircleProd.isConnected_compl_range_slice 1,
    not_isSurfaceIn_kleinBottleFibre, fun h => not_isSurfaceIn_kleinBottleFibre h.1⟩

/-- Injectivity is needed: the meridian disc of the solid torus covered twice has every other
property of a non-separating surface. -/
theorem exists_not_injective_not_isNonSeparatingSurface :
    ∃ (F M : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F)
      (_ : IsManifold (𝓡∂ 2) 1 F) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : T2Space M)
      (_ : SecondCountableTopology M) (_ : IsManifold (𝓡∂ 3) 1 M) (f : C(F, M)),
      Nonempty F ∧ CompactSpace F ∧ IsOrientableB (𝓡∂ 2) F ∧
        (∀ x : F, ∃ U : Set F, IsOpen U ∧ x ∈ U ∧ ∃ C : C(U × ℝ, M), IsOpenEmbedding C ∧
          (∀ y : U, C (y, 0) = f y) ∧ ∀ p : U × ℝ, C p ∈ range f → p.2 = 0) ∧
        f ⁻¹' (𝓡∂ 3).boundary M = (𝓡∂ 2).boundary F ∧ IsConnected (range f)ᶜ ∧
        ¬ f.IsSurfaceIn ∧ ¬ f.IsNonSeparatingSurface := by
  obtain ⟨o⟩ := ClosedBall.isOrientable (n := 2)
  refine ⟨ClosedBall 2 ⊕ ClosedBall 2, SolidTorus, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, slicePair 1 1,
    inferInstance, inferInstance, ⟨o.sum o⟩,
    exists_bicollar_slicePair (fun q hq => CircleProd.eq_zero_of_collar_mem_range_slice hq)
      (fun q hq => CircleProd.eq_zero_of_collar_mem_range_slice hq),
    preimage_boundary_slicePair 1 1, ?_, not_isSurfaceIn_slicePair_self 1,
    fun h => not_isSurfaceIn_slicePair_self 1 h.1⟩
  rw [range_slicePair, union_self]
  exact CircleProd.isConnected_compl_range_slice 1

end Existence

end

end NonSeparatingSurfaceSanity
