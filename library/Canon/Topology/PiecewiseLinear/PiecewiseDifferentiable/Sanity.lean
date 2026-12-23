import Canon.Topology.PiecewiseLinear.PiecewiseDifferentiable
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul

open Set Filter Topology Geometry
open scoped Manifold ContDiff

noncomputable section

namespace PiecewiseDifferentiableSanity

/-- Euclidean 3-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The vertex set `{0, e₀, e₁, e₂}`. -/
def vertexSet : Set E3 :=
  {0} ∪ (fun v => v +ᵥ (0 : E3)) '' range (EuclideanSpace.basisFun (Fin 3) ℝ)

/-- The vertices `{0, e₀, e₁, e₂}` are affinely independent. -/
theorem affineIndependent_vertexSet :
    AffineIndependent ℝ (fun p => p : vertexSet → E3) := by
  have hli := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent.linearIndepOn_id
  have hne : ∀ v ∈ range (EuclideanSpace.basisFun (Fin 3) ℝ), v ≠ (0 : E3) := by
    rintro _ ⟨i, rfl⟩
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ne_zero i
  exact (linearIndependent_set_iff_affineIndependent_vadd_union_singleton ℝ hne 0).1 hli

/-- The vertex set is finite. -/
theorem finite_vertexSet : vertexSet.Finite :=
  (finite_singleton _).union ((finite_range _).image _)

/-- The top face, all four vertices. -/
def topFace : Finset E3 := finite_vertexSet.toFinset

/-- The top face has the vertex set as its points. -/
theorem coe_topFace : (topFace : Set E3) = vertexSet := finite_vertexSet.coe_toFinset

/-- The top face is affinely independent. -/
theorem affineIndependent_topFace : AffineIndependent ℝ ((↑) : topFace → E3) :=
  affineIndependent_vertexSet.mono coe_topFace.le

/-- The closed 3-simplex `conv {0, e₀, e₁, e₂}` with all its faces. -/
def tetrahedron : SimplicialComplex ℝ E3 :=
  SimplicialComplex.ofErase {s | s ⊆ topFace}
    (fun _ hs => affineIndependent_topFace.mono (Finset.coe_subset.2 hs))
    (fun _ _ hts hs => Finset.Subset.trans hts hs)
    (fun _ hs _ ht => (affineIndependent_topFace.convexHull_inter hs ht).ge)

/-- The faces of the tetrahedron are the nonempty subsets of the vertex set. -/
theorem mem_faces_iff {s : Finset E3} :
    s ∈ tetrahedron.faces ↔ (s : Set E3) ⊆ vertexSet ∧ s ≠ ∅ := by
  rw [← coe_topFace, Finset.coe_subset]
  exact Iff.rfl

/-- `0` is a vertex. -/
theorem zero_mem_vertexSet : (0 : E3) ∈ vertexSet := Or.inl rfl

/-- `e₀` is a vertex. -/
theorem single_mem_vertexSet : EuclideanSpace.single 0 1 ∈ vertexSet :=
  Or.inr ⟨_, ⟨0, rfl⟩, by simp [EuclideanSpace.basisFun_apply]⟩

/-- The top face is a face of the tetrahedron. -/
theorem topFace_mem : topFace ∈ tetrahedron.faces := by
  refine mem_faces_iff.2 ⟨by simp [topFace], ?_⟩
  intro h
  have : (0 : E3) ∈ topFace := by simp [topFace, vertexSet]
  rw [h] at this
  simp at this

/-- Every vertex has `x₀ ≥ 0`. -/
theorem nonneg_of_mem_vertexSet {x : E3} (hx : x ∈ vertexSet) : 0 ≤ x 0 := by
  rcases hx with rfl | ⟨_, ⟨i, rfl⟩, rfl⟩
  · simp
  · simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]
    split_ifs <;> norm_num

/-- Every point of the tetrahedron has `x₀ ≥ 0`. -/
theorem nonneg_of_mem_space {x : E3} (hx : x ∈ tetrahedron.space) : 0 ≤ x 0 := by
  rw [SimplicialComplex.mem_space_iff] at hx
  obtain ⟨s, hs, hx⟩ := hx
  have hconv : Convex ℝ {y : E3 | 0 ≤ y 0} :=
    convex_halfSpace_ge (f := fun y : E3 => y 0) (by constructor <;> intros <;> simp) 0
  exact convexHull_min (fun y hy => nonneg_of_mem_vertexSet ((mem_faces_iff.1 hs).1 hy)) hconv hx

/-- The inclusion of the tetrahedron into the model half-space. -/
def incl : tetrahedron.space → EuclideanHalfSpace 3 := fun x => ⟨x, nonneg_of_mem_space x.2⟩

/-- The segment `[0, e₀]` lies in the top simplex. -/
theorem smul_single_mem_convexHull {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ convexHull ℝ (topFace : Set E3) := by
  have hseg : segment ℝ (0 : E3) (EuclideanSpace.single 0 1) ⊆ convexHull ℝ (topFace : Set E3) :=
    (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (by rw [coe_topFace]; exact zero_mem_vertexSet))
      (subset_convexHull ℝ _ (by rw [coe_topFace]; exact single_mem_vertexSet))
  exact hseg ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, by simp⟩

/-- A function `h ≥ 0` near `0` with `h 0 = 0` and `h (t • e) = t` for small `t ≥ 0` is not
differentiable at `0`. -/
theorem not_differentiableAt_of_nonneg_of_ray {h : E3 → ℝ} (e : E3)
    (hpos : ∀ᶠ y in 𝓝 (0 : E3), 0 ≤ h y) (h0 : h 0 = 0)
    (hray : ∀ᶠ t in 𝓝[Ici (0 : ℝ)] 0, h (t • e) = t) : ¬ DifferentiableAt ℝ h 0 := by
  intro hd
  have hmin : IsLocalMin h 0 := hpos.mono fun y hy => by rw [h0]; exact hy
  have hD := hd.hasFDerivAt
  rw [hmin.fderiv_eq_zero] at hD
  replace hD : HasFDerivAt h (0 : E3 →L[ℝ] ℝ) ((0 : ℝ) • e) := by simpa using hD
  have hc : HasDerivAt (fun t : ℝ => t • e) e 0 := by
    convert ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e).hasFDerivAt
      (x := (0 : ℝ))).hasDerivAt using 1
    · funext t; simp
    · simp
  have h1 : HasDerivWithinAt (fun t : ℝ => h (t • e)) 0 (Ici 0) 0 := by
    have := (hD.comp_hasDerivAt (0 : ℝ) (by simpa using hc)).hasDerivWithinAt (s := Ici 0)
    exact this
  have h2 : HasDerivWithinAt (fun t : ℝ => h (t • e)) 1 (Ici 0) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Ici 0)).congr_of_eventuallyEq hray (by simpa using h0)
  have := (uniqueDiffOn_Ici (0 : ℝ) 0 (Set.mem_Ici.2 le_rfl)).eq_deriv _ h1 h2
  norm_num at this

/-- A finite set containing `-1` and `1` has `[-1, 1]` in its convex hull. -/
theorem Icc_subset_convexHull_of_mem {s : Finset ℝ} (hm : (-1 : ℝ) ∈ s) (hp : (1 : ℝ) ∈ s) :
    Icc (-1 : ℝ) 1 ⊆ convexHull ℝ (s : Set ℝ) := by
  rw [← segment_eq_Icc (by norm_num), ← convexHull_pair]
  exact convexHull_mono (by simp [insert_subset_iff, hm, hp])

/-- The pair `{-1, 1}` is affinely independent. -/
theorem affineIndependent_pair :
    AffineIndependent ℝ ((↑) : ({-1, 1} : Finset ℝ) → ℝ) :=
  (affineIndependent_of_ne (k := ℝ) (show (-1 : ℝ) ≠ 1 by norm_num)).range.mono fun y hy => by
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

/-- The map `y ↦ y + y|y|` has derivative `1 + 2|x|` at every `x`. -/
theorem hasDerivAt_add_mul_abs (x : ℝ) :
    HasDerivAt (fun y : ℝ => y + y * |y|) (1 + 2 * |x|) x := by
  have hm : HasDerivAt (fun y : ℝ => y * |y|) (2 * |x|) x := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have h := (HasDerivAt.mul (hasDerivAt_id' x) (hasDerivAt_id' x)).neg
      have h' := h.congr_of_eventuallyEq (f₁ := fun y : ℝ => y * |y|) (by
        filter_upwards [Iio_mem_nhds hx] with y hy
        simp [abs_of_neg (show y < 0 from hy)])
      exact h'.congr_deriv (by rw [abs_of_neg hx]; ring)
    · rw [hasDerivAt_iff_isLittleO_nhds_zero]
      refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      simp only [zero_add, abs_zero, mul_zero, smul_zero, sub_zero, norm_mul, Real.norm_eq_abs,
        abs_abs]
      exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
    · have h := HasDerivAt.mul (hasDerivAt_id' x) (hasDerivAt_id' x)
      have h' := h.congr_of_eventuallyEq (f₁ := fun y : ℝ => y * |y|) (by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        simp [abs_of_pos (show 0 < y from hy)])
      exact h'.congr_deriv (by rw [abs_of_pos hx]; ring)
  exact (hasDerivAt_id' x).add hm

/-- Any polyhedron in `x₀ ≥ 0`, included in the model half-space, is a piecewise smooth immersion
for `𝓡∂ 3`: the identity of `ℝ³` extends every chart expression. -/
theorem isPiecewiseSmoothImmersion_inclHalfSpace
    (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) (hK : ∀ x ∈ K.space, 0 ≤ x 0) :
    SimplicialComplex.IsPiecewiseSmoothImmersion (M := EuclideanHalfSpace 3) K (𝓡∂ 3)
      (fun x => ⟨x, hK x x.2⟩) := by
  intro s _ x _
  refine ⟨id, univ, univ_mem, contDiff_id.contDiffOn, fun y _ => ⟨?_, ?_⟩, ?_⟩
  · simp [chartAt_self_eq]
  · rw [extChartAt_self_apply]; rfl
  · intro v _ hv
    simpa using hv

/-- The 3-simplex `conv {0, e₀, e₁, e₂}` has a point on `∂ℍ³` and its inclusion is a piecewise
smooth immersion. -/
theorem exists_boundary_isPiecewiseSmoothImmersion :
    topFace ∈ tetrahedron.faces ∧ topFace.card = 4 ∧
      (∃ x : tetrahedron.space, incl x ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3)) ∧
      tetrahedron.IsPiecewiseSmoothImmersion (𝓡∂ 3) incl := by
  refine ⟨topFace_mem, ?_, ?_, isPiecewiseSmoothImmersion_inclHalfSpace _
    fun _ hx => nonneg_of_mem_space hx⟩
  · have hinj : Function.Injective fun i => EuclideanSpace.basisFun (Fin 3) ℝ i :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.injective
    have htop : topFace =
        insert 0 (Finset.univ.image fun i => EuclideanSpace.basisFun (Fin 3) ℝ i) := by
      apply Finset.coe_injective
      rw [coe_topFace]
      ext x
      simp [vertexSet]
    rw [htop, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hinj]
    · simp
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i h
      exact (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ne_zero i (by simpa using h)
  · have h0 : (0 : E3) ∈ tetrahedron.space :=
      (SimplicialComplex.mem_space_iff).2
        ⟨{0}, mem_faces_iff.2 ⟨by simp [vertexSet], by simp⟩, by simp⟩
    refine ⟨⟨0, h0⟩, ?_⟩
    show (𝓡∂ 3).IsBoundaryPoint _
    rw [ModelWithCorners.isBoundaryPoint_iff, extChartAt_self_apply,
      frontier_range_modelWithCornersEuclideanHalfSpace]
    simp [incl]

/-- A piecewise smooth immersion is the same as a piecewise differentiable map. -/
theorem isPiecewiseSmoothImmersion_iff_isPiecewiseDifferentiable {E' G H M : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ G H)
    (K : SimplicialComplex ℝ E') (φ : K.space → M) :
    K.IsPiecewiseSmoothImmersion I φ ↔ K.IsPiecewiseDifferentiable I φ :=
  Iff.rfl

/-- The smooth extensions have to be asked for in charts: near the tetrahedron no smooth map into
`ℍ³` itself extends the inclusion. It would have `x₀ ≥ 0` with a minimum at the vertex `0`, yet
`x₀` has slope `1` along the edge `[0, e₀]`. -/
theorem not_exists_contMDiffOn_tetrahedron :
    ¬ ∃ (f : E3 → EuclideanHalfSpace 3) (U : Set E3), IsOpen U ∧
      convexHull ℝ (topFace : Set E3) ⊆ U ∧ ContMDiffOn 𝓘(ℝ, E3) (𝓡∂ 3) ∞ f U ∧
      ∀ x : tetrahedron.space, (x : E3) ∈ convexHull ℝ (topFace : Set E3) → f x = incl x := by
  rintro ⟨f, U, hUo, hsU, hf, hagr⟩
  have h0σ : (0 : E3) ∈ convexHull ℝ (topFace : Set E3) :=
    subset_convexHull ℝ _ (by rw [coe_topFace]; exact zero_mem_vertexSet)
  have hU0 : U ∈ 𝓝 (0 : E3) := hUo.mem_nhds (hsU h0σ)
  have hfm : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (fun y => (𝓡∂ 3) (f y)) 0 :=
    ((𝓡∂ 3).contMDiff.contMDiffAt).comp _ (hf.contMDiffAt hU0)
  have hd : DifferentiableAt ℝ (fun y => (𝓡∂ 3) (f y)) 0 :=
    (contMDiffAt_iff_contDiffAt.1 hfm).differentiableAt (by simp)
  have hσ : ∀ y : tetrahedron.space, (y : E3) ∈ convexHull ℝ (topFace : Set E3) →
      ((𝓡∂ 3) (f y)) 0 = (y : E3) 0 := fun y hy => by
    rw [hagr y hy]; rfl
  refine not_differentiableAt_of_nonneg_of_ray (h := fun y => ((𝓡∂ 3) (f y)) 0)
    (EuclideanSpace.single 0 1) (Eventually.of_forall fun y => (f y).2) ?_ ?_
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt.comp (0 : E3) hd :)
  · have h0 : (0 : E3) ∈ tetrahedron.space :=
      (SimplicialComplex.mem_space_iff).2 ⟨topFace, topFace_mem, h0σ⟩
    simpa using hσ ⟨0, h0⟩ h0σ
  · filter_upwards [inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds one_pos)] with t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, le_of_lt ht.2⟩
    have hm := smul_single_mem_convexHull ht'
    have hsp : t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ tetrahedron.space :=
      (SimplicialComplex.mem_space_iff).2 ⟨topFace, topFace_mem, hm⟩
    simpa using hσ ⟨_, hsp⟩ hm

/-- A map that extends near every closed simplex to a smooth map into the manifold itself, with
derivative injective on the directions of the simplex, is a piecewise smooth immersion. -/
theorem isPiecewiseSmoothImmersion_of_contMDiffOn {E' G H M : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ G H}
    [IsManifold I ∞ M] (K : SimplicialComplex ℝ E') (φ : K.space → M)
    (h : ∀ s ∈ K.faces, ∃ (f : E' → M) (U : Set E'), IsOpen U ∧ convexHull ℝ (s : Set E') ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, E') I ∞ f U ∧
      (∀ x : K.space, (x : E') ∈ convexHull ℝ (s : Set E') → f x = φ x) ∧
      ∀ x ∈ convexHull ℝ (s : Set E'), ∀ v ∈ vectorSpan ℝ (s : Set E'),
        mfderiv 𝓘(ℝ, E') I f x v = 0 → v = 0) : K.IsPiecewiseSmoothImmersion I φ := by
  intro s hs x hx
  obtain ⟨f, U, hUo, hsU, hf, hagr, hinj⟩ := h s hs
  have hfx : f x = φ x := hagr x hx
  have hfa : ContMDiffAt 𝓘(ℝ, E') I ∞ f x := hf.contMDiffAt (hUo.mem_nhds (hsU hx))
  have hV : U ∩ f ⁻¹' (chartAt H (φ x)).source ∈ 𝓝 (x : E') :=
    inter_mem (hUo.mem_nhds (hsU hx)) (hfa.continuousAt.preimage_mem_nhds
      ((chartAt H (φ x)).open_source.mem_nhds (by rw [hfx]; exact mem_chart_source H (φ x))))
  refine ⟨extChartAt I (φ x) ∘ f, _, hV, ?_, ?_, ?_⟩
  · intro y hy
    have : ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, G) ∞ (extChartAt I (φ x) ∘ f) y :=
      (contMDiffAt_extChartAt' hy.2).comp y (hf.contMDiffAt (hUo.mem_nhds hy.1))
    exact (contMDiffAt_iff_contDiffAt.1 this).contDiffWithinAt
  · rintro y ⟨hyV, hyσ⟩
    have := hagr y hyσ
    refine ⟨?_, by simp [this]⟩
    rw [extChartAt_source, ← this]
    exact hyV.2
  · intro v hv h0
    refine hinj x hx v hv ?_
    rw [(hfa.mdifferentiableAt (by simp)).mfderiv]
    simp [writtenInExtChartAt, hfx]
    exact h0

/-- If near the midpoint of an edge `[-1, 1]` the map agrees with `ψ`, and `ψ` has zero derivative
at `0`, the map is not a piecewise smooth immersion. -/
theorem not_isPiecewiseSmoothImmersion_of_fderiv_zero (K : SimplicialComplex ℝ ℝ)
    (s : Finset ℝ) (hs : s ∈ K.faces) (hm : (-1 : ℝ) ∈ s) (hp : (1 : ℝ) ∈ s)
    (φ : K.space → ℝ) (ψ : ℝ → ℝ) (hφ : ∀ y : K.space, φ y = ψ y) (hψ : fderiv ℝ ψ 0 = 0) :
    ¬ K.IsPiecewiseSmoothImmersion 𝓘(ℝ, ℝ) φ := by
  intro h
  have hI := Icc_subset_convexHull_of_mem hm hp
  have hsp : ∀ y ∈ Icc (-1 : ℝ) 1, y ∈ K.space := fun y hy =>
    (SimplicialComplex.mem_space_iff).2 ⟨s, hs, hI hy⟩
  obtain ⟨g, U, hU, -, hag, hinj⟩ :=
    h s hs ⟨0, hsp 0 (by norm_num)⟩ (hI (by norm_num))
  have heq : g =ᶠ[𝓝 0] ψ := by
    filter_upwards [hU, Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with y hyU hyI
    have := (hag ⟨y, hsp y hyI⟩ ⟨hyU, hI hyI⟩).2
    simpa [extChartAt_model_space_eq_id, chartAt_self_eq, hφ] using this
  have h2 := hinj ((1 : ℝ) -ᵥ (-1 : ℝ)) (vsub_mem_vectorSpan ℝ hp hm)
    (by rw [heq.fderiv_eq, hψ]; rfl)
  norm_num at h2

/-- A map constant on the edge `[-1, 1]` is not a piecewise smooth immersion. -/
theorem not_isPiecewiseSmoothImmersion_const (K : SimplicialComplex ℝ ℝ) (s : Finset ℝ)
    (hs : s ∈ K.faces) (hm : (-1 : ℝ) ∈ s) (hp : (1 : ℝ) ∈ s) (φ : K.space → ℝ) (c : ℝ)
    (hφ : ∀ y, φ y = c) : ¬ K.IsPiecewiseSmoothImmersion 𝓘(ℝ, ℝ) φ :=
  not_isPiecewiseSmoothImmersion_of_fderiv_zero K s hs hm hp φ (fun _ => c) hφ (by simp)

/-- The kink `x ↦ |x|` on the edge `[-1, 1]` is not a piecewise smooth immersion. -/
theorem not_isPiecewiseSmoothImmersion_abs (K : SimplicialComplex ℝ ℝ) (s : Finset ℝ)
    (hs : s ∈ K.faces) (hm : (-1 : ℝ) ∈ s) (hp : (1 : ℝ) ∈ s) (φ : K.space → ℝ)
    (hφ : ∀ y, φ y = |(y : ℝ)|) : ¬ K.IsPiecewiseSmoothImmersion 𝓘(ℝ, ℝ) φ :=
  not_isPiecewiseSmoothImmersion_of_fderiv_zero K s hs hm hp φ abs hφ
    (fderiv_zero_of_not_differentiableAt not_differentiableAt_abs_zero)

/-- The map `y ↦ y + y|y|` on the edge `[-1, 1]` is a `C¹` homeomorphism with nonzero derivative,
but it is not `C²` at `0`, so it is not a piecewise smooth immersion. -/
theorem not_isPiecewiseSmoothImmersion_add_mul_abs (K : SimplicialComplex ℝ ℝ) (s : Finset ℝ)
    (hs : s ∈ K.faces) (hm : (-1 : ℝ) ∈ s) (hp : (1 : ℝ) ∈ s) (φ : K.space → ℝ)
    (hφ : ∀ y, φ y = (y : ℝ) + y * |(y : ℝ)|) : ¬ K.IsPiecewiseSmoothImmersion 𝓘(ℝ, ℝ) φ := by
  intro h
  have hI := Icc_subset_convexHull_of_mem hm hp
  have hsp : ∀ y ∈ Icc (-1 : ℝ) 1, y ∈ K.space := fun y hy =>
    (SimplicialComplex.mem_space_iff).2 ⟨s, hs, hI hy⟩
  obtain ⟨g, U, hU, hg, hag, -⟩ := h s hs ⟨0, hsp 0 (by norm_num)⟩ (hI (by norm_num))
  have heq : g =ᶠ[𝓝 0] fun y : ℝ => y + y * |y| := by
    filter_upwards [hU, Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with y hyU hyI
    have := (hag ⟨y, hsp y hyI⟩ ⟨hyU, hI hyI⟩).2
    simpa [extChartAt_model_space_eq_id, chartAt_self_eq, hφ] using this
  have h2 : ContDiffAt ℝ 2 (fun y : ℝ => y + y * |y|) 0 :=
    ((hg.contDiffAt hU).of_le (WithTop.coe_le_coe.2 le_top)).congr_of_eventuallyEq heq.symm
  have h1 := ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
    (differentiableAt_const (1 : ℝ))
  have hd : (fun y : ℝ => fderiv ℝ (fun y : ℝ => y + y * |y|) y 1) = fun y => 1 + 2 * |y| :=
    funext fun y => (hasDerivAt_add_mul_abs y).deriv
  rw [hd] at h1
  refine not_differentiableAt_abs_zero
    (((h1.sub_const 1).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_))
  show |y| = 1 / 2 * ((1 + 2 * |y|) - 1)
  ring

/-- The complex `[-1, 1]` with its two vertices. -/
def segmentComplex : SimplicialComplex ℝ ℝ :=
  SimplicialComplex.ofErase {s | s ⊆ {-1, 1}}
    (fun _ hs => affineIndependent_pair.mono (Finset.coe_subset.2 hs))
    (fun _ _ hts hs => Finset.Subset.trans hts hs)
    (fun _ hs _ ht => (affineIndependent_pair.convexHull_inter hs ht).ge)

/-- The hypotheses of the negative rows are met: `[-1, 1]` is a face of `segmentComplex`. -/
theorem pair_mem_faces_segmentComplex : ({-1, 1} : Finset ℝ) ∈ segmentComplex.faces :=
  ⟨Finset.Subset.refl _, by simp⟩

/-- On a 0-dimensional complex (every face a single vertex) every map into a manifold charted
over `H` is a piecewise smooth immersion, for any model `I`: on a point the constant map is a
smooth extension, and the vector span of a point is `⊥`. -/
theorem isPiecewiseSmoothImmersion_of_zeroDim {E' G H M : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (K : SimplicialComplex ℝ E')
    (I : ModelWithCorners ℝ G H) (hK : ∀ s ∈ K.faces, s.card = 1) (φ : K.space → M) :
    K.IsPiecewiseSmoothImmersion I φ := by
  intro s hs x hx
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (hK s hs)
  simp only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hx
  refine ⟨fun _ => extChartAt I (φ x) (φ x), univ, univ_mem, contDiffOn_const,
    fun y hy => ?_, fun w hw _ => ?_⟩
  · have hy' : y = x := Subtype.ext (by
      simpa [Finset.coe_singleton, convexHull_singleton, hx] using hy.2)
    subst hy'
    exact ⟨mem_extChartAt_source (φ y), rfl⟩
  · simpa [vectorSpan_singleton] using hw

/-- Every map out of the empty complex is a piecewise smooth immersion. -/
theorem bot_isPiecewiseSmoothImmersion {E' G H M : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ G H)
    (φ : (⊥ : SimplicialComplex ℝ E').space → M) :
    (⊥ : SimplicialComplex ℝ E').IsPiecewiseSmoothImmersion I φ :=
  isPiecewiseSmoothImmersion_of_zeroDim ⊥ I
    (fun s hs => absurd hs (by simp [SimplicialComplex.faces_bot])) φ

/-- There is a complex whose only face is `{0}` in `ℝ`. -/
theorem exists_faces_eq_singleton_zero :
    ∃ K : SimplicialComplex ℝ ℝ, K.faces = {{0}} := by
  refine ⟨SimplicialComplex.ofErase {s | s ⊆ {0}}
    (fun s hs => by
      have : Subsingleton s := ⟨fun a b => Subtype.ext
        ((Finset.mem_singleton.1 (hs a.2)).trans (Finset.mem_singleton.1 (hs b.2)).symm)⟩
      exact affineIndependent_of_subsingleton ℝ _)
    (fun _ _ hts hs => Finset.Subset.trans hts hs)
    (fun _ hs _ ht => ?_), ?_⟩
  · rcases Finset.subset_singleton_iff.1 hs with rfl | rfl <;>
      rcases Finset.subset_singleton_iff.1 ht with rfl | rfl <;>
        simp only [Finset.coe_empty, convexHull_empty, Finset.coe_singleton, convexHull_singleton,
          mem_empty_iff_false, not_false_eq_true, inter_singleton_of_notMem, inter_self,
          inter_empty, Std.le_refl]
  · ext s
    simp only [SimplicialComplex.ofErase, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hs, hne⟩
      rcases Finset.subset_singleton_iff.1 hs with rfl | rfl
      exacts [absurd rfl hne, rfl]
    · rintro rfl
      simp only [Finset.subset_singleton_iff, mem_ofPred_eq, Finset.singleton_ne_empty, or_true,
        not_false_eq_true, and_self]

/-- The polyhedron of a complex whose only face is `{0}` is `{0}`. -/
theorem eq_zero_of_mem_space (K : SimplicialComplex ℝ ℝ) (hK : K.faces = {{0}}) {x : ℝ}
    (hx : x ∈ K.space) : x = 0 := by
  rw [SimplicialComplex.mem_space_iff, hK] at hx
  obtain ⟨s, hs, hx⟩ := hx
  rw [mem_singleton_iff] at hs
  subst hs
  simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using hx

/-- `0` lies in the polyhedron of a complex whose only face is `{0}`. -/
theorem zero_mem_space (K : SimplicialComplex ℝ ℝ) (hK : K.faces = {{0}}) :
    (0 : ℝ) ∈ K.space :=
  SimplicialComplex.mem_space_iff.2 ⟨{0}, by rw [hK]; rfl, by
    simp only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff]⟩

/-- The polyhedron of a complex whose only face is `{0}` is homeomorphic to the point
`ℝ⁰`. -/
theorem nonempty_homeomorph_of_faces_eq (K : SimplicialComplex ℝ ℝ) (hK : K.faces = {{0}}) :
    Nonempty (K.space ≃ₜ EuclideanSpace ℝ (Fin 0)) :=
  letI : Unique K.space :=
    { default := ⟨0, zero_mem_space K hK⟩
      uniq := fun x => Subtype.ext (eq_zero_of_mem_space K hK x.2) }
  ⟨Homeomorph.homeomorphOfUnique _ _⟩

/-- A complex whose only face is `{0}` is a combinatorial `0`-manifold: the link of its vertex
is empty. -/
theorem isCombinatorialManifold_zero_of_faces_eq [DecidableEq ℝ] (K : SimplicialComplex ℝ ℝ)
    (hK : K.faces = {{0}}) : K.IsCombinatorialManifold 0 := by
  refine ⟨by rw [hK]; exact finite_singleton _, fun v _ => ?_⟩
  show (K.link {v}).faces = ∅
  ext t
  simp only [SimplicialComplex.link, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro ht hdisj hu
  rw [hK, mem_singleton_iff] at ht hu
  subst ht
  have hv : v = 0 := by
    simpa only [Finset.subset_singleton_iff, Finset.singleton_ne_empty, Finset.singleton_inj,
      false_or] using Finset.subset_union_left.trans hu.le
  subst hv
  simp only [Finset.disjoint_singleton_left, Finset.mem_singleton, not_true_eq_false] at hdisj

/-- A complex whose only face is `{0}` is not a combinatorial `1`-manifold: the link of its
vertex is empty, not the two points of a combinatorial `0`-sphere. -/
theorem not_isCombinatorialManifold_one_of_faces_eq [DecidableEq ℝ] (K : SimplicialComplex ℝ ℝ)
    (hK : K.faces = {{0}}) : ¬ K.IsCombinatorialManifold 1 := by
  rintro ⟨-, h⟩
  have hv : (0 : ℝ) ∈ K.vertices := by
    rw [SimplicialComplex.mem_vertices, hK]; rfl
  obtain ⟨e⟩ : (K.link {0}).IsCombinatorialSphere 0 := h 0 hv
  have hpt : (Finsupp.single 0 1 : Fin 2 →₀ ℝ) ∈
      (SimplicialComplex.stdSimplexBoundary 1).space := by
    rw [SimplicialComplex.mem_space_iff]
    exact ⟨{Finsupp.single 0 1}, ⟨{0}, ⟨by simp only [Finset.singleton_nonempty], by decide⟩,
      by simp only [Finset.image_singleton]⟩,
      subset_convexHull ℝ _ (by simp only [Finset.coe_singleton, mem_singleton_iff])⟩
  obtain ⟨y, hy⟩ := e.invFun ⟨_, hpt⟩
  rw [SimplicialComplex.mem_space_iff] at hy
  obtain ⟨t, ht, -⟩ := hy
  have ht0 : t ∈ K.faces := ht.1
  rw [hK, mem_singleton_iff] at ht0
  have hd := ht.2.1
  rw [ht0] at hd
  simp only [Finset.disjoint_singleton_left, Finset.mem_singleton, not_true_eq_false] at hd

/-- On the one-point complex `{0}` of `ℝ` there is a homeomorphism onto the point `ℝ⁰` which is a
piecewise smooth immersion but not a piecewise-differentiable homeomorphism from a combinatorial
`1`-manifold: the point is a combinatorial `0`-manifold only. -/
theorem exists_isPiecewiseSmoothImmersion_not_isPiecewiseDifferentiableHomeomorphism :
    ∃ (K : SimplicialComplex ℝ ℝ) (φ : K.space ≃ₜ EuclideanSpace ℝ (Fin 0)),
      K.faces = {{0}} ∧ K.IsPiecewiseSmoothImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) φ ∧
      ¬ K.IsPiecewiseDifferentiableHomeomorphism 1 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) φ := by
  classical
  obtain ⟨K, hK⟩ := exists_faces_eq_singleton_zero
  obtain ⟨φ⟩ := nonempty_homeomorph_of_faces_eq K hK
  have hpsi : K.IsPiecewiseSmoothImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) φ :=
    isPiecewiseSmoothImmersion_of_zeroDim K _ (fun s hs => by
      rw [hK, mem_singleton_iff] at hs; simp only [hs, Finset.card_singleton]) φ
  exact ⟨K, φ, hK, hpsi, fun h => not_isCombinatorialManifold_one_of_faces_eq K hK h.1⟩

/-- On the one-point complex `{0}` of `ℝ` there is a piecewise-differentiable homeomorphism from a
combinatorial `0`-manifold onto the point `ℝ⁰`. -/
theorem exists_isPiecewiseDifferentiableHomeomorphism_zero :
    ∃ (K : SimplicialComplex ℝ ℝ) (φ : K.space ≃ₜ EuclideanSpace ℝ (Fin 0)),
      K.faces = {{0}} ∧
      K.IsPiecewiseDifferentiableHomeomorphism 0 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) φ := by
  classical
  obtain ⟨K, hK⟩ := exists_faces_eq_singleton_zero
  obtain ⟨φ⟩ := nonempty_homeomorph_of_faces_eq K hK
  refine ⟨K, φ, hK, isCombinatorialManifold_zero_of_faces_eq K hK,
    isPiecewiseSmoothImmersion_of_zeroDim K _ (fun s hs => ?_) φ⟩
  rw [hK, mem_singleton_iff] at hs
  simp only [hs, Finset.card_singleton]

/-- The pair `{0, 1}` is affinely independent. -/
theorem affineIndependent_pair01 :
    AffineIndependent ℝ ((↑) : ({0, 1} : Finset ℝ) → ℝ) :=
  (affineIndependent_of_ne (k := ℝ) (show (0 : ℝ) ≠ 1 by norm_num)).range.mono fun y hy => by
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

/-- There is a complex whose faces are `{0}`, `{1}` and `{0, 1}` in `ℝ`. -/
theorem exists_faces_eq_segment01 :
    ∃ K : SimplicialComplex ℝ ℝ, ∀ s, s ∈ K.faces ↔ s ⊆ {0, 1} ∧ s ≠ ∅ :=
  ⟨SimplicialComplex.ofErase {s | s ⊆ {0, 1}}
    (fun _ hs => affineIndependent_pair01.mono (Finset.coe_subset.2 hs))
    (fun _ _ hts hs => Finset.Subset.trans hts hs)
    (fun _ hs _ ht => (affineIndependent_pair01.convexHull_inter hs ht).ge), fun _ => Iff.rfl⟩

/-- The polyhedron of that complex is `[0, 1]`. -/
theorem space_eq_Icc_of_faces (K : SimplicialComplex ℝ ℝ)
    (hK : ∀ s, s ∈ K.faces ↔ s ⊆ {0, 1} ∧ s ≠ ∅) : K.space = Icc (0 : ℝ) 1 := by
  have hseg : convexHull ℝ (({0, 1} : Finset ℝ) : Set ℝ) = Icc (0 : ℝ) 1 := by
    rw [Finset.coe_pair, convexHull_pair, segment_eq_Icc zero_le_one]
  ext x
  rw [SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, hs, hx⟩
    rw [← hseg]
    exact convexHull_mono (Finset.coe_subset.2 ((hK s).1 hs).1) hx
  · intro hx
    refine ⟨{0, 1}, (hK _).2 ⟨Finset.Subset.refl _, Finset.nonempty_iff_ne_empty.1 ⟨0, ?_⟩⟩, ?_⟩
    · exact Finset.mem_insert_self _ _
    · rw [hseg]; exact hx

/-- The complex with faces `{0}`, `{1}`, `{0, 1}` is a combinatorial manifold of no dimension:
the link of the vertex `0` is the single point `1`. -/
theorem not_isCombinatorialManifold_of_faces_segment01 [DecidableEq ℝ] (K : SimplicialComplex ℝ ℝ)
    (hK : ∀ s, s ∈ K.faces ↔ s ⊆ {0, 1} ∧ s ≠ ∅) (n : ℕ) : ¬ K.IsCombinatorialManifold n := by
  rintro ⟨-, h⟩
  have h01 : ({0} ∪ {1} : Finset ℝ) = {0, 1} := (Finset.insert_eq 0 {1}).symm
  have hv : (0 : ℝ) ∈ K.vertices := by
    rw [SimplicialComplex.mem_vertices, hK]
    exact ⟨Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _), Finset.singleton_ne_empty _⟩
  have h1 : ({1} : Finset ℝ) ∈ (K.link {0}).faces := by
    refine ⟨(hK _).2 ⟨Finset.singleton_subset_iff.2
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)), Finset.singleton_ne_empty _⟩,
      Finset.disjoint_singleton.2 (by norm_num), (hK _).2 ⟨by rw [h01], ?_⟩⟩
    rw [h01]
    exact Finset.insert_ne_empty _ _
  have hsub : ∀ y ∈ (K.link {0}).space, y = 1 := by
    intro y hy
    rw [SimplicialComplex.mem_space_iff] at hy
    obtain ⟨t, ⟨htK, hdisj, -⟩, hy⟩ := hy
    obtain ⟨hts, htne⟩ := (hK t).1 htK
    have hmem : ∀ z ∈ t, z = 1 := by
      intro z hz
      rcases Finset.mem_insert.1 (hts hz) with rfl | h'
      · exact absurd hz (Finset.disjoint_singleton_left.1 hdisj)
      · exact Finset.mem_singleton.1 h'
    have ht1 : t = {1} := by
      obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.2 htne
      ext z
      refine ⟨fun hz => Finset.mem_singleton.2 (hmem z hz), fun hz => ?_⟩
      rw [Finset.mem_singleton.1 hz, ← hmem w hw]
      exact hw
    subst ht1
    simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using hy
  cases n with
  | zero =>
    have h0 : (K.link {0}).faces = ∅ := h 0 hv
    rw [h0] at h1
    exact h1
  | succ m =>
    obtain ⟨e⟩ : (K.link {0}).IsCombinatorialSphere m := h 0 hv
    have hp : ∀ i : Fin (m + 2), (Finsupp.single i 1 : Fin (m + 2) →₀ ℝ) ∈
        (SimplicialComplex.stdSimplexBoundary (m + 1)).space := by
      intro i
      rw [SimplicialComplex.mem_space_iff]
      refine ⟨{Finsupp.single i 1}, ⟨{i}, ⟨Finset.singleton_nonempty _, ?_⟩, by
        simp only [Finset.image_singleton]⟩,
        subset_convexHull ℝ _ (by simp only [Finset.coe_singleton, mem_singleton_iff])⟩
      intro hu
      have : Fintype.card (Fin (m + 2)) ≤ 1 := by
        rw [← Finset.card_univ, ← hu, Finset.card_singleton]
      simp only [Fintype.card_fin, Nat.reduceLeDiff] at this
    have heq := e.toEquiv.symm.injective (a₁ := ⟨_, hp 0⟩) (a₂ := ⟨_, hp 1⟩) (Subtype.ext
      ((hsub _ (e.toEquiv.symm ⟨_, hp 0⟩).2).trans (hsub _ (e.toEquiv.symm ⟨_, hp 1⟩).2).symm))
    have := congrArg (fun z : (SimplicialComplex.stdSimplexBoundary (m + 1)).space =>
      (z : Fin (m + 2) →₀ ℝ) 1) heq
    simp only [ne_eq, one_ne_zero, not_false_eq_true, Finsupp.single_eq_of_ne,
      Finsupp.single_eq_same, zero_ne_one] at this

/-- The inclusion of a polyhedron in `[0, 1]` into the manifold with boundary `[0, 1]` is a
piecewise smooth immersion for `𝓡∂ 1`: each chart expression is affine with slope `± 1`. -/
theorem isPiecewiseSmoothImmersion_Icc01 (K : SimplicialComplex ℝ ℝ) (φ : K.space → Icc (0 : ℝ) 1)
    (hφ : ∀ x, (φ x : ℝ) = x) : K.IsPiecewiseSmoothImmersion (𝓡∂ 1) φ := by
  intro s _ x _
  by_cases hx : (φ x : ℝ) < 1
  · refine ⟨fun y => y • WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)), Iio 1,
      Iio_mem_nhds (by rwa [← hφ x]), (contDiff_id.smul contDiff_const).contDiffOn,
      fun y hy => ⟨?_, ?_⟩, fun w _ hw => ?_⟩
    · rw [extChartAt_source, Icc_chartedSpaceChartAt_of_le_top hx]
      show (φ y : ℝ) < 1
      rw [hφ]; exact hy.1
    · rw [extChartAt_coe, Icc_chartedSpaceChartAt_of_le_top hx]
      ext i
      simp only [PiLp.smul_apply, smul_eq_mul, mul_one, modelWithCornersEuclideanHalfSpace_toFun,
        Fin.isValue, IccLeftChart, sub_zero, add_zero, unitInterval.coe_lt_one,
        OpenPartialHomeomorph.coe_mk, Function.comp_apply, hφ]
    · have hd : HasFDerivAt (fun y : ℝ => y • WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))) _ (x : ℝ) :=
        (hasFDerivAt_id (𝕜 := ℝ) (x : ℝ)).smul_const _
      rw [hd.fderiv] at hw
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_zero,
        WithLp.toLp_eq_zero] at hw
      exact hw.resolve_right fun h => one_ne_zero (congrFun h 0)
  · refine ⟨fun y => (1 - y) • WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)), Ioi 0,
      Ioi_mem_nhds (by rw [← hφ x]; linarith [not_lt.1 hx]),
      ((contDiff_const.sub contDiff_id).smul contDiff_const).contDiffOn,
      fun y hy => ⟨?_, ?_⟩, fun w _ hw => ?_⟩
    · rw [extChartAt_source, Icc_chartedSpaceChartAt_of_top_le (not_lt.1 hx)]
      show (0 : ℝ) < φ y
      rw [hφ]; exact hy.1
    · rw [extChartAt_coe, Icc_chartedSpaceChartAt_of_top_le (not_lt.1 hx)]
      ext i
      simp only [PiLp.smul_apply, smul_eq_mul, mul_one, modelWithCornersEuclideanHalfSpace_toFun,
        Fin.isValue, IccRightChart, unitInterval.coe_pos, sub_zero, OpenPartialHomeomorph.coe_mk,
        Function.comp_apply, hφ]
    · have hd : HasFDerivAt (fun y : ℝ => (1 - y) • WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))) _
          (x : ℝ) :=
        ((hasFDerivAt_const (1 : ℝ) (x : ℝ)).sub (hasFDerivAt_id (𝕜 := ℝ) (x : ℝ))).smul_const _
      rw [hd.fderiv] at hw
      simp only [zero_sub, ContinuousLinearMap.smulRight_apply, neg_apply,
        ContinuousLinearMap.id_apply, neg_smul, neg_eq_zero, smul_eq_zero,
        WithLp.toLp_eq_zero] at hw
      exact hw.resolve_right fun h => one_ne_zero (congrFun h 0)

/-- The inclusion of the segment complex `[0, 1]` onto the manifold with boundary `[0, 1]` is a
homeomorphism and a piecewise smooth immersion for `𝓡∂ 1`, yet for no `n` is it a
piecewise-differentiable homeomorphism from a combinatorial `n`-manifold: the link of the vertex
`0` is one point. -/
theorem exists_Icc_isPiecewiseSmoothImmersion_not_isPiecewiseDifferentiableHomeomorphism :
    ∃ (K : SimplicialComplex ℝ ℝ) (φ : K.space ≃ₜ Icc (0 : ℝ) 1),
      (∀ x : K.space, (φ x : ℝ) = x) ∧ K.IsPiecewiseSmoothImmersion (𝓡∂ 1) φ ∧
      ∀ n, ¬ K.IsPiecewiseDifferentiableHomeomorphism n (𝓡∂ 1) φ := by
  classical
  obtain ⟨K, hK⟩ := exists_faces_eq_segment01
  let φ : K.space ≃ₜ Icc (0 : ℝ) 1 := Homeomorph.setCongr (space_eq_Icc_of_faces K hK)
  have hφ : ∀ x : K.space, (φ x : ℝ) = x := fun _ => rfl
  exact ⟨K, φ, hφ, isPiecewiseSmoothImmersion_Icc01 K φ hφ,
    fun n h => not_isCombinatorialManifold_of_faces_segment01 K hK n h.1⟩

end PiecewiseDifferentiableSanity
