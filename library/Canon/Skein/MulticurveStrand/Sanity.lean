import Canon.Lemmas.Manifold.IccInterior
import Canon.Lemmas.Manifold.ImmersionInjOn
import Canon.Lemmas.MarkedSurface.HalfPlaneDiscPreimage
import Canon.Lemmas.MarkedSurface.HalfPlanePLink
import Canon.Lemmas.Topology.LocallyInjectiveFibre
import Canon.Skein.HomotopicMulticurves.Sanity
import Canon.Skein.MarkedSurfaceCurve.Sanity
import Canon.Skein.MulticurveStrand
import Canon.Skein.SimpleMulticurveClass

/-!
# Tests for `Skein.MulticurveStrand.IsStrand`

* Coordinate discs: a closed coordinate disc about `p` contains `p`, is a neighbourhood of `p`
  and is compact; every neighbourhood of `p` contains one; in the closed half-plane the discs
  and half-discs about a point are coordinate discs, and a single point is not.
* Properties of strands: a strand is a connected set of parameters which lies over the disc,
  contains exactly one parameter over `p`, and is maximal among the connected sets over the
  disc. The strands near `p` correspond to the pairs of a member and a parameter of it over
  `p`, so they are as many as the passages of the multicurve through `p`; there is none when
  the multicurve does not pass through `p`. A smaller disc gives shorter strands, one in every
  strand. A curve taken several times gives its strands once for every copy. For every
  multicurve and every point a small disc exists, and then every passage is on a strand.
* Examples in the closed half-plane. Near its end `south`, the half circle from `south` to
  `north` has one strand: the whole half circle for the half-disc of radius `3`, its first third
  for the half-disc of radius `1`. Taken twice it has two strands. The round circle run twice
  has two strands near each of its points for a disc of radius `1`, and their union, the whole
  part of the curve over the disc, is not a strand.
* Non-examples. The disc of radius `2` about a point of the round circle run twice is not small.
  Near the origin, a point off the half circle, there is no strand. A single point cuts out no
  strand, and neither does an open half-disc: the disc of a strand and the strand are compact.
  There is no strand when an end of the half circle is not marked, or when one of its other
  points is marked.
* Links: the curves are those of `Skein.MarkedSurface.IsCurve` when the marked points lie on the
  boundary; the strands of a family of parametrised arcs correspond to the pairs of
  `Skein.multicurveStrands`.
-/

namespace Skein.MulticurveStrandSanity

open Manifold Set Filter Topology Skein.MulticurveStrand
open scoped Manifold ContDiff Real

section Disc

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {p : F} {D : Set F}

/-- A closed coordinate disc about `p` contains `p`. -/
theorem mem_of_isCoordinateDisc (h : IsCoordinateDisc I p D) : p ∈ D := by
  obtain ⟨e, -, hp, r, hr, -, rfl⟩ := h
  exact ⟨hp, Metric.mem_closedBall_self hr.le⟩

/-- A closed coordinate disc about `p` is a neighbourhood of `p`. -/
theorem mem_nhds_of_isCoordinateDisc (h : IsCoordinateDisc I p D) : D ∈ 𝓝 p := by
  obtain ⟨e, -, hp, r, hr, -, rfl⟩ := h
  exact inter_mem (e.open_source.mem_nhds hp)
    ((I.continuous.continuousAt.comp (e.continuousAt hp)).preimage_mem_nhds
      (Metric.closedBall_mem_nhds _ hr))

/-- A closed coordinate disc is compact, when the model vector space has finite dimension. -/
theorem isCompact_of_isCoordinateDisc [ProperSpace E] (h : IsCoordinateDisc I p D) :
    IsCompact D := by
  obtain ⟨e, -, hp, r, hr, hsub, rfl⟩ := h
  have hK : IsCompact (Metric.closedBall (I (e p)) r ∩ range I) :=
    (isCompact_closedBall _ _).inter_right I.isClosed_range
  have hcont : ContinuousOn (e.extend I).symm (Metric.closedBall (I (e p)) r ∩ range I) :=
    (e.continuousOn_extend_symm (I := I)).mono (by rw [e.extend_target']; exact hsub)
  convert hK.image_of_continuousOn hcont using 1
  ext q
  constructor
  · rintro ⟨hq, hqb⟩
    exact ⟨I (e q), ⟨hqb, mem_range_self _⟩, e.extend_left_inv (I := I) hq⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h', hh', rfl⟩ := hsub hy
    have h1 : (e.extend I).symm (I h') = e.symm h' := by
      rw [e.extend_coe_symm, Function.comp_apply, I.left_inv]
    rw [h1]
    refine ⟨e.map_target hh', ?_⟩
    rw [mem_preimage, e.right_inv hh']
    exact hy.1

/-- A closed coordinate disc of a Hausdorff manifold of finite dimension is a closed set. -/
theorem isClosed_of_isCoordinateDisc [ProperSpace E] [T2Space F] (h : IsCoordinateDisc I p D) :
    IsClosed D :=
  (isCompact_of_isCoordinateDisc h).isClosed

/-- **Small discs exist.** Every neighbourhood of a point `p` of a smooth manifold contains a
closed coordinate disc about `p`. -/
theorem exists_isCoordinateDisc_subset [IsManifold I ∞ F] {U : Set F} (hU : U ∈ 𝓝 p) :
    ∃ D, D ⊆ U ∧ IsCoordinateDisc I p D := by
  have hN : (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' U ∈
      𝓝[range I] (extChartAt I p p) :=
    inter_mem (extChartAt_target_mem_nhdsWithin p) (mem_nhdsWithin_of_mem_nhds
      ((continuousAt_extChartAt_symm p).preimage_mem_nhds (by rwa [extChartAt_to_inv])))
  obtain ⟨O, hO, hpO, hON⟩ := mem_nhdsWithin.1 hN
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO _ hpO
  have hball : Metric.closedBall (I (chartAt H p p)) (ε / 2) ∩ range I ⊆
      (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' U := fun y hy =>
    hON ⟨hεO (Metric.closedBall_subset_ball (by linarith) hy.1), hy.2⟩
  refine ⟨(chartAt H p).source ∩
    (fun q => I (chartAt H p q)) ⁻¹' Metric.closedBall (I (chartAt H p p)) (ε / 2),
    fun q hq => ?_, chartAt H p, IsManifold.chart_mem_maximalAtlas p, mem_chart_source H p,
    ε / 2, by positivity, fun y hy => ?_, rfl⟩
  · have h1 := (hball ⟨hq.2, mem_range_self _⟩).2
    have h2 : (extChartAt I p).symm (I (chartAt H p q)) = q :=
      (extChartAt I p).left_inv (by rw [extChartAt_source]; exact hq.1)
    rwa [mem_preimage, h2] at h1
  · have h1 := (hball hy).1
    rwa [extChartAt, (chartAt H p).extend_target'] at h1

end Disc

section Strand

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [T2Space F]
  [IsManifold I ∞ F] {M : Set F} {ι : Type*} [Finite ι] {E' H' : ι → Type*}
  [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)] [∀ i, TopologicalSpace (H' i)]
  {J : ∀ i, ModelWithCorners ℝ (E' i) (H' i)} {C : ι → Type*} [∀ i, TopologicalSpace (C i)]
  [∀ i, T2Space (C i)] [∀ i, CompactSpace (C i)] [∀ i, ConnectedSpace (C i)]
  [∀ i, ChartedSpace (H' i) (C i)] [∀ i, IsManifold (J i) ∞ (C i)] {x : ∀ i, C i → F}
  {p : F} {D : Set F} {i : ι} {K : Set (C i)}

/-- The members of a multicurve with a strand are curves. -/
theorem isCurve_of_isStrand (h : IsStrand I M J x p D i K) (j : ι) : IsCurve I M (J j) (x j) :=
  h.2.1 j

/-- The surface of a strand has dimension two. -/
theorem finrank_eq_two_of_isStrand (h : IsStrand I M J x p D i K) : Module.finrank ℝ E = 2 :=
  h.1

/-- A strand is cut out by a closed coordinate disc about the point. -/
theorem isCoordinateDisc_of_isStrand (h : IsStrand I M J x p D i K) : IsCoordinateDisc I p D :=
  h.2.2.1

/-- A strand lies over the disc. -/
theorem subset_preimage_of_isStrand (h : IsStrand I M J x p D i K) : K ⊆ x i ⁻¹' D := by
  obtain ⟨c, -, rfl⟩ := h.2.2.2.2
  exact connectedComponentIn_subset _ _

/-- **One passage on every strand.** A strand contains exactly one parameter over the point. -/
theorem existsUnique_mem_of_isStrand (h : IsStrand I M J x p D i K) :
    ∃! c, c ∈ K ∧ x i c = p := by
  obtain ⟨c, hc, rfl⟩ := h.2.2.2.2
  have hcD : c ∈ x i ⁻¹' D := by
    rw [mem_preimage, hc]
    exact mem_of_isCoordinateDisc h.2.2.1
  exact ⟨c, ⟨mem_connectedComponentIn hcD, hc⟩, fun c' hc' => h.2.2.2.1 i c hc c' hc'.1 hc'.2⟩

/-- A strand is a connected set of parameters. -/
theorem isConnected_of_isStrand (h : IsStrand I M J x p D i K) : IsConnected K := by
  obtain ⟨c, hc, -⟩ := existsUnique_mem_of_isStrand h
  obtain ⟨c', -, rfl⟩ := h.2.2.2.2
  exact ⟨⟨c, hc.1⟩, isPreconnected_connectedComponentIn⟩

/-- **The disc of a strand is compact.** The disc which cuts out a strand is a compact set: it
is a whole closed disc or half-disc of a chart, not the part of one in a smaller chart domain. -/
theorem isCompact_disc_of_isStrand (h : IsStrand I M J x p D i K) : IsCompact D := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [h.1]; exact two_pos)
  exact isCompact_of_isCoordinateDisc h.2.2.1

/-- **A strand is compact.** A strand is a closed set of parameters of its curve, hence a
compact one: a closed arc, or the whole curve. -/
theorem isCompact_of_isStrand (h : IsStrand I M J x p D i K) : IsCompact K := by
  have hD : IsClosed (x i ⁻¹' D) :=
    (isCompact_disc_of_isStrand h).isClosed.preimage (h.2.1 i).2.1.continuous
  obtain ⟨c, hc, rfl⟩ := h.2.2.2.2
  have hcD : c ∈ x i ⁻¹' D := by
    rw [mem_preimage, hc]
    exact mem_of_isCoordinateDisc h.2.2.1
  exact (isClosed_of_closure_subset
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hcD))
      (closure_minimal (connectedComponentIn_subset _ _) hD))).isCompact

/-- **A strand is a whole component.** A connected set of parameters over the disc which
contains a strand is that strand. -/
theorem eq_of_isStrand_of_subset (h : IsStrand I M J x p D i K) {L : Set (C i)}
    (hL : IsPreconnected L) (hKL : K ⊆ L) (hLD : L ⊆ x i ⁻¹' D) : L = K := by
  obtain ⟨c, hc, -⟩ := existsUnique_mem_of_isStrand h
  obtain ⟨c', -, rfl⟩ := h.2.2.2.2
  rw [connectedComponentIn_eq hc.1] at hKL ⊢
  exact (hL.subset_connectedComponentIn (hKL (mem_connectedComponentIn
    (hLD (hKL (by rw [← connectedComponentIn_eq hc.1]; exact hc.1))))) hLD).antisymm hKL

/-- **Strands and passages.** For a multicurve and a small disc about `p`, sending a parameter
`c` of the `i`-th member over `p` to the component of `c` in the part of that member over the
disc is a bijection from the passages through `p` to the strands near `p`. -/
theorem bijOn_strands (hE : Module.finrank ℝ E = 2) (hX : ∀ j, IsCurve I M (J j) (x j))
    (hD : IsCoordinateDisc I p D)
    (hsmall : ∀ j c, x j c = p → ∀ c' ∈ connectedComponentIn (x j ⁻¹' D) c, x j c' = p → c' = c) :
    BijOn (fun s : Σ i, C i => (⟨s.1, connectedComponentIn (x s.1 ⁻¹' D) s.2⟩ : Σ i, Set (C i)))
      {s | x s.1 s.2 = p} {s | IsStrand I M J x p D s.1 s.2} := by
  refine ⟨fun s hs => ⟨hE, hX, hD, hsmall, s.2, hs, rfl⟩, ?_, ?_⟩
  · rintro ⟨i, c⟩ hc ⟨i', c'⟩ hc' h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
    have h3 : connectedComponentIn (x i ⁻¹' D) c = connectedComponentIn (x i ⁻¹' D) c' :=
      eq_of_heq h2
    have hc'D : c' ∈ x i ⁻¹' D := by
      rw [mem_preimage, show x i c' = p from hc']
      exact mem_of_isCoordinateDisc hD
    have h4 : c' ∈ connectedComponentIn (x i ⁻¹' D) c := h3 ▸ mem_connectedComponentIn hc'D
    rw [hsmall i c hc c' h4 hc']
  · rintro ⟨i, K⟩ hK
    have hK' : IsStrand I M J x p D i K := hK
    obtain ⟨c, hc, rfl⟩ := hK'.2.2.2.2
    exact ⟨⟨i, c⟩, hc, rfl⟩

/-- **Counting strands.** For a multicurve and a small disc about `p`, there are as many strands
near `p` as there are passages of the members of the multicurve through `p`. -/
theorem encard_strands (hE : Module.finrank ℝ E = 2) (hX : ∀ j, IsCurve I M (J j) (x j))
    (hD : IsCoordinateDisc I p D)
    (hsmall : ∀ j c, x j c = p → ∀ c' ∈ connectedComponentIn (x j ⁻¹' D) c, x j c' = p → c' = c) :
    {s : Σ i, Set (C i) | IsStrand I M J x p D s.1 s.2}.encard =
      {s : Σ i, C i | x s.1 s.2 = p}.encard := by
  have h := bijOn_strands hE hX hD hsmall
  rw [← h.image_eq, h.injOn.encard_image]

/-- **No strand off the multicurve.** A member which does not pass through `p` has no strand
near `p`. -/
theorem not_isStrand_of_forall_ne (h : ∀ c, x i c ≠ p) : ¬ IsStrand I M J x p D i K := fun hK => by
  obtain ⟨c, hc, -⟩ := hK.2.2.2.2
  exact h c hc

/-- **Smaller discs.** A closed coordinate disc about `p` inside a small one is small, and it
cuts every strand down to exactly one shorter strand. -/
theorem existsUnique_isStrand_of_subset (h : IsStrand I M J x p D i K) {D' : Set F}
    (hD' : IsCoordinateDisc I p D') (hsub : D' ⊆ D) :
    ∃! K', IsStrand I M J x p D' i K' ∧ K' ⊆ K := by
  obtain ⟨hE, hX, hD, hsmall, c, hc, rfl⟩ := h
  have hmono : ∀ j c, connectedComponentIn (x j ⁻¹' D') c ⊆ connectedComponentIn (x j ⁻¹' D) c :=
    fun j c => connectedComponentIn_mono c (preimage_mono hsub)
  have hsmall' : ∀ j c, x j c = p → ∀ c' ∈ connectedComponentIn (x j ⁻¹' D') c, x j c' = p →
      c' = c := fun j c hc c' hc' hc'p => hsmall j c hc c' (hmono j c hc') hc'p
  refine ⟨connectedComponentIn (x i ⁻¹' D') c, ⟨⟨hE, hX, hD', hsmall', c, hc, rfl⟩, hmono i c⟩, ?_⟩
  rintro K'' ⟨⟨-, -, -, -, c'', hc'', rfl⟩, hK''⟩
  have hc''D : c'' ∈ x i ⁻¹' D' := by
    rw [mem_preimage, hc'']
    exact mem_of_isCoordinateDisc hD'
  rw [hsmall i c hc c'' (hK'' (mem_connectedComponentIn hc''D)) hc'']

omit [∀ i, ConnectedSpace (C i)] [∀ i, IsManifold (J i) ∞ (C i)] in
/-- **Small discs exist.** For every multicurve and every point `p` of the surface there is a
closed coordinate disc about `p` which is small: no component of the part of a member over the
disc contains two parameters over `p`. The reason is that an immersion of a compact manifold is
injective near every point, so that finitely many parameters lie over `p`. -/
theorem exists_isCoordinateDisc_small (hX : ∀ j, IsCurve I M (J j) (x j)) (p : F) :
    ∃ D, IsCoordinateDisc I p D ∧ ∀ j c, x j c = p →
      ∀ c' ∈ connectedComponentIn (x j ⁻¹' D) c, x j c' = p → c' = c := by
  have hloc : ∀ j, ∀ c : C j, ∃ U ∈ 𝓝 c, InjOn (x j) U := fun j c => by
    have : FiniteDimensional ℝ (E' j) :=
      Module.finite_of_finrank_pos (by rw [(hX j).1]; exact one_pos)
    exact exists_mem_nhds_injOn_of_injective_mfderiv (((hX j).2.1 c).of_le (by simp))
      ((hX j).2.2.1 c)
  choose A hA using fun j =>
    exists_isClosed_forall_connectedComponentIn_eq (hX j).2.1.continuous (hloc j) p
  have hU : (⋃ j, A j)ᶜ ∈ 𝓝 p :=
    (isClosed_iUnion_of_finite fun j => (hA j).1).isOpen_compl.mem_nhds
      (by simpa using fun j => (hA j).2.1)
  obtain ⟨D, hDU, hD⟩ := exists_isCoordinateDisc_subset (I := I) hU
  refine ⟨D, hD, fun j => (hA j).2.2 D (disjoint_left.2 fun q hq hqA => hDU hq ?_)⟩
  exact mem_iUnion.2 ⟨j, hqA⟩

/-- **Every passage is on a strand.** For every multicurve in a surface and every point `p`
there is a disc for which every parameter of a member over `p` lies on a strand near `p`. -/
theorem exists_forall_isStrand (hE : Module.finrank ℝ E = 2)
    (hX : ∀ j, IsCurve I M (J j) (x j)) (p : F) :
    ∃ D, ∀ i c, x i c = p → IsStrand I M J x p D i (connectedComponentIn (x i ⁻¹' D) c) := by
  obtain ⟨D, hD, hsmall⟩ := exists_isCoordinateDisc_small hX p
  exact ⟨D, fun i c hc => ⟨hE, hX, hD, hsmall, c, hc, rfl⟩⟩

end Strand

section Repetition

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [T2Space F]
  [IsManifold I ∞ F] {M : Set F} {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {C : Type*} [TopologicalSpace C]
  [T2Space C] [CompactSpace C] [ConnectedSpace C] [ChartedSpace H' C] [IsManifold J ∞ C]
  {x : C → F} {p : F} {D : Set F} {K : Set C}

/-- **Repeated curves count separately.** The strands of a curve taken several times are the
strands of the curve taken once, at every index: a strand of the one copy at each index. -/
theorem isStrand_const_iff {κ : Type*} [Finite κ] (k : κ) :
    IsStrand I M (fun _ : κ => J) (fun _ => x) p D k K ↔
      IsStrand I M (fun _ : Unit => J) (fun _ => x) p D () K :=
  ⟨fun h => ⟨h.1, fun _ => h.2.1 k, h.2.2.1, fun _ => h.2.2.2.1 k, h.2.2.2.2⟩,
    fun h => ⟨h.1, fun _ => h.2.1 (), h.2.2.1, fun _ => h.2.2.2.1 (), h.2.2.2.2⟩⟩

/-- **Unordered.** Exchanging the two members of a multicurve exchanges their strands. -/
theorem isStrand_swap_iff {y : C → F} (b : Bool) :
    IsStrand I M (fun _ : Bool => J) (fun a => if a then x else y) p D b K ↔
      IsStrand I M (fun _ : Bool => J) (fun a => if a then y else x) p D (!b) K := by
  have key : ∀ (x y : C → F) (b : Bool),
      IsStrand I M (fun _ : Bool => J) (fun a => if a then x else y) p D b K →
      IsStrand I M (fun _ : Bool => J) (fun a => if a then y else x) p D (!b) K := by
    rintro x y b ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, fun a => ?_, h3, fun a => ?_, ?_⟩
    · have := h2 (!a)
      cases a <;> simpa using this
    · have := h4 (!a)
      cases a <;> simpa using this
    · cases b <;> simpa using h5
  refine ⟨key x y b, fun h => ?_⟩
  have := key y x (!b) h
  rwa [Bool.not_not] at this

end Repetition

section HalfPlane

open Manifold.HalfPlane

attribute [local instance] HalfPlane.t2Space HalfPlane.secondCountableTopology

/-- **Link with `Skein.MarkedSurface.IsCurve`.** On a marked surface in the sense of
`Skein.MarkedSurface`, where the marked points are finitely many points of the boundary, the
curves are those of `Skein.MarkedSurface.IsCurve`. -/
theorem isCurve_iff_isCurve {F : Type*} [TopologicalSpace F] [T2Space F]
    [SecondCountableTopology F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    {B : Set F} (S : MarkedSurface F B) {E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') {C : Type*}
    [TopologicalSpace C] [T2Space C] [CompactSpace C] [ConnectedSpace C] [ChartedSpace H' C]
    [IsManifold J ∞ C] (x : C → F) : IsCurve (𝓡∂ 2) B J x ↔ S.IsCurve J x :=
  Iff.rfl

/-- In the closed half-plane the set of the points within distance `r > 0` of a point `p`, a
disc or a half-disc, is a closed coordinate disc about `p`. -/
theorem isCoordinateDisc_halfPlane (p : EuclideanHalfSpace 2) {r : ℝ} (hr : 0 < r) :
    IsCoordinateDisc (𝓡∂ 2) p {q : EuclideanHalfSpace 2 | dist q.val p.val ≤ r} := by
  obtain ⟨e, he, hp, hsub, hD⟩ := exists_chart_dist_le p r
  exact ⟨e, he, hp, r, hr, hsub, hD⟩

/-- The closed half-plane is connected. -/
theorem preconnectedSpace_halfPlane : PreconnectedSpace (EuclideanHalfSpace 2) := by
  have hconv : Convex ℝ {u : EuclideanSpace ℝ (Fin 2) | 0 ≤ u 0} := fun u hu v hv a b ha hb _ => by
    change 0 ≤ (a • u + b • v) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)
  exact isPreconnected_iff_preconnectedSpace.1 hconv.isPreconnected

/-- **Non-example: a point is not a disc.** In the closed half-plane a single point is not a
closed coordinate disc: a disc has a positive radius. -/
theorem not_isCoordinateDisc_singleton (p : EuclideanHalfSpace 2) :
    ¬ IsCoordinateDisc (𝓡∂ 2) p {p} := fun h => by
  have hopen : IsOpen ({p} : Set (EuclideanHalfSpace 2)) :=
    isOpen_iff_mem_nhds.2 fun q hq => by
      rw [mem_singleton_iff.1 hq]
      exact mem_nhds_of_isCoordinateDisc h
  have := preconnectedSpace_halfPlane
  rcases isClopen_iff.1 ⟨isClosed_singleton, hopen⟩ with h0 | h1
  · exact singleton_ne_empty p h0
  · have hs : south ∈ ({p} : Set (EuclideanHalfSpace 2)) := h1 ▸ mem_univ south
    have hn : north ∈ ({p} : Set (EuclideanHalfSpace 2)) := h1 ▸ mem_univ north
    exact south_ne_north ((mem_singleton_iff.1 hs).trans (mem_singleton_iff.1 hn).symm)

/-- In the closed half-plane with the marked points `south` and `north`, the half circle from
`south` to `north` is a curve. -/
theorem isCurve_semicircle : IsCurve (𝓡∂ 2) {south, north} (𝓡∂ 1) semicircle :=
  ⟨by simp, contMDiff_semicircle, injective_mfderiv_semicircle,
    fun _ => semicircle_mem_pair_of_mem_boundary, fun _ => semicircle_notMem_pair_of_mem_interior⟩

/-- **Example: a strand at an end.** In the closed half-plane with the marked points `south` and
`north`, the half-disc of radius `3` about `south` contains the half circle from `south` to
`north`, and the whole half circle is a strand near `south`. -/
theorem isStrand_semicircle_south :
    IsStrand (𝓡∂ 2) {south, north} (fun _ : Unit => 𝓡∂ 1) (fun _ => semicircle) south
      {q : EuclideanHalfSpace 2 | dist q.val south.val ≤ 3} () univ := by
  refine ⟨by simp, fun _ => isCurve_semicircle, isCoordinateDisc_halfPlane south (by norm_num),
    fun _ c hc c' _ hc' => injective_semicircle (hc'.trans hc.symm), ⊥, semicircle_bot, ?_⟩
  rw [preimage_semicircle_south_three, connectedComponentIn_univ,
    PreconnectedSpace.connectedComponent_eq_univ]

/-- **Example: one strand only.** Near `south` the half circle has no other strand: it passes
through `south` once. -/
theorem isStrand_semicircle_south_iff (K : Set (Icc (0 : ℝ) 1)) :
    IsStrand (𝓡∂ 2) {south, north} (fun _ : Unit => 𝓡∂ 1) (fun _ => semicircle) south
      {q : EuclideanHalfSpace 2 | dist q.val south.val ≤ 3} () K ↔ K = univ := by
  refine ⟨fun h => ?_, fun h => h ▸ isStrand_semicircle_south⟩
  obtain ⟨c, -, rfl⟩ := h.2.2.2.2
  rw [preimage_semicircle_south_three, connectedComponentIn_univ,
    PreconnectedSpace.connectedComponent_eq_univ]

/-- **Example: a shorter strand.** For the half-disc of radius `1` about `south` the strand of
the half circle near `south` is the first third of the half circle, the part with parameter at
most `1 / 3`. -/
theorem isStrand_semicircle_south_third :
    IsStrand (𝓡∂ 2) {south, north} (fun _ : Unit => 𝓡∂ 1) (fun _ => semicircle) south
      {q : EuclideanHalfSpace 2 | dist q.val south.val ≤ 1} ()
      {t : Icc (0 : ℝ) 1 | (t : ℝ) ≤ 1 / 3} := by
  refine ⟨by simp, fun _ => isCurve_semicircle, isCoordinateDisc_halfPlane south one_pos,
    fun _ c hc c' _ hc' => injective_semicircle (hc'.trans hc.symm), ⊥, semicircle_bot, ?_⟩
  rw [preimage_semicircle_south_one]
  exact (isPreconnected_setOf_le_one_third.connectedComponentIn
    (show (⊥ : Icc (0 : ℝ) 1) ∈ _ from by
      change ((⊥ : Icc (0 : ℝ) 1) : ℝ) ≤ 1 / 3
      rw [Icc.coe_bot]
      norm_num)).symm

/-- **Example: a curve taken twice has two strands.** Near `south` the half circle taken twice
has exactly two strands, the whole half circle once for each of the two copies. -/
theorem encard_strands_semicircle_twice :
    {s : Σ _ : Fin 2, Set (Icc (0 : ℝ) 1) | IsStrand (𝓡∂ 2) {south, north}
      (fun _ : Fin 2 => 𝓡∂ 1) (fun _ => semicircle) south
      {q : EuclideanHalfSpace 2 | dist q.val south.val ≤ 3} s.1 s.2}.encard = 2 := by
  have h : {s : Σ _ : Fin 2, Set (Icc (0 : ℝ) 1) | IsStrand (𝓡∂ 2) {south, north}
      (fun _ : Fin 2 => 𝓡∂ 1) (fun _ => semicircle) south
      {q : EuclideanHalfSpace 2 | dist q.val south.val ≤ 3} s.1 s.2} =
      {⟨0, univ⟩, ⟨1, univ⟩} := by
    ext ⟨k, K⟩
    rw [mem_ofPred_eq, isStrand_const_iff, isStrand_semicircle_south_iff]
    constructor
    · rintro rfl
      fin_cases k
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h)
      · exact (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
      · exact (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  rw [h, encard_pair]
  intro h01
  exact absurd (Sigma.mk.inj_iff.1 h01).1 (by decide)

/-- **Non-example: a point off the curve.** The half circle does not pass through the origin,
and it has no strand near the origin, although the half-disc of radius `2` about the origin
contains the whole half circle. -/
theorem not_isStrand_semicircle_origin (K : Set (Icc (0 : ℝ) 1)) :
    ¬ IsStrand (𝓡∂ 2) {south, north} (fun _ : Unit => 𝓡∂ 1) (fun _ => semicircle) origin
      {q : EuclideanHalfSpace 2 | dist q.val origin.val ≤ 2} () K :=
  not_isStrand_of_forall_ne fun t => semicircle_ne_origin t

/-- **Non-example: a point is not a disc.** The set with the single point `south` cuts out no
strand of the half circle near `south`. -/
theorem not_isStrand_semicircle_singleton (K : Set (Icc (0 : ℝ) 1)) :
    ¬ IsStrand (𝓡∂ 2) {south, north} (fun _ : Unit => 𝓡∂ 1) (fun _ => semicircle) south
      {south} () K := fun h =>
  not_isCoordinateDisc_singleton south h.2.2.1

/-- **Non-example: an open half-disc.** The set of the points at distance less than `1` from
`south`, the part of a closed half-disc in a smaller chart domain, is not compact, and it cuts
out no strand of the half circle near `south`. -/
theorem not_isStrand_semicircle_open (K : Set (Icc (0 : ℝ) 1)) :
    ¬ IsStrand (𝓡∂ 2) {south, north} (fun _ : Unit => 𝓡∂ 1) (fun _ => semicircle) south
      {q : EuclideanHalfSpace 2 | dist q.val south.val < 1} () K := fun h => by
  have hopen : IsOpen {q : EuclideanHalfSpace 2 | dist q.val south.val < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have := preconnectedSpace_halfPlane
  rcases isClopen_iff.1 ⟨(isCompact_disc_of_isStrand h).isClosed, hopen⟩ with h0 | h1
  · have hs : south ∈ {q : EuclideanHalfSpace 2 | dist q.val south.val < 1} := by simp
    rw [h0] at hs
    exact hs
  · have hn : north ∈ {q : EuclideanHalfSpace 2 | dist q.val south.val < 1} := h1 ▸ mem_univ north
    have h2 : dist north.val south.val ^ 2 = 4 := by
      rw [dist_sq_eq]
      simp only [north, south, PiLp.neg_apply, PiLp.single_apply]
      norm_num
    have h3 : dist north.val south.val < 1 := hn
    nlinarith [dist_nonneg (x := north.val) (y := south.val)]

/-- **Non-example: an end which is not marked.** When `south` is the only marked point, the half
circle from `south` to `north` is not a curve, and it has no strand. -/
theorem not_isStrand_semicircle_of_unmarked (D : Set (EuclideanHalfSpace 2))
    (K : Set (Icc (0 : ℝ) 1)) :
    ¬ IsStrand (𝓡∂ 2) {south} (fun _ : Unit => 𝓡∂ 1) (fun _ => semicircle) south D () K :=
  fun h => by
    have h1 : semicircle ⊤ ∈ ({south} : Set (EuclideanHalfSpace 2)) :=
      (h.2.1 ()).2.2.2.1 ⊤ ((mem_boundary_Icc_iff _).2 (Or.inr rfl))
    rw [semicircle_top] at h1
    exact south_ne_north (mem_singleton_iff.1 h1).symm

/-- **Non-example: a marked point inside the curve.** When the middle point of the half circle
is marked as well, the half circle is not a curve, and it has no strand. -/
theorem not_isStrand_semicircle_of_marked (D : Set (EuclideanHalfSpace 2))
    (K : Set (Icc (0 : ℝ) 1)) :
    ¬ IsStrand (𝓡∂ 2) {south, north, semicircle ⟨1 / 2, by norm_num, by norm_num⟩}
      (fun _ : Unit => 𝓡∂ 1) (fun _ => semicircle) south D () K :=
  fun h => (h.2.1 ()).2.2.2.2 ⟨1 / 2, by norm_num, by norm_num⟩
    ((mem_interior_Icc_iff _).2 ⟨by norm_num, by norm_num⟩)
    (mem_insert_of_mem _ (mem_insert_of_mem _ rfl))

end HalfPlane

section DoubleCircle

open Manifold.HalfPlane

attribute [local instance] HalfPlane.t2Space HalfPlane.secondCountableTopology

/-- The round circle about `(3, 0)` run twice is a curve, a loop which passes twice through
each of its points. -/
theorem isCurve_doubleCircle : IsCurve (𝓡∂ 2) ∅ (𝓡 1) (doubleCircle 3 Nat.one_le_ofNat) :=
  ⟨by simp, contMDiff_doubleCircle 3 _, injective_mfderiv_doubleCircle 3 _,
    fun z hz => absurd hz (notMem_boundary_circle z), fun _ _ => notMem_empty _⟩

/-- **Example: two strands through one point.** The round circle about `(3, 0)` run twice passes
twice through its point `(4, 0)`, at the parameters `1` and `-1`. For the disc of radius `1`
about that point, the component of each of the two parameters in the part of the curve over the
disc is a strand. -/
theorem isStrand_doubleCircle (c : Circle)
    (hc : doubleCircle 3 Nat.one_le_ofNat c = doubleCircle 3 Nat.one_le_ofNat 1) :
    IsStrand (𝓡∂ 2) ∅ (fun _ : Unit => 𝓡 1) (fun _ => doubleCircle 3 Nat.one_le_ofNat)
      (doubleCircle 3 Nat.one_le_ofNat 1)
      {q : EuclideanHalfSpace 2 | dist q.val (doubleCircle 3 Nat.one_le_ofNat 1).val ≤ 1} ()
      (connectedComponentIn (doubleCircle 3 Nat.one_le_ofNat ⁻¹' {q : EuclideanHalfSpace 2 |
        dist q.val (doubleCircle 3 Nat.one_le_ofNat 1).val ≤ 1}) c) :=
  ⟨by simp, fun _ => isCurve_doubleCircle, isCoordinateDisc_halfPlane _ one_pos,
    fun _ => eq_of_mem_connectedComponentIn_doubleCircle 3 _, c, hc, rfl⟩

/-- **Example: exactly two strands.** Near its point `(4, 0)` the round circle run twice has
exactly two strands, one for each of its two passages through that point. -/
theorem encard_strands_doubleCircle :
    {s : Σ _ : Unit, Set Circle | IsStrand (𝓡∂ 2) ∅ (fun _ : Unit => 𝓡 1)
      (fun _ => doubleCircle 3 Nat.one_le_ofNat) (doubleCircle 3 Nat.one_le_ofNat 1)
      {q : EuclideanHalfSpace 2 | dist q.val (doubleCircle 3 Nat.one_le_ofNat 1).val ≤ 1}
      s.1 s.2}.encard = 2 := by
  rw [encard_strands (by simp) (fun _ => isCurve_doubleCircle)
    (isCoordinateDisc_halfPlane _ one_pos)
    fun _ => eq_of_mem_connectedComponentIn_doubleCircle 3 _]
  have h : {s : Σ _ : Unit, Circle |
      doubleCircle 3 Nat.one_le_ofNat s.2 = doubleCircle 3 Nat.one_le_ofNat 1} =
      {⟨(), 1⟩, ⟨(), -1⟩} := by
    ext ⟨u, z⟩
    rw [mem_ofPred_eq, doubleCircle_eq_iff]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h)
      · exact Or.inl (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
      · exact Or.inr (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  rw [h, encard_pair]
  intro h01
  exact circle_one_ne_neg_one (eq_of_heq (Sigma.mk.inj_iff.1 h01).2)

/-- **Non-example: the whole part over the disc.** The part of the doubled circle over the disc
of radius `1` about its point `(4, 0)` consists of two pieces, and it is not a strand: a strand
is one component, with one parameter over the point. -/
theorem not_isStrand_doubleCircle_preimage :
    ¬ IsStrand (𝓡∂ 2) ∅ (fun _ : Unit => 𝓡 1) (fun _ => doubleCircle 3 Nat.one_le_ofNat)
      (doubleCircle 3 Nat.one_le_ofNat 1)
      {q : EuclideanHalfSpace 2 | dist q.val (doubleCircle 3 Nat.one_le_ofNat 1).val ≤ 1} ()
      (doubleCircle 3 Nat.one_le_ofNat ⁻¹' {q : EuclideanHalfSpace 2 |
        dist q.val (doubleCircle 3 Nat.one_le_ofNat 1).val ≤ 1}) := fun h => by
  obtain ⟨c, -, hc⟩ := existsUnique_mem_of_isStrand h
  have h1 : (1 : Circle) = c := hc 1 ⟨by rw [preimage_doubleCircle]; simp, rfl⟩
  have h2 : (-1 : Circle) = c :=
    hc (-1) ⟨by rw [preimage_doubleCircle]; simp, (doubleCircle_eq_iff 3 Nat.one_le_ofNat _).2
      (Or.inr rfl)⟩
  exact circle_one_ne_neg_one (h1.trans h2.symm)

/-- **Non-example: a disc which is not small.** The disc of radius `2` about the point `(4, 0)`
of the round circle run twice contains the whole circle, so the two passages through that point
lie in one component: the disc is not small, and it cuts out no strand. -/
theorem not_isStrand_doubleCircle_large (K : Set Circle) :
    ¬ IsStrand (𝓡∂ 2) ∅ (fun _ : Unit => 𝓡 1) (fun _ => doubleCircle 3 Nat.one_le_ofNat)
      (doubleCircle 3 Nat.one_le_ofNat 1)
      {q : EuclideanHalfSpace 2 | dist q.val (doubleCircle 3 Nat.one_le_ofNat 1).val ≤ 2} () K :=
  fun h => by
    have h1 := h.2.2.2.1 () 1 rfl (-1) (by
      rw [preimage_doubleCircle_two, connectedComponentIn_univ,
        PreconnectedSpace.connectedComponent_eq_univ]
      exact mem_univ _) ((doubleCircle_eq_iff 3 Nat.one_le_ofNat _).2 (Or.inr rfl))
    exact circle_one_ne_neg_one h1.symm

end DoubleCircle

section Link

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- The vector space of the closed half-plane has dimension two. -/
theorem fact_finrank_halfPlane : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨by simp⟩

attribute [local instance] fact_finrank_halfPlane

open HomotopicMulticurves

open Classical in
/-- **Link with `Skein.multicurveStrands`.** Let `X` be a finite collection of parametrised arcs
of `Skein.HomotopicMulticurves.MarkedCurve` in a surface whose marked points lie on the boundary.
The set `multicurveStrands X p` consists of the pairs of a member of `X` and a parameter in
`[0, 1]` at which that member passes through `p`. For every small closed coordinate disc about
`p`, sending such a pair to the component of the parameter in the part of the member over the
disc is a bijection from this set to the strands near `p` of the family of the members of `X`,
restricted to `[0, 1]`. -/
theorem bijOn_multicurveStrands {B : Set F} (X : Multiset (MarkedCurve (𝓡∂ 2) F B))
    (hX : ∀ c ∈ X, c.loop = false) (S : MarkedSurface F B) {p : F} {D : Set F}
    (hD : IsCoordinateDisc (𝓡∂ 2) p D)
    (hsmall : ∀ (o : X) (c : Icc (0 : ℝ) 1), o.1.toFun c = p →
      ∀ c' ∈ connectedComponentIn ((fun t : Icc (0 : ℝ) 1 => o.1.toFun t) ⁻¹' D) c,
        o.1.toFun c' = p → c' = c) :
    BijOn (fun s : X × ℝ => (⟨s.1, connectedComponentIn
        ((fun t : Icc (0 : ℝ) 1 => s.1.1.toFun t) ⁻¹' D) (projIcc 0 1 zero_le_one s.2)⟩ :
        Σ _ : X, Set (Icc (0 : ℝ) 1)))
      (multicurveStrands X p)
      {s | IsStrand (𝓡∂ 2) B (fun _ : X => 𝓡∂ 1)
        (fun (o : X) (t : Icc (0 : ℝ) 1) => o.1.toFun t) p D s.1 s.2} := by
  have hcurve : ∀ o : X, IsCurve (𝓡∂ 2) B (𝓡∂ 1)
      (fun t : Icc (0 : ℝ) 1 => o.1.toFun t) := fun o =>
    (HomotopicMulticurvesSanity.isCurve_iff_exists_arc S _).2
      ⟨o.1, hX o.1 Multiset.coe_mem, fun _ => rfl⟩
  have hparams : ∀ o : X, MarkedCurve.params o.1.loop = Icc 0 1 := fun o => by
    have h : o.1.loop = false := hX o.1 Multiset.coe_mem
    simp [MarkedCurve.params, h]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨o, t⟩ ⟨ht, htp⟩
    rw [hparams] at ht
    refine ⟨by simp, hcurve, hD, hsmall, projIcc 0 1 zero_le_one t, ?_, rfl⟩
    change o.1.toFun (projIcc 0 1 zero_le_one t) = p
    rw [projIcc_of_mem _ ht]
    exact htp
  · rintro ⟨o, t⟩ ⟨ht, htp⟩ ⟨o', t'⟩ ⟨ht', htp'⟩ h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
    rw [hparams] at ht ht'
    have h3 : connectedComponentIn ((fun t : Icc (0 : ℝ) 1 => o.1.toFun t) ⁻¹' D)
        (projIcc 0 1 zero_le_one t) =
        connectedComponentIn ((fun t : Icc (0 : ℝ) 1 => o.1.toFun t) ⁻¹' D)
          (projIcc 0 1 zero_le_one t') := eq_of_heq h2
    have hp : o.1.toFun (projIcc 0 1 zero_le_one t) = p := by
      rw [projIcc_of_mem _ ht]
      exact htp
    have hp' : o.1.toFun (projIcc 0 1 zero_le_one t') = p := by
      rw [projIcc_of_mem _ ht']
      exact htp'
    have hmem : projIcc 0 1 zero_le_one t' ∈
        connectedComponentIn ((fun t : Icc (0 : ℝ) 1 => o.1.toFun t) ⁻¹' D)
          (projIcc 0 1 zero_le_one t) := by
      rw [h3]
      refine mem_connectedComponentIn ?_
      rw [mem_preimage, hp']
      exact mem_of_isCoordinateDisc hD
    have h4 := congrArg Subtype.val (hsmall o _ hp _ hmem hp')
    rw [projIcc_of_mem _ ht, projIcc_of_mem _ ht'] at h4
    rw [show t = t' from h4.symm]
  · rintro ⟨o, K⟩ hK
    have hK' : IsStrand (𝓡∂ 2) B (fun _ : X => 𝓡∂ 1)
        (fun (o : X) (t : Icc (0 : ℝ) 1) => o.1.toFun t) p D o K := hK
    obtain ⟨c, hc, rfl⟩ := hK'.2.2.2.2
    refine ⟨(o, (c : ℝ)), ⟨by rw [hparams]; exact c.2, hc⟩, ?_⟩
    simp only [projIcc_val]

end Link

end Skein.MulticurveStrandSanity
