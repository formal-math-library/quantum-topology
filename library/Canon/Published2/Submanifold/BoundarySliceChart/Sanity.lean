import Canon.Knot.Seifert
import Canon.Lemmas.Knot.Flattening
import Canon.Lemmas.Knot.HalfTwistBand
import Canon.Published2.Submanifold.BoundarySliceChart
import Canon.Published2.Submanifold.SliceChart

/-!
# Tests of boundary slice charts

* Examples: a half-slice; the region above a parabola; the half of a parabolic cylinder; the band
  with half a twist around the points of its boundary.
* Non-examples: an open half-space has no boundary slice chart at a point of its frontier, and a
  quadrant of the plane has none around its corner.
* Properties: the coordinates are smooth; `S` is closed in the domain of the chart; each boundary
  point is the limit of points of `S` off the boundary; a plane has no boundary points; the charts
  of a surface with boundary curve in a 3-manifold are those of `Knot.IsSurfaceWithEdgeAt`.
-/

namespace Published2.Submanifold.BoundarySliceChart.Sanity

open Set Topology
open scoped ContDiff Manifold

/-- The change of coordinates of `ℝⁿ` that subtracts from the coordinate `j` the square of the
coordinate `k`. -/
private noncomputable def shear {n : ℕ} {j k : Fin n} (h : k ≠ j) :
    EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun x := x - x k ^ 2 • EuclideanSpace.single j (1 : ℝ)
  invFun x := x + x k ^ 2 • EuclideanSpace.single j (1 : ℝ)
  left_inv x := by simp [h]
  right_inv x := by simp [h]

private theorem shear_mem_maximalAtlas {n : ℕ} {j k : Fin n} (h : k ≠ j) :
    (shear h).toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n)) := by
  have hk : ContDiff ℝ ∞
      fun x : EuclideanSpace ℝ (Fin n) => x k ^ 2 • EuclideanSpace.single j (1 : ℝ) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.pow 2).smul contDiff_const
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · exact (contDiff_id.sub hk).contMDiff.contMDiffOn
  · exact (contDiff_id.add hk).contMDiff.contMDiffOn

/-- Example.  The identity is a boundary slice chart of the half-space where the coordinate `j` is
not negative. -/
theorem isBoundarySliceChart_halfSpace {n : ℕ} (j : Fin n) :
    IsBoundarySliceChart (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n)))
      {y | 0 ≤ y j} j ∅ :=
  ⟨StructureGroupoid.id_mem_maximalAtlas _, notMem_empty j, fun x _ => by simp⟩

/-- Example.  The identity is a boundary slice chart of each half-slice. -/
theorem isBoundarySliceChart_refl {n : ℕ} {j : Fin n} {A : Set (Fin n)} (hj : j ∉ A) :
    IsBoundarySliceChart (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n)))
      {y | 0 ≤ y j ∧ ∀ i ∈ A, y i = 0} j A :=
  ⟨StructureGroupoid.id_mem_maximalAtlas _, hj, fun _ _ => Iff.rfl⟩

/-- Example.  One boundary slice chart covers the region above a parabola. -/
theorem exists_isBoundarySliceChart_parabola :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      e.source = univ ∧ IsBoundarySliceChart e {y | y 0 ^ 2 ≤ y 1} 1 ∅ := by
  have h : (0 : Fin 2) ≠ 1 := by decide
  exact ⟨_, rfl, shear_mem_maximalAtlas h, notMem_empty 1, fun x _ => by simp [shear]⟩

/-- Example.  The half of a parabolic cylinder, with the parabola that bounds it. -/
theorem exists_isBoundarySliceChartOfPair_cylinder :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      e.source = univ ∧ IsBoundarySliceChartOfPair e {y | y 2 = y 0 ^ 2 ∧ 0 ≤ y 1}
        {y | y 2 = y 0 ^ 2 ∧ y 1 = 0} 1 {2} := by
  have h : (0 : Fin 3) ≠ 2 := by decide
  refine ⟨_, rfl, ⟨shear_mem_maximalAtlas h, by simp, fun x _ => ?_⟩, fun x _ => ?_⟩
  · simp [shear, sub_eq_zero, and_comm]
  · have := fun h : x 1 = 0 => h.ge
    simp [shear]
    tauto

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {S B : Set M} {j : Fin n}
  {A : Set (Fin n)}

/-- Property.  The coordinates of a boundary slice chart are smooth functions. -/
theorem contMDiffOn_apply [IsManifold (𝓡 n) ∞ M] (h : IsBoundarySliceChart e S j A) (i : Fin n) :
    ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (fun x => e x i) e.source :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp_contMDiffOn
    (contMDiffOn_of_mem_maximalAtlas h.mem_maximalAtlas)

/-- Link.  Where the coordinate `j` is positive, a boundary slice chart is a slice chart. -/
theorem isSliceChart_restr [IsManifold (𝓡 n) ∞ M] (h : IsBoundarySliceChart e S j A) :
    IsSliceChart (e.restr {x | x ∈ e.source ∧ 0 < e x j}) S A := by
  have ho : IsOpen {x | x ∈ e.source ∧ 0 < e x j} :=
    e.isOpen_inter_preimage (s := {y | 0 < y j}) (isOpen_lt continuous_const (by fun_prop))
  refine ⟨restr_mem_maximalAtlas _ h.mem_maximalAtlas ho, fun x hx => ?_⟩
  rw [e.restr_source, ho.interior_eq] at hx
  simp [h.mem_iff x hx.1, hx.2.2.le]

/-- Property.  The subset is closed in the domain of a boundary slice chart. -/
theorem mem_of_mem_closure (h : IsBoundarySliceChart e S j A) {x : M} (hx : x ∈ e.source)
    (hS : x ∈ closure S) : x ∈ S := by
  have h1 : IsClosed {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y j ∧ ∀ i ∈ A, y i = 0} := by
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_biInter fun i _ => isClosed_eq (by fun_prop) continuous_const)
  have h2 : e.IsImage S {y | 0 ≤ y j ∧ ∀ i ∈ A, y i = 0} := fun y hy => (h.mem_iff y hy).symm
  have h3 := (h2.closure hx).2 hS
  rw [h1.closure_eq] at h3
  exact (h2 hx).1 h3

/-- Non-example.  An open half-space has no boundary slice chart at a point of its frontier. -/
theorem not_isBoundarySliceChart_open {i : Fin n}
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (he : 0 ∈ e.source) : ¬ IsBoundarySliceChart e {y | 0 < y i} j A := by
  intro h
  have h1 : (0 : EuclideanSpace ℝ (Fin n)) ∈ closure {y | 0 < y i} := by
    rw [closure_open_halfSpace]
    exact le_refl (0 : ℝ)
  exact lt_irrefl (0 : ℝ) (mem_of_mem_closure h he h1)

/-- Property.  The restriction of a boundary slice chart to an open set is a boundary slice
chart. -/
theorem isBoundarySliceChart_restr (h : IsBoundarySliceChart e S j A) {U : Set M} (hU : IsOpen U) :
    IsBoundarySliceChart (e.restr U) S j A :=
  ⟨restr_mem_maximalAtlas _ h.mem_maximalAtlas hU, h.notMem, fun x hx =>
    h.mem_iff x (by rw [e.restr_source] at hx; exact hx.1)⟩

/-- Property.  In each neighbourhood of a point of `S` where the coordinate `j` vanishes there are
points of `S` where it is positive. -/
theorem exists_pos (h : IsBoundarySliceChart e S j A) {x : M} (hx : x ∈ e.source) (hS : x ∈ S)
    {U : Set M} (hU : U ∈ 𝓝 x) : ∃ y ∈ U ∩ S, 0 < e y j := by
  let c : ℝ → EuclideanSpace ℝ (Fin n) := fun t => e x + t • EuclideanSpace.single j 1
  have hc : Filter.Tendsto c (𝓝[>] 0) (𝓝 (e x)) := by
    have : Continuous c := by fun_prop
    simpa [c] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 := (e.tendsto_symm hx).comp hc
  obtain ⟨t, ht, htU, ht0⟩ := ((hc.eventually (e.open_target.mem_nhds (e.map_source hx))).and
    ((h1.eventually hU).and self_mem_nhdsWithin)).exists
  have hS' := (h.mem_iff x hx).1 hS
  have hj : e (e.symm (c t)) j = e x j + t := by
    rw [e.right_inv ht]
    simp [c]
  refine ⟨e.symm (c t), ⟨htU, (h.mem_iff _ (e.map_target ht)).2 ⟨?_, fun i hi => ?_⟩⟩, ?_⟩
  · rw [hj]
    exact add_nonneg hS'.1 (le_of_lt ht0)
  · rw [e.right_inv ht]
    have : i ≠ j := fun hij => h.notMem (hij ▸ hi)
    simp [c, hS'.2 i hi, this]
  · rw [hj]
    exact add_pos_of_nonneg_of_pos hS'.1 ht0

/-- Property.  In each neighbourhood of a boundary point there are points of `S` off the
boundary. -/
theorem exists_notMem_boundary (h : IsBoundarySliceChartOfPair e S B j A) {x : M}
    (hx : x ∈ e.source) (hB : x ∈ B) {U : Set M} (hU : U ∈ 𝓝 x) : ∃ y ∈ U ∩ S, y ∉ B := by
  obtain ⟨y, ⟨⟨hyU, hye⟩, hyS⟩, hy⟩ := exists_pos h.toIsBoundarySliceChart hx
    ((h.mem_boundary_iff x hx).1 hB).1 (Filter.inter_mem hU (e.open_source.mem_nhds hx))
  exact ⟨y, ⟨hyU, hyS⟩, fun hyB => hy.ne' ((h.mem_boundary_iff y hye).1 hyB).2⟩

/-- Property.  For a surface in a 3-manifold these are the charts of `Knot.IsSurfaceWithEdgeAt`. -/
theorem isSurfaceWithEdgeAt_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {F C : Set M} {p : M} :
    Knot.IsSurfaceWithEdgeAt F C p ↔
      ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
        p ∈ e.source ∧ IsBoundarySliceChartOfPair e F C 1 {0} := by
  constructor
  · rintro ⟨e, he, hp, hF, hC⟩
    have h1 : ∀ x ∈ e.source, x ∈ F ↔ e x 0 = 0 ∧ 0 ≤ e x 1 :=
      fun x hx => (OpenPartialHomeomorph.IsImage.of_image_eq hF hx).symm
    have h2 : ∀ x ∈ e.source, x ∈ C ↔ e x 0 = 0 ∧ e x 1 = 0 :=
      fun x hx => (OpenPartialHomeomorph.IsImage.of_image_eq hC hx).symm
    refine ⟨e, hp, ⟨he, by simp, fun x hx => ?_⟩, fun x hx => ?_⟩
    · rw [h1 x hx]
      simp [and_comm]
    · rw [h1 x hx, h2 x hx, and_assoc]
      exact and_congr_right fun _ => ⟨fun h => ⟨h.ge, h⟩, fun h => h.2⟩
  · rintro ⟨e, hp, h⟩
    refine ⟨e, h.mem_maximalAtlas, hp, OpenPartialHomeomorph.IsImage.image_eq fun x hx => ?_,
      OpenPartialHomeomorph.IsImage.image_eq fun x hx => ?_⟩
    · rw [h.mem_iff x hx]
      simp [and_comm]
    · rw [h.mem_boundary_iff x hx, h.mem_iff x hx]
      simp only [mem_singleton_iff, forall_eq, mem_ofPred_eq]
      exact ⟨fun h => ⟨⟨h.2.ge, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

/-- Example.  Around each point of its boundary knot the band with half a twist has a boundary slice
chart, which carries the point to the edge of the half-plane. -/
theorem exists_isBoundarySliceChart_halfTwistBand {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ Knot.halfTwistKnot.carrier) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      IsBoundarySliceChart e Knot.halfTwistBand 1 {0} ∧ p ∈ e.source ∧ e p 1 = 0 := by
  rw [Knot.carrier_halfTwistKnot] at hp
  obtain ⟨e, hpe, h⟩ := isSurfaceWithEdgeAt_iff.1 (Knot.isSurfaceWithEdgeAt_halfTwistBand hp.1 hp.2)
  exact ⟨e, h.toIsBoundarySliceChart, hpe, ((h.mem_boundary_iff p hpe).1 hp).2⟩

/-- Property.  A boundary slice chart for the plane `x₂ = 0` of `ℝ³` carries no point of the plane
to the edge: the plane has no boundary. -/
theorem pos_of_isBoundarySliceChart_plane
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (h : IsBoundarySliceChart e {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0} 1 {0})
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ e.source) (h2 : p 2 = 0) : 0 < e p 1 := by
  refine lt_of_le_of_ne ((h.mem_iff p hp).1 h2).1 fun he => ?_
  obtain ⟨d, d'⟩ := Knot.differentiableAt_of_mem_maximalAtlas h.1 hp
  refine Knot.false_of_chart_coordPlane_halfPlane e hp d d' he.symm 2 ?_
  filter_upwards [e.open_source.mem_nhds hp] with y hy hy2
  obtain ⟨g1, g0⟩ := (h.mem_iff y hy).1 (hy2.trans h2)
  exact ⟨g0 0 rfl, g1⟩

/-- Non-example.  The quadrant `x₀, x₁ ≥ 0` of the plane has no boundary slice chart around its
corner. -/
theorem not_isBoundarySliceChart_quadrant
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))}
    (h0 : 0 ∈ e.source) :
    ¬ IsBoundarySliceChart e {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1} 0 ∅ := by
  intro h
  obtain ⟨h1, h2⟩ := (IsManifold.mem_maximalAtlas_iff_contMDiffOn e).1 h.1
  rw [contMDiffOn_iff_contDiffOn] at h1 h2
  have ht := e.map_source h0
  have d2 := ((h2.differentiableOn (by simp)).differentiableAt
    (e.open_target.mem_nhds ht)).hasFDerivAt
  have hi := Knot.injective_of_hasFDerivAt_of_eventually_leftInverse d2
    (by rw [e.left_inv h0]; exact ((h1.differentiableOn (by simp)).differentiableAt
      (e.open_source.mem_nhds h0)).hasFDerivAt) (e.eventually_right_inverse ht)
  have hl : ∀ᶠ t : ℝ in 𝓝 0, e 0 + t • EuclideanSpace.single 1 1 ∈ e.target := by
    refine ContinuousAt.eventually_mem (f := fun t : ℝ => e 0 + t • EuclideanSpace.single 1 1)
      (by fun_prop) ?_
    simpa using e.open_target.mem_nhds ht
  have hq := ((h.mem_iff 0 h0).1 ⟨le_rfl, le_rfl⟩).1
  have hz : ∀ j : Fin 2, fderiv ℝ e.symm (e 0) (EuclideanSpace.single 1 1) j = 0 := fun j => by
    refine Knot.fderiv_apply_eq_zero_of_eventually_le
      (g := fun y => e.symm y j)
      (g' := (EuclideanSpace.proj j).comp (fderiv ℝ e.symm (e 0)))
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp _ d2) (hl.mono fun t htt => ?_)
    have hm := (h.mem_iff _ (e.map_target htt)).2 (by
      rw [e.right_inv htt]
      simpa using hq)
    change e.symm (e 0) j ≤ _
    rw [e.left_inv h0]
    fin_cases j
    · exact hm.1
    · exact hm.2
  have hzero : fderiv ℝ e.symm (e 0) (EuclideanSpace.single 1 1) = 0 := PiLp.ext hz
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) (hi (hzero.trans (map_zero _).symm))
  simp at this

end Published2.Submanifold.BoundarySliceChart.Sanity
