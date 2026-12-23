/-
The coordinates of a triangulation near a point.
-/
import Canon.Trisection.Proofs.ChainMail.Velocity

/-!
# The coordinates of a triangulation near a point

At a point the velocities of the simplices there fit into one map `Λ`, positively homogeneous,
Lipschitz and injective, linear on the directions of each simplex.  Near the point the coordinates
read in the chart are `Λ` after a map which differs from the identity by a function of small
Lipschitz constant.

## Main definitions

* `HandleCalculus.ChainMail.IsConeDirection`: the directions from a point into a closed simplex;
* `HandleCalculus.ChainMail.chartCoord`: the coordinates read in the chart at a point;
* `HandleCalculus.ChainMail.IsStarModel`: the map of the velocities.

## Main results

* `HandleCalculus.ChainMail.norm_sub_le_of_forall_piece`: bounds on closed pieces of a convex set.
* `HandleCalculus.ChainMail.exists_isStarModel`.
-/

open Set Filter Function Topology AbstractSimplicialComplex Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.ChainMail

/-- The model of four-space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The vector `d` points from `a` into the closed simplex `j`. -/
structure IsConeDirection {ι : Type*} [Fintype ι] (j : Finset ι) (a d : ι → ℝ) : Prop where
  /-- It is supported in the simplex. -/
  eq_zero : ∀ i, i ∉ j → d i = 0
  /-- The sum of the coordinates is kept. -/
  sum_eq : ∑ i, d i = 0
  /-- The vanishing coordinates do not decrease. -/
  nonneg : ∀ i, a i = 0 → 0 ≤ d i

/-- Small multiples of a direction into a simplex lead into it. -/
theorem IsConeDirection.eventually_mem {ι : Type*} [Fintype ι] {j : Finset ι} {a d : ι → ℝ}
    (h : IsConeDirection j a d) (ha : a ∈ closedFace j) :
    ∀ᶠ t in 𝓝[≥] (0 : ℝ), a + t • d ∈ closedFace j := by
  have hall : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ i, 0 ≤ a i + t * d i := by
    refine eventually_all.2 fun i => ?_
    rcases (ha.1.1 i).eq_or_lt with h0 | h0
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
      rw [← h0, zero_add]
      exact mul_nonneg ht (h.nonneg i h0.symm)
    · have hc : Continuous fun t : ℝ => a i + t * d i := by fun_prop
      exact ((hc.tendsto' 0 (a i) (by simp)).eventually (lt_mem_nhds h0)).filter_mono
        nhdsWithin_le_nhds |>.mono fun t ht => ht.le
  classical
  filter_upwards [hall] with t ht
  exact TriangulationB.add_mem_closedFace ha (fun i hi => by simp [h.eq_zero i hi])
    (by simp [← Finset.mul_sum, h.sum_eq]) fun i _ => ht i

/-- A function which is Lipschitz with one constant on each of finitely many closed sets is so on
a convex set which they cover. -/
theorem norm_sub_le_of_forall_piece {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] {κ : Type*} [Finite κ] {f : E → F} {s : Set E} (hs : Convex ℝ s)
    {K : κ → Set E} (hK : ∀ i, IsClosed (K i)) (hcov : s ⊆ ⋃ i, K i) {C : ℝ}
    (hf : ∀ i, ∀ x ∈ K i, ∀ y ∈ K i, x ∈ s → y ∈ s → ‖f x - f y‖ ≤ C * ‖x - y‖) {x y : E}
    (hx : x ∈ s) (hy : y ∈ s) : ‖f y - f x‖ ≤ C * ‖y - x‖ := by
  set γ : ℝ → E := fun t => x + t • (y - x)
  have hγ : Continuous γ := by fun_prop
  have hγs : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s := fun t ht => hs.add_smul_sub_mem hx hy ht
  set g : ℝ → F := f ∘ γ
  set L := C * ‖y - x‖
  set P : κ → Set ℝ := fun i => γ ⁻¹' K i ∩ Icc 0 1
  have hP : ∀ i, IsClosed (P i) := fun i => ((hK i).preimage hγ).inter isClosed_Icc
  have hg : ∀ i, ∀ a ∈ P i, ∀ b ∈ P i, ‖g a - g b‖ ≤ L * |a - b| := fun i a ha b hb => by
    refine (hf i _ ha.1 _ hb.1 (hγs a ha.2) (hγs b hb.2)).trans_eq ?_
    rw [show γ a - γ b = (a - b) • (y - x) by simp only [γ, add_sub_add_left_eq_sub, sub_smul],
      norm_smul, Real.norm_eq_abs]
    ring
  have hcI : Icc (0 : ℝ) 1 ⊆ ⋃ i, P i := fun t ht => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (hγs t ht))
    exact mem_iUnion.2 ⟨i, hi, ht⟩
  have hgc : ContinuousOn g (Icc 0 1) := by
    refine ((locallyFinite_of_finite P).continuousOn_iUnion hP fun i => ?_).mono hcI
    exact (LipschitzOnWith.of_dist_le' (K := L) fun a ha b hb => by
      rw [dist_eq_norm, Real.dist_eq]; exact hg i a ha b hb).continuousOn
  have hA : IsClosed ({t | ‖g t - g 0‖ ≤ L * t} ∩ Icc 0 1) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le (hgc.sub continuousOn_const).norm
      (continuousOn_const.mul continuousOn_id)
  have h1 : (1 : ℝ) ∈ {t | ‖g t - g 0‖ ≤ L * t} := by
    refine hA.Icc_subset_of_forall_exists_gt (by simp) ?_ ⟨zero_le_one, le_rfl⟩
    rintro a ⟨ha, ha0, ha1⟩ b (hab : a < b)
    have hev : ∀ᶠ t in 𝓝[>] a, t ∈ Ioc a (min b 1) :=
      Ioc_mem_nhdsGT (lt_min hab ha1)
    obtain ⟨i, hi⟩ : ∃ i, ∃ᶠ t in 𝓝[>] a, t ∈ P i := by
      by_contra hcon
      push Not at hcon
      obtain ⟨t, ht, htI⟩ := ((eventually_all.2 hcon).and hev).exists
      obtain ⟨i, hi⟩ := mem_iUnion.1
        (hcI ⟨ha0.trans htI.1.le, htI.2.trans (min_le_right _ _)⟩)
      exact ht i hi
    have hai : a ∈ P i := (hP i).mem_of_frequently_of_tendsto hi
      (tendsto_id.mono_right nhdsWithin_le_nhds)
    obtain ⟨t, hti, htI⟩ := (hi.and_eventually hev).exists
    refine ⟨t, ?_, htI.1, htI.2.trans (min_le_left _ _)⟩
    have h := hg i t hti a hai
    rw [abs_of_pos (sub_pos.2 htI.1)] at h
    calc ‖g t - g 0‖ ≤ ‖g t - g a‖ + ‖g a - g 0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ L * (t - a) + L * a := add_le_add h ha
      _ = L * t := by ring
  simpa [g, γ, L] using h1

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {T : TriangulationB M}
  {W : Finset (Fin T.numVertices) → M → E4 →L[ℝ] (Fin T.numVertices → ℝ)}

/-- The coordinates read in the chart at `y₀`. -/
def chartCoord (T : TriangulationB M) (y₀ : M) (u : E4) : Fin T.numVertices → ℝ :=
  coord T ((extChartAt (𝓡 4) y₀).symm u)

/-- The map `Λ` gives the velocities at `y₀` of all simplices there, and near it the coordinates
are `Λ` after a map close to the identity. -/
structure IsStarModel (W : Finset (Fin T.numVertices) → M → E4 →L[ℝ] (Fin T.numVertices → ℝ))
    (y₀ : M) (Λ : E4 → Fin T.numVertices → ℝ) : Prop where
  /-- It is Lipschitz. -/
  lipschitz : ∃ C > (0 : ℝ), ∀ v w, ‖Λ v - Λ w‖ ≤ C * ‖v - w‖
  /-- It is injective. -/
  injective : Injective Λ
  /-- Every value is the velocity in a simplex into which it points. -/
  exists_top : ∀ v, ∃ j, IsTop T j ∧ coord T y₀ ∈ closedFace j ∧ W j y₀ v = Λ v ∧
    IsConeDirection j (coord T y₀) (Λ v)
  /-- Velocities pointing into their simplices are values. -/
  eq_of_cone : ∀ j, IsTop T j → coord T y₀ ∈ closedFace j → ∀ v,
    IsConeDirection j (coord T y₀) (W j y₀ v) → Λ v = W j y₀ v
  /-- The coordinates are the map after a map close to the identity. -/
  approx : ∀ η > (0 : ℝ), ∃ r > (0 : ℝ), ∃ f : E4 → E4,
    Metric.closedBall (extChartAt (𝓡 4) y₀ y₀) r ⊆ (extChartAt (𝓡 4) y₀).target ∧
    f (extChartAt (𝓡 4) y₀ y₀) = 0 ∧
    (∀ u ∈ Metric.closedBall (extChartAt (𝓡 4) y₀ y₀) r,
      ∀ u' ∈ Metric.closedBall (extChartAt (𝓡 4) y₀ y₀) r, ‖f u - f u'‖ ≤ η * ‖u - u'‖) ∧
    ∀ u ∈ Metric.closedBall (extChartAt (𝓡 4) y₀ y₀) r,
      chartCoord T y₀ u = coord T y₀ + Λ (u - extChartAt (𝓡 4) y₀ y₀ - f u)

omit [IsManifold (𝓡 4) ∞ M] in
/-- The map is positively homogeneous. -/
theorem IsStarModel.map_smul {y₀ : M} {Λ : E4 → Fin T.numVertices → ℝ}
    (h : IsStarModel W y₀ Λ) {t : ℝ} (ht : 0 ≤ t) (v : E4) : Λ (t • v) = t • Λ v := by
  obtain ⟨j, hj, hy, hv, hc⟩ := h.exists_top v
  have hd : W j y₀ (t • v) = t • Λ v := ((W j y₀).map_smul t v).trans (congrArg (t • ·) hv)
  refine (h.eq_of_cone j hj hy _ ?_).trans hd
  rw [hd]
  refine ⟨fun i hi => ?_, ?_, fun i hi => ?_⟩
  · simp [hc.eq_zero i hi]
  · simp [← Finset.mul_sum, hc.sum_eq]
  · simpa using mul_nonneg ht (hc.nonneg i hi)

omit [IsManifold (𝓡 4) ∞ M] in
/-- A vector of the directions of the carrier moves the values by that direction. -/
theorem IsStarModel.map_add_carrier {y₀ : M} {Λ : E4 → Fin T.numVertices → ℝ}
    (h : IsStarModel W y₀ Λ) {V : E4} {d : Fin T.numVertices → ℝ}
    (hd : ∀ i, coord T y₀ i = 0 → d i = 0) (hsum : ∑ i, d i = 0)
    (hV : ∀ j, IsTop T j → coord T y₀ ∈ closedFace j → W j y₀ V = d) (v : E4) :
    Λ (v + V) = Λ v + d := by
  obtain ⟨j, hj, hy, hv, hc⟩ := h.exists_top v
  have he : W j y₀ (v + V) = Λ v + d := by rw [map_add, hv, hV j hj hy]
  refine (h.eq_of_cone j hj hy _ ?_).trans he
  rw [he]
  refine ⟨fun i hi => ?_, ?_, fun i hi => ?_⟩
  · simp [hc.eq_zero i hi, hd i (hy.2 i hi)]
  · simp [Finset.sum_add_distrib, hc.sum_eq, hsum]
  · simpa [hd i hi] using hc.nonneg i hi

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] in
/-- The coordinates separate points. -/
theorem injective_coord (T : TriangulationB M) : Injective (coord T) := fun _ _ h =>
  T.toHomeomorph.symm.injective (Subtype.ext h)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] in
/-- Every point of a closed simplex is the coordinate of a point, near one nearby. -/
theorem exists_coord_near (T : TriangulationB M) (y₀ : M) {j : Finset (Fin T.numVertices)}
    (hj : IsTop T j) :
    ∃ pt : (Fin T.numVertices → ℝ) → M, (∀ a ∈ closedFace j, coord T (pt a) = a) ∧
      (coord T y₀ ∈ closedFace j →
        Tendsto pt (𝓝[closedFace j] (coord T y₀)) (𝓝 y₀)) := by
  classical
  set a₀ := coord T y₀
  let pt : (Fin T.numVertices → ℝ) → M := fun a =>
    if h : a ∈ T.complex.stdRealization then T.toHomeomorph ⟨a, h⟩ else y₀
  have hsub : closedFace j ⊆ T.complex.stdRealization := closedFace_subset_realization _ hj.1
  have hpt : ∀ a (h : a ∈ T.complex.stdRealization), pt a = T.toHomeomorph ⟨a, h⟩ :=
    fun a h => dif_pos h
  refine ⟨pt, fun a ha => ?_, fun h₀ => ?_⟩
  · show (T.toHomeomorph.symm (pt a)).1 = a
    rw [hpt a (hsub ha), Homeomorph.symm_apply_apply]
  have hc : ContinuousWithinAt pt T.complex.stdRealization a₀ := by
    rw [continuousWithinAt_iff_continuousAt_domRestrict _ (hsub h₀)]
    exact T.toHomeomorph.continuous.continuousAt.congr
      (Eventually.of_forall fun a => (hpt a.1 a.2).symm)
  have he : pt a₀ = y₀ :=
    (hpt a₀ (hsub h₀)).trans (T.toHomeomorph.apply_symm_apply y₀)
  simpa [ContinuousWithinAt, he] using hc.mono hsub

/-- **The model of the coordinates near a point.** -/
theorem exists_isStarModel (hT : T.IsOfClass (𝓡 4) 1) (hW : IsVelocity T W) (y₀ : M) :
    ∃ Λ, IsStarModel W y₀ Λ := by
  classical
  set φ := extChartAt (𝓡 4) y₀
  set u₀ := φ y₀ with hu₀
  set a₀ := coord T y₀ with ha₀
  set g := chartCoord T y₀ with hgdef
  set J := {j : Finset (Fin T.numVertices) // IsTop T j ∧ a₀ ∈ closedFace j}
  have hg₀ : g u₀ = a₀ := congrArg (coord T) (extChartAt_to_inv y₀)
  -- every vector has a bound by its velocity
  obtain ⟨κ, hκ, hκb⟩ : ∃ κ > (0 : ℝ), ∀ j : J, ∀ v, ‖v‖ ≤ κ * ‖W j.1 y₀ v‖ := by
    choose Kc _ hKc using fun j : J => LinearMap.exists_antilipschitzWith (W j.1 y₀).toLinearMap
      (LinearMap.ker_eq_bot.2 (hW.bijective y₀ j.1 j.2.1 j.2.2).1)
    refine ⟨∑ j, (Kc j : ℝ) + 1, by positivity, fun j v => ?_⟩
    have h : ‖v‖ ≤ (Kc j : ℝ) * ‖W j.1 y₀ v‖ := by
      simpa [dist_eq_norm] using (hKc j).le_mul_dist v 0
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith [Finset.single_le_sum (f := fun j => (Kc j : ℝ)) (fun j _ => (Kc j).2)
      (Finset.mem_univ j)]
  -- the pieces of a small ball and the estimates on them
  have hnear : ∀ η > (0 : ℝ), ∃ r > (0 : ℝ), Metric.closedBall u₀ r ⊆ φ.target ∧
      (∀ u ∈ Metric.closedBall u₀ r, ∃ j : J, g u ∈ closedFace j.1) ∧
      ∀ j : J, ∀ u ∈ Metric.closedBall u₀ r, ∀ u' ∈ Metric.closedBall u₀ r,
        g u ∈ closedFace j.1 → g u' ∈ closedFace j.1 →
          ‖g u - g u' - W j.1 y₀ (u - u')‖ ≤ η * ‖u - u'‖ := by
    intro η hη
    have hop : ∀ᶠ u in 𝓝 u₀, u ∈ φ.target :=
      (isOpen_extChartAt_target y₀).mem_nhds (mem_extChartAt_target y₀)
    have hsy : Tendsto φ.symm (𝓝 u₀) (𝓝 y₀) := by
      have := (continuousAt_extChartAt_symm (I := 𝓡 4) y₀).tendsto
      rwa [extChartAt_to_inv] at this
    have htop : ∀ᶠ u in 𝓝 u₀, ∃ j : J, g u ∈ closedFace j.1 := by
      have hgt : Tendsto g (𝓝 u₀) (𝓝 a₀) := ((continuous_coord T).tendsto y₀).comp hsy
      have hall : ∀ᶠ u in 𝓝 u₀, ∀ j : Finset (Fin T.numVertices),
          g u ∈ closedFace j → a₀ ∈ closedFace j := by
        refine eventually_all.2 fun j => ?_
        by_cases h : a₀ ∈ closedFace j
        · exact Eventually.of_forall fun _ _ => h
        · exact (hgt.eventually ((isClosed_closedFace j).isOpen_compl.mem_nhds h)).mono
            fun u hu h' => absurd h' hu
      filter_upwards [hall] with u hu
      obtain ⟨s, hs, hgs⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm (φ.symm u)).2
      obtain ⟨t, ht, htc, hst⟩ := hT.exists_top_superset
        (fun _ => BoundarylessManifold.isInteriorPoint) hs
      have hgt' : g u ∈ closedFace t := closedFace_mono hst hgs
      exact ⟨⟨t, ⟨ht, by rw [htc, finrank_euclideanSpace_fin]⟩, hu t hgt'⟩, hgt'⟩
    have hU : ∀ j : J, ∃ U ∈ 𝓝 y₀, ∀ y ∈ U, ∀ y' ∈ U, coord T y ∈ closedFace j.1 →
        coord T y' ∈ closedFace j.1 →
        ‖coord T y - coord T y' - W j.1 y₀ (φ y - φ y')‖ ≤ η * ‖φ y - φ y'‖ := fun j => by
      obtain ⟨A, -, hA, hs⟩ := hW.chart y₀ j.1 j.2.1 j.2.2
      have e : A y₀ = W j.1 y₀ := by
        refine ContinuousLinearMap.ext fun V => ?_
        have h := hA.self_of_nhdsWithin j.2.2 V
        rw [mfderiv_extChartAt_self] at h
        exact h.symm
      rw [← e]
      exact hs η hη
    choose U hU hUe using hU
    have hUev : ∀ᶠ u in 𝓝 u₀, ∀ j : J, φ.symm u ∈ U j :=
      eventually_all.2 fun j => hsy (hU j)
    obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
      (hop.and (htop.and hUev))
    refine ⟨r, hr, fun u hu => (hrs hu).1, fun u hu => (hrs hu).2.1,
      fun j u hu u' hu' h h' => ?_⟩
    have he := hUe j _ ((hrs hu).2.2 j) _ ((hrs hu').2.2 j) h h'
    rwa [φ.right_inv (hrs hu).1, φ.right_inv (hrs hu').1] at he
  have hclosed : ∀ r : ℝ, Metric.closedBall u₀ r ⊆ φ.target → ∀ j : J,
      IsClosed (Metric.closedBall u₀ r ∩ g ⁻¹' closedFace j.1) := fun r hr j => by
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ Metric.isClosed_closedBall
      (isClosed_closedFace j.1)
    exact (continuous_coord T).comp_continuousOn
      ((continuousOn_extChartAt_symm (I := 𝓡 4) y₀).mono hr)
  -- the coordinates are Lipschitz in the chart
  obtain ⟨r₁, hr₁, C, hC, hlip⟩ : ∃ r > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ u ∈ Metric.closedBall u₀ r, ∀ u' ∈ Metric.closedBall u₀ r,
        ‖g u - g u'‖ ≤ C * ‖u - u'‖ := by
    obtain ⟨r, hr, hrt, hcov, hest⟩ := hnear 1 one_pos
    refine ⟨r, hr, ∑ j : J, ‖W j.1 y₀‖ + 1, by positivity, fun u hu u' hu' => ?_⟩
    refine norm_sub_le_of_forall_piece (convex_closedBall u₀ r) (hclosed r hrt)
      (fun v hv => let ⟨j, hj⟩ := hcov v hv; mem_iUnion.2 ⟨j, hv, hj⟩)
      (fun j x hx y hy _ _ => ?_) hu' hu
    have h := hest j x hx.1 y hy.1 hx.2 hy.2
    refine (norm_le_norm_add_norm_sub' _ (W j.1 y₀ (x - y))).trans ?_
    refine (add_le_add ((W j.1 y₀).le_opNorm _) h).trans ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    linarith [Finset.single_le_sum (f := fun j : J => ‖W j.1 y₀‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ j)]
  -- a direction into a simplex is followed by points with coordinates on it
  have hcurve : ∀ (j : J) v, IsConeDirection j.1 a₀ (W j.1 y₀ v) → ∃ μ : ℝ → E4,
      Tendsto μ (𝓝[>] 0) (𝓝 u₀) ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), g (μ t) = a₀ + t • W j.1 y₀ v) ∧
      Tendsto (fun t => t⁻¹ • (μ t - u₀)) (𝓝[>] 0) (𝓝 v) := by
    intro j v hd
    obtain ⟨pt, hpt, hptc⟩ := exists_coord_near T y₀ j.2.1
    set μ : ℝ → E4 := fun t => φ (pt (a₀ + t • W j.1 y₀ v))
    have hin : ∀ᶠ t in 𝓝[>] (0 : ℝ), a₀ + t • W j.1 y₀ v ∈ closedFace j.1 :=
      (hd.eventually_mem j.2.2).filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hpa : Tendsto (fun t : ℝ => pt (a₀ + t • W j.1 y₀ v)) (𝓝[>] 0) (𝓝 y₀) := by
      refine (hptc j.2.2).comp (tendsto_nhdsWithin_iff.2 ⟨?_, hin⟩)
      have hc : Continuous fun t : ℝ => a₀ + t • W j.1 y₀ v := by fun_prop
      exact (hc.tendsto' 0 a₀ (by simp)).mono_left nhdsWithin_le_nhds
    have hμ : Tendsto μ (𝓝[>] 0) (𝓝 u₀) :=
      (continuousAt_extChartAt (I := 𝓡 4) y₀).tendsto.comp hpa
    have hgμ : ∀ᶠ t in 𝓝[>] (0 : ℝ), g (μ t) = a₀ + t • W j.1 y₀ v := by
      filter_upwards [hin, hpa.eventually (extChartAt_source_mem_nhds (I := 𝓡 4) y₀)] with t ht hs
      show coord T (φ.symm (φ _)) = _
      rw [φ.left_inv hs, hpt _ ht]
    refine ⟨μ, hμ, hgμ, Metric.tendsto_nhds.2 fun e he => ?_⟩
    obtain ⟨η, hη, hη2, hη1⟩ : ∃ η > (0 : ℝ), κ * η ≤ 1 / 2 ∧ 2 * (κ * η) * ‖v‖ < e := by
      refine ⟨min (1 / (2 * κ)) (e / (2 * κ * (2 * ‖v‖ + 1))), by positivity, ?_, ?_⟩
      · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hκ.le).trans_eq ?_
        field_simp
      · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hκ.le) two_pos.le)
          (norm_nonneg v)).trans_lt ?_
        rw [show 2 * (κ * (e / (2 * κ * (2 * ‖v‖ + 1)))) * ‖v‖ =
          e * ‖v‖ / (2 * ‖v‖ + 1) by field_simp]
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg v]
    obtain ⟨r, hr, -, -, hest⟩ := hnear η hη
    filter_upwards [hin, hgμ, hμ.eventually (Metric.closedBall_mem_nhds u₀ hr),
      self_mem_nhdsWithin] with t ht hgt htr (ht0 : 0 < t)
    set δ := μ t - u₀
    have h := hest j (μ t) htr u₀ (Metric.mem_closedBall_self hr.le) (by rw [hgt]; exact ht)
      (by rw [hg₀]; exact j.2.2)
    rw [hgt, hg₀, add_sub_cancel_left] at h
    have h2 : ‖δ - t • v‖ ≤ κ * (η * ‖δ‖) := by
      refine (hκb j _).trans (mul_le_mul_of_nonneg_left ?_ hκ.le)
      rwa [map_sub, map_smul, norm_sub_rev]
    have h3 : ‖δ‖ ≤ 2 * (t * ‖v‖) := by
      have h4 := (norm_le_norm_add_norm_sub' δ (t • v)).trans (add_le_add le_rfl h2)
      rw [norm_smul, Real.norm_of_nonneg ht0.le] at h4
      nlinarith [norm_nonneg δ]
    have e1 : t⁻¹ • δ - v = t⁻¹ • (δ - t • v) := by
      rw [smul_sub t⁻¹ δ, inv_smul_smul₀ ht0.ne']
    rw [dist_eq_norm, show t⁻¹ • (μ t - u₀) - v = t⁻¹ • (δ - t • v) from e1, norm_smul, norm_inv,
      Real.norm_of_nonneg ht0.le, inv_mul_lt_iff₀ ht0]
    calc ‖δ - t • v‖ ≤ κ * (η * ‖δ‖) := h2
      _ ≤ κ * (η * (2 * (t * ‖v‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hη.le) hκ.le
      _ = t * (2 * (κ * η) * ‖v‖) := by ring
      _ < t * e := mul_lt_mul_of_pos_left hη1 ht0
  have hpair : ∀ (j k : J) v w, IsConeDirection j.1 a₀ (W j.1 y₀ v) →
      IsConeDirection k.1 a₀ (W k.1 y₀ w) → ‖W j.1 y₀ v - W k.1 y₀ w‖ ≤ C * ‖v - w‖ ∧
        (W j.1 y₀ v = W k.1 y₀ w → v = w) := by
    intro j k v w hv hw
    obtain ⟨μ, hμ, hgμ, hμv⟩ := hcurve j v hv
    obtain ⟨ν, hν, hgν, hνw⟩ := hcurve k w hw
    constructor
    · refine le_of_tendsto_of_tendsto tendsto_const_nhds ((hμv.sub hνw).norm.const_mul C) ?_
      filter_upwards [hgμ, hgν, hμ.eventually (Metric.closedBall_mem_nhds u₀ hr₁),
        hν.eventually (Metric.closedBall_mem_nhds u₀ hr₁), self_mem_nhdsWithin]
        with t h1 h2 h3 h4 (ht : 0 < t)
      have h := hlip _ h3 _ h4
      rw [h1, h2, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le] at h
      rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg ht.le, sub_sub_sub_cancel_right,
        ← mul_assoc, mul_comm C, mul_assoc, le_inv_mul_iff₀ ht]
      exact h
    · intro he
      refine tendsto_nhds_unique hμv (hνw.congr' ?_)
      filter_upwards [hgμ, hgν, hμ.eventually ((isOpen_extChartAt_target y₀).mem_nhds
          (mem_extChartAt_target y₀)), hν.eventually ((isOpen_extChartAt_target y₀).mem_nhds
          (mem_extChartAt_target y₀))] with t h1 h2 h3 h4
      rw [← he, ← h1] at h2
      rw [φ.symm.injOn h4 h3 (injective_coord T h2)]
  -- every vector is a direction into a simplex
  have hex : ∀ v, ∃ j : J, IsConeDirection j.1 a₀ (W j.1 y₀ v) := by
    intro v
    obtain ⟨r, hr, hrt, hcov, -⟩ := hnear 1 one_pos
    set ray : ℝ → E4 := fun t => u₀ + t • v
    have hray : Tendsto ray (𝓝[>] 0) (𝓝 u₀) := by
      have hc : Continuous ray := by fun_prop
      exact (hc.tendsto' 0 u₀ (by simp [ray])).mono_left nhdsWithin_le_nhds
    obtain ⟨j, hj⟩ : ∃ j : J, ∃ᶠ t in 𝓝[>] (0 : ℝ), g (ray t) ∈ closedFace j.1 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨t, ht, htr⟩ := ((eventually_all.2 hcon).and
        (hray.eventually (Metric.closedBall_mem_nhds u₀ hr))).exists
      obtain ⟨j, hj⟩ := hcov _ htr
      exact ht j hj
    refine ⟨j, ?_⟩
    set l := 𝓝[>] (0 : ℝ) ⊓ 𝓟 {t | g (ray t) ∈ closedFace j.1}
    have : l.NeBot := frequently_mem_iff_neBot.1 hj
    have hlim : Tendsto (fun t => t⁻¹ • (g (ray t) - a₀)) l (𝓝 (W j.1 y₀ v)) := by
      refine Metric.tendsto_nhds.2 fun e he => ?_
      obtain ⟨r', hr', -, -, hest⟩ := hnear (e / (‖v‖ + 1)) (by positivity)
      filter_upwards [(hray.eventually (Metric.closedBall_mem_nhds u₀ hr')).filter_mono inf_le_left,
        eventually_inf_principal.2 (Eventually.of_forall fun t ht => ht),
        mem_inf_of_left self_mem_nhdsWithin]
        with t htr htj (ht0 : 0 < t)
      have h := hest j _ htr u₀ (Metric.mem_closedBall_self hr'.le) htj
        (by rw [hg₀]; exact j.2.2)
      rw [hg₀, show ray t - u₀ = t • v by simp [ray], map_smul, norm_smul,
        Real.norm_of_nonneg ht0.le] at h
      rw [dist_eq_norm, ← inv_smul_smul₀ ht0.ne' (W j.1 y₀ v), ← smul_sub, norm_smul, norm_inv,
        Real.norm_of_nonneg ht0.le, inv_mul_lt_iff₀ ht0]
      refine h.trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg v, mul_pos ht0 he]
    have hin : ∀ᶠ t in l, g (ray t) ∈ closedFace j.1 :=
      eventually_inf_principal.2 (Eventually.of_forall fun t ht => ht)
    have hpos : ∀ᶠ t in l, 0 < t := mem_inf_of_left self_mem_nhdsWithin
    refine ⟨fun i hi => ?_, ?_, fun i hi => ?_⟩
    · refine tendsto_nhds_unique (((continuous_apply i).tendsto _).comp hlim)
        (tendsto_const_nhds.congr' (hin.mono fun t ht => ?_))
      simp [ht.2 i hi, j.2.2.2 i hi]
    · refine tendsto_nhds_unique ((tendsto_finsetSum _ fun i _ =>
        ((continuous_apply i).tendsto _).comp hlim))
        (tendsto_const_nhds.congr' (hin.mono fun t ht => ?_))
      simp [← Finset.mul_sum, Finset.sum_sub_distrib, ht.1.2, j.2.2.1.2]
    · refine ge_of_tendsto (((continuous_apply i).tendsto _).comp hlim)
        ((hin.and hpos).mono fun t ht => ?_)
      simpa [hi] using mul_nonneg (inv_nonneg.2 ht.2.le) (ht.1.1.1 i)
  choose jv hjv using hex
  set Λ : E4 → Fin T.numVertices → ℝ := fun v => W (jv v).1 y₀ v with hΛdef
  have heq : ∀ j : J, ∀ v, IsConeDirection j.1 a₀ (W j.1 y₀ v) → Λ v = W j.1 y₀ v :=
    fun j v hv => sub_eq_zero.1 (norm_le_zero_iff.1 (by
      simpa using (hpair (jv v) j v v (hjv v) hv).1))
  have hinj : Injective Λ := fun v w h => (hpair (jv v) (jv w) v w (hjv v) (hjv w)).2 h
  refine ⟨Λ, ⟨C, hC, fun v w => (hpair _ _ v w (hjv v) (hjv w)).1⟩, hinj,
    fun v => ⟨(jv v).1, (jv v).2.1, (jv v).2.2, rfl, hjv v⟩,
    fun j hj hy v hv => heq ⟨j, hj, hy⟩ v hv, fun η hη => ?_⟩
  obtain ⟨r, hr, hrt, hcov, hest⟩ := hnear (η / κ) (div_pos hη hκ)
  set L := invFun Λ
  set f : E4 → E4 := fun u => u - u₀ - L (g u - a₀)
  have hpiece : ∀ j : J, ∀ u ∈ Metric.closedBall u₀ r, g u ∈ closedFace j.1 →
      W j.1 y₀ (L (g u - a₀)) = g u - a₀ ∧ Λ (L (g u - a₀)) = g u - a₀ := by
    intro j u hu hj
    have hcone : IsConeDirection j.1 a₀ (g u - a₀) :=
      ⟨fun i hi => by simp [hj.2 i hi, j.2.2.2 i hi],
        by simp [Finset.sum_sub_distrib, hj.1.2, j.2.2.1.2],
        fun i hi => by simpa [hi] using hj.1.1 i⟩
    obtain ⟨v, hv⟩ := (hW.bijective y₀ j.1 j.2.1 j.2.2).2.2 _ hcone.eq_zero hcone.sum_eq
    have hΛv : Λ v = g u - a₀ := (heq j v (hv ▸ hcone)).trans hv
    have hLv : L (g u - a₀) = v := hΛv ▸ leftInverse_invFun hinj v
    rw [hLv]
    exact ⟨hv, hΛv⟩
  have hf0 : f u₀ = 0 := by
    have hz : Λ 0 = 0 := by rw [hΛdef]; simp
    show u₀ - u₀ - L (g u₀ - a₀) = 0
    rw [hg₀, sub_self, sub_self, zero_sub, neg_eq_zero, ← hz]
    exact leftInverse_invFun hinj 0
  refine ⟨r, hr, f, hrt, hf0, fun u hu u' hu' => ?_, fun u hu => ?_⟩
  · refine norm_sub_le_of_forall_piece (convex_closedBall u₀ r) (hclosed r hrt)
      (fun v hv => let ⟨j, hj⟩ := hcov v hv; mem_iUnion.2 ⟨j, hv, hj⟩)
      (fun j x hx y hy _ _ => ?_) hu' hu
    refine (hκb j _).trans ?_
    have h := hest j x hx.1 y hy.1 hx.2 hy.2
    rw [show W j.1 y₀ (f x - f y) = -(g x - g y - W j.1 y₀ (x - y)) by
      simp only [f, map_sub, (hpiece j x hx.1 hx.2).1, (hpiece j y hy.1 hy.2).1]; abel, norm_neg]
    refine (mul_le_mul_of_nonneg_left h hκ.le).trans_eq ?_
    field_simp
  · obtain ⟨j, hj⟩ := hcov u hu
    show g u = a₀ + Λ (u - u₀ - f u)
    rw [show u - u₀ - f u = L (g u - a₀) by simp [f], (hpiece j u hu hj).2, add_sub_cancel]

end HandleCalculus.ChainMail

end
