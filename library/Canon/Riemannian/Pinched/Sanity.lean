/-
Tests for complete metrics with prescribed sectional curvatures.
-/
import Canon.Lemmas.Manifold.TwoOriginLine
import Canon.Lemmas.Riemannian.ConstantCurvatureTensors
import Canon.Lemmas.Riemannian.Geodesic.IndexForm
import Canon.Lemmas.Riemannian.Geometrisation.HopfRinow
import Canon.Lemmas.Riemannian.RoundPlaneCurvature
import Canon.Riemannian.Pinched
import Canon.Riemannian.Witnesses
import Canon.Riemannian.Witnesses.Flat

/-!
# Tests for complete metrics with prescribed sectional curvatures

* Examples: hyperbolic three-space, the metric `dr² + e^{2r} (dμ² + dλ²)` on `ℝ³`, is complete
  with all sectional curvatures `-1`, so `ℝ³` admits a complete metric with curvatures in
  `[-1 - ε, -1 + ε]`; Euclidean space `ℝⁿ` admits a complete metric with curvatures in `{0}`; the
  line admits one with curvatures in the empty set, since in dimension one there are no planes.
* On `ℝⁿ` with its standard structure, a complete metric given in coordinates with sectional
  curvatures in `K` is a witness; so is a complete metric `dr² + f(r)² dμ² + h(r)² dλ²` on `ℝ³`
  when the convex set `K` contains the values of `-f''/f`, `-h''/h` and `-f'h'/(fh)`.
* Non-examples: in dimension at least two no nonempty space admits a metric with curvatures in
  the empty set; a finite nonempty space is not a manifold of positive dimension; the line with
  two origins has an atlas with smooth changes of charts and is second countable, but it is not
  Hausdorff.
* Completeness: by Myers' theorem a connected space of dimension at least two with a complete
  metric of constant positive curvature is compact. So the plane admits no complete metric with
  curvatures `1`, although it has a metric with curvatures `1`, that of a sphere without a point.
* The notion is a property of the topological space: homeomorphic spaces admit such metrics
  together; so the open unit ball of `ℝ³` admits a complete metric with curvatures `-1`.
* Compact examples, which no single chart covers: the flat torus `ℝⁿ / ℤⁿ` and the product of
  two circles admit a complete metric with curvatures `0`, and the circle admits one with
  curvatures in the empty set.
* In dimension zero the spaces that admit a complete metric are exactly the countable discrete
  spaces: the integers do, with one chart for each point, and an uncountable discrete space does
  not, since it is not second countable.
* The set of curvatures may be enlarged.
* The coordinate expression of a metric: in the identity chart it is the metric itself, and in
  the chart `x ↦ 2 x` of the line the metric `dx²` reads `(1 / 4) dy²`.
-/

namespace Riemannian

open scoped Manifold ContDiff Bundle
open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-- Euclidean space `ℝⁿ` admits a complete metric with all sectional curvatures `0`: its flat
metric. -/
theorem admitsCompleteMetricWithCurvatureIn_euclideanSpace (n : ℕ) :
    AdmitsCompleteMetricWithCurvatureIn n (EuclideanSpace ℝ (Fin n)) {0} :=
  Pinched.admits_flat n

/-- Hyperbolic three-space: `ℝ³` admits a complete metric with all sectional curvatures `-1`,
the metric `dr² + e^{2r} (dμ² + dλ²)`. -/
theorem admitsCompleteMetricWithCurvatureIn_hyperbolic :
    AdmitsCompleteMetricWithCurvatureIn 3 (EuclideanSpace ℝ (Fin 3)) {-1} :=
  Pinched.admits_hyperbolic

/-- The case of the source: for every `ε ≥ 0`, three-space admits a complete metric with all
sectional curvatures in `[-1 - ε, -1 + ε]`. -/
theorem admitsCompleteMetricWithCurvatureIn_pinched {ε : ℝ} (hε : 0 ≤ ε) :
    AdmitsCompleteMetricWithCurvatureIn 3 (EuclideanSpace ℝ (Fin 3))
      (Set.Icc (-1 - ε) (-1 + ε)) := by
  obtain ⟨h1, h2, c, m, g, hc, hK⟩ := Pinched.admits_hyperbolic
  refine ⟨h1, h2, c, m, g, hc, fun e he y hy u v huv => ?_⟩
  rw [Set.mem_singleton_iff.1 (hK e he y hy u v huv)]
  constructor <;> linarith

/-- A metric on `ℝⁿ` given in coordinates: if it is complete and its sectional curvatures,
computed from its expression in the coordinates of `ℝⁿ`, lie in `K`, then `ℝⁿ` admits a complete
metric with curvatures in `K`. -/
theorem admitsCompleteMetricWithCurvatureIn_of_coordinates {n : ℕ}
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) x)) {K : Set ℝ}
    (hc : IsComplete g)
    (hK : ∀ y u v : EuclideanSpace ℝ (Fin n), LinearIndependent ℝ ![u, v] →
      sectionalCurvature (E := EuclideanSpace ℝ (Fin n)) g.inner y u v ∈ K) :
    AdmitsCompleteMetricWithCurvatureIn n (EuclideanSpace ℝ (Fin n)) K :=
  Pinched.admits_of_coordinates g hc hK

/-- Purcell, Lemma 13.8, as the source uses it: a complete metric `dr² + f(r)² dμ² + h(r)² dλ²`
on `ℝ³`, with `f` and `h` twice continuously differentiable without zeros, is a witness for
every convex set `K` that contains the values of `-f''/f`, `-h''/h` and `-f'h'/(fh)`. -/
theorem admitsCompleteMetricWithCurvatureIn_of_warped {f h : ℝ → ℝ}
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) => TangentSpace (𝓡 3) x))
    (hg : IsWarped f h g.inner) (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    (hf0 : ∀ r, f r ≠ 0) (hh0 : ∀ r, h r ≠ 0) (hc : IsComplete g) {K : Set ℝ}
    (hK : Convex ℝ K) (h1 : ∀ r, -deriv (deriv f) r / f r ∈ K)
    (h2 : ∀ r, -deriv (deriv h) r / h r ∈ K)
    (h3 : ∀ r, -(deriv f r * deriv h r) / (f r * h r) ∈ K) :
    AdmitsCompleteMetricWithCurvatureIn 3 (EuclideanSpace ℝ (Fin 3)) K :=
  Pinched.admits_of_warped g hg hf hh hf0 hh0 hc hK h1 h2 h3

/-- In dimension one there are no planes, so the condition on the curvatures is empty: the line
admits a complete metric with curvatures in the empty set. -/
theorem admitsCompleteMetricWithCurvatureIn_line_empty :
    AdmitsCompleteMetricWithCurvatureIn 1 (EuclideanSpace ℝ (Fin 1)) ∅ :=
  Pinched.admits_line_empty

/-- In dimension at least two every point has planes: no nonempty space admits a metric with
curvatures in the empty set. -/
theorem not_admitsCompleteMetricWithCurvatureIn_empty {n : ℕ} (hn : 2 ≤ n) (X : Type*)
    [TopologicalSpace X] [Nonempty X] : ¬ AdmitsCompleteMetricWithCurvatureIn n X ∅ :=
  Pinched.not_admits_empty hn X

/-- A finite nonempty space is not a manifold of positive dimension, so it admits no metric. -/
theorem not_admitsCompleteMetricWithCurvatureIn_of_finite {n : ℕ} (hn : 0 < n) (X : Type*)
    [TopologicalSpace X] [Finite X] [Nonempty X] (K : Set ℝ) :
    ¬ AdmitsCompleteMetricWithCurvatureIn n X K :=
  Pinched.not_admits_of_finite hn X K

/-- The line with two origins is covered by two copies of the line and is second countable, but
it is not Hausdorff: it admits no complete metric, whatever the set of curvatures. -/
theorem not_admitsCompleteMetricWithCurvatureIn_twoOriginLine (K : Set ℝ) :
    ¬ AdmitsCompleteMetricWithCurvatureIn 1 TwoOriginLine K :=
  fun h => TwoOriginLine.not_t2Space h.1

/-- **Myers' theorem** for constant curvature: a connected space of dimension at least two that
admits a complete metric with all sectional curvatures equal to a number `c > 0` is compact. -/
theorem AdmitsCompleteMetricWithCurvatureIn.compactSpace {n : ℕ} (hn : 2 ≤ n) {X : Type*}
    [TopologicalSpace X] [ConnectedSpace X] {c : ℝ} (hc : 0 < c)
    (h : AdmitsCompleteMetricWithCurvatureIn n X {c}) : CompactSpace X := by
  obtain ⟨_, _, _, _, g, hg, hK⟩ := h
  obtain ⟨p⟩ := (inferInstance : Nonempty X)
  let _ : Bundle.RiemannianBundle (fun x : X => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have := isContinuousRiemannianBundle g
  have hdiam (q : X) (hq : Manifold.riemannianEDist (𝓡 n) p q ≠ ⊤) :
      Manifold.riemannianEDist (𝓡 n) p q ≤ ENNReal.ofReal √(12 / c) := by
    have hL := (ENNReal.ofReal_toReal hq).symm
    set L := (Manifold.riemannianEDist (𝓡 n) p q).toReal
    rw [hL]
    rcases (ENNReal.toReal_nonneg : 0 ≤ L).eq_or_lt with h0 | h0
    · exact ENNReal.ofReal_le_ofReal (h0.symm.trans_le (Real.sqrt_nonneg _))
    obtain ⟨γ, δ, hδ, hγ0, hγL, hγ, -⟩ := exists_minimal_geodesic g h0 hL
      (isCompact_setOf_riemannianEDist_le g hg p L)
    have hγ' : ∀ s ∈ Set.Icc 0 L, IsUnitGeodesicAt g γ s := fun s hs =>
      hγ s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
    rw [le_div_iff₀ hc, mul_comm]
    refine sq_length_le_of_le_ricciAlong hn h0 hγ' (by rw [hγ0, hγL]; exact hL) fun s hs => ?_
    have hs' := mem_chart_source (EuclideanSpace ℝ (Fin n)) (γ s)
    have he := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) (γ s)
    have hy := (chartAt (EuclideanSpace ℝ (Fin n)) (γ s)).map_source hs'
    obtain ⟨-, -, -, -, J, hsJ, hm, hJ⟩ := (hγ' s hs).1.exists_chart he hs'
    rw [ricciAlong_eq he hm hJ hsJ, (isMetricOn_chartMetric g he).ricci_eq hy (hK _ he _ hy),
      (hγ' s hs).2 _ he hs', mul_one]
  have hball := isCompact_setOf_riemannianEDist_le g hg p √(12 / c)
  refine ⟨IsClopen.eq_univ ⟨hball.isClosed, isOpen_iff_mem_nhds.2 fun q hq => ?_⟩
    ⟨p, by simp [Manifold.riemannianEDist_self]⟩ ▸ hball⟩
  filter_upwards [eventually_riemannianEDist_lt (𝓡 n) q ENNReal.zero_lt_top] with z hz
  exact hdiam z (ne_top_of_le_ne_top (ENNReal.add_ne_top.2
    ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq, hz.ne⟩) Manifold.riemannianEDist_triangle)

/-- The plane admits no complete metric with all sectional curvatures `1`, since it is not
compact. -/
theorem not_admitsCompleteMetricWithCurvatureIn_plane_one :
    ¬ AdmitsCompleteMetricWithCurvatureIn 2 (EuclideanSpace ℝ (Fin 2)) {1} := fun h =>
  not_compactSpace_iff.2 inferInstance (h.compactSpace le_rfl one_pos)

/-- The sphere without a point, the plane with the metric `4 (dx² + dy²) / (1 + x² + y²)²`, has
all sectional curvatures `1` and is not complete. -/
theorem not_isComplete_roundMetric :
    (∀ y u v : EuclideanSpace ℝ (Fin 2), LinearIndependent ℝ ![u, v] →
      sectionalCurvature (E := EuclideanSpace ℝ (Fin 2)) roundMetric.inner y u v = 1) ∧
    ¬ IsComplete roundMetric :=
  ⟨fun y _ _ h => sectionalCurvature_roundForm y h, fun h =>
    not_admitsCompleteMetricWithCurvatureIn_plane_one
      (Pinched.admits_of_coordinates roundMetric h fun y _ _ h => sectionalCurvature_roundForm y h)⟩

/-- Admitting a complete metric with curvatures in `K` is a property of the topological space:
two homeomorphic spaces admit such metrics together. The atlas and the metric of one are read
on the other through the homeomorphism. -/
theorem admitsCompleteMetricWithCurvatureIn_congr {n : ℕ} {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (h : X ≃ₜ Y) (K : Set ℝ) :
    AdmitsCompleteMetricWithCurvatureIn n X K ↔ AdmitsCompleteMetricWithCurvatureIn n Y K :=
  ⟨fun hX => Pinched.admits_of_homeomorph hX h, fun hY => Pinched.admits_of_homeomorph hY h.symm⟩

/-- The open unit ball of `ℝ³`, the underlying space of the ball model of hyperbolic space,
admits a complete metric with all sectional curvatures `-1`, although its flat metric is not
complete. -/
theorem admitsCompleteMetricWithCurvatureIn_ball :
    AdmitsCompleteMetricWithCurvatureIn 3 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) {-1} :=
  Pinched.admits_of_homeomorph Pinched.admits_hyperbolic Homeomorph.unitBall

/-- The flat torus `ℝⁿ / ℤⁿ`, a compact manifold that no single chart covers, admits a complete
metric with all sectional curvatures `0`: its charts are the inverses of the quotient map
`ℝⁿ → ℝⁿ / ℤⁿ` on small balls, and its metric reads as the inner product of `ℝⁿ` in each of
them. -/
theorem admitsCompleteMetricWithCurvatureIn_torus (n : ℕ) :
    AdmitsCompleteMetricWithCurvatureIn n (UnitAddTorus (Fin n)) {0} :=
  Pinched.admits_torus n

/-- The product of two circles, the torus, admits a complete metric with all sectional
curvatures `0`. -/
theorem admitsCompleteMetricWithCurvatureIn_circle_prod_circle :
    AdmitsCompleteMetricWithCurvatureIn 2 (Circle × Circle) {0} :=
  Pinched.admits_circle_prod_circle

/-- The circle admits a complete metric with curvatures in the empty set: it is compact, and in
dimension one there are no planes. -/
theorem admitsCompleteMetricWithCurvatureIn_circle_empty :
    AdmitsCompleteMetricWithCurvatureIn 1 Circle ∅ :=
  Pinched.admits_circle

/-- In dimension zero the spaces that admit a complete metric, with curvatures in any set, are
exactly the countable discrete spaces. -/
theorem admitsCompleteMetricWithCurvatureIn_zero_iff (X : Type*) [TopologicalSpace X]
    (K : Set ℝ) :
    AdmitsCompleteMetricWithCurvatureIn 0 X K ↔ DiscreteTopology X ∧ Countable X :=
  Pinched.admits_zero_iff X K

/-- The integers, a manifold of dimension zero that needs one chart for each point, admit a
complete metric. -/
theorem admitsCompleteMetricWithCurvatureIn_int (K : Set ℝ) :
    AdmitsCompleteMetricWithCurvatureIn 0 ℤ K :=
  (Pinched.admits_zero_iff ℤ K).2 ⟨inferInstance, inferInstance⟩

/-- An uncountable discrete space is locally a point, but it is not second countable: it admits
no complete metric in dimension zero. -/
theorem not_admitsCompleteMetricWithCurvatureIn_zero_of_uncountable (X : Type*)
    [TopologicalSpace X] [DiscreteTopology X] [Uncountable X] (K : Set ℝ) :
    ¬ AdmitsCompleteMetricWithCurvatureIn 0 X K :=
  fun h => not_countable ((Pinched.admits_zero_iff X K).1 h).2

/-- The set of allowed curvatures may be enlarged. -/
theorem AdmitsCompleteMetricWithCurvatureIn.mono {n : ℕ} {X : Type*} [TopologicalSpace X]
    {K L : Set ℝ} (hKL : K ⊆ L) (h : AdmitsCompleteMetricWithCurvatureIn n X K) :
    AdmitsCompleteMetricWithCurvatureIn n X L := by
  obtain ⟨h1, h2, c, m, g, hc, hK⟩ := h
  exact ⟨h1, h2, c, m, g, hc, fun e he y hy u v huv => hKL (hK e he y hy u v huv)⟩

/-- In the identity chart of a normed space the coordinate expression of a metric is the metric
itself. -/
theorem AdmitsCompleteMetricWithCurvatureIn.chartMetric_refl {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y : E) :
    chartMetric (M := E) g (OpenPartialHomeomorph.refl E) y = g y :=
  Pinched.chartMetric_refl g y

/-- In the chart `x ↦ 2 x` of the line the metric `dx²` reads `(1 / 4) dy²`: the coordinate
expression pulls the metric back by the inverse of the chart. -/
theorem AdmitsCompleteMetricWithCurvatureIn.chartMetric_two_smul (y : ℝ) :
    chartMetric (M := ℝ) (fun _ => ContinuousLinearMap.mul ℝ ℝ)
      (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).toOpenPartialHomeomorph y 1 1 = 1 / 4 :=
  Pinched.chartMetric_two_smul y

end Riemannian
