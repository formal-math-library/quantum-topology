import Canon.Geometry.Manifold.EmbeddedSubmanifold.Scanning
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Published5.ModelEmbeddings
import Canon.Published5.ScanningExponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Tests of scanning exponentials

Half-spaces and vector spaces have scanning exponentials, and `x exp v` is none on the half-line.
A scanning exponential sends the tangent spaces of boundary points to the boundary and those of
interior points to the interior, and no point near the boundary sees a closed set that misses it.
-/

namespace Published5.ScanningExponentialSanity

open Manifold Set Topology
open scoped ContDiff

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The boundary of the half-space `x₀ ≥ 0` is the hyperplane `x₀ = 0`. -/
theorem boundary_halfSpace (n : ℕ) [NeZero n] :
    (𝓡∂ n).boundary (EuclideanHalfSpace n) = {x | x.1 0 = 0} := by
  ext x
  change (𝓡∂ n).IsBoundaryPoint x ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, extChartAt_self_eq,
    frontier_range_modelWithCornersEuclideanHalfSpace]
  exact eq_comm

/-- The half-space `x₀ ≥ 0` has a scanning exponential that spreads the ball of radius `x₀ / 2`
about a point `x` over the tangent space of `x`. -/
theorem exists_halfSpace (n : ℕ) [NeZero n] :
    ∃ e : ScanningExponential (𝓡∂ n) (EuclideanHalfSpace n),
      ∀ (x : EuclideanHalfSpace n) (v : EuclideanSpace ℝ (Fin n)),
        (e.toFun ⟨x, v⟩).1 = x.1 + (x.1 0 / 2) • (√(1 + ‖v‖ ^ 2))⁻¹ • v := by
  let b : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    .univUnitBall
  have hb (v) : ‖b v‖ < 1 := by
    rw [← mem_ball_zero_iff]
    exact b.map_source (mem_univ v)
  let g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun p => p.1 + (p.1 0 / 2) • b p.2
  have hg : ContDiff ℝ ∞ g := by
    have h1 : ContDiff ℝ ∞ b := OpenPartialHomeomorph.contDiff_univUnitBall
    have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => p.1 0 :=
      (contDiff_piLp_apply 2).comp contDiff_fst
    exact contDiff_fst.add ((h2.div_const 2).smul (h1.comp contDiff_snd))
  have h0 (x : EuclideanHalfSpace n) (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ g (x.1, v) 0 := by
    have h1 := (abs_le.1 ((PiLp.norm_apply_le (b v) 0).trans (hb v).le)).1
    have h2 : g (x.1, v) 0 = x.1 0 + x.1 0 / 2 * b v 0 := rfl
    nlinarith [x.2]
  let f (p : TangentBundle (𝓡∂ n) (EuclideanHalfSpace n)) : EuclideanHalfSpace n :=
    ⟨g (p.1.1, p.2), h0 p.1 p.2⟩
  have key (x : EuclideanHalfSpace n) (hx : x ∈ (𝓡∂ n).interior (EuclideanHalfSpace n)) :
      IsSmoothEmbedding (𝓡 n) (𝓡∂ n) ∞ (fun v : EuclideanSpace ℝ (Fin n) => f ⟨x, v⟩) ∧
        IsOpen (range fun v : EuclideanSpace ℝ (Fin n) => f ⟨x, v⟩) := by
    have hx : x.1 0 / 2 ≠ 0 := by
      rw [← ModelWithCorners.compl_boundary, boundary_halfSpace] at hx
      exact fun h => hx (by simpa using h)
    have h4 : ContDiff ℝ ∞ fun v => g (x.1, v) := hg.comp (contDiff_const.prodMk contDiff_id)
    have h5 (v) : (x.1 0 / 2)⁻¹ • (g (x.1, v) - x.1) = b v := by
      rw [add_sub_cancel_left, inv_smul_smul₀ hx]
    refine isSmoothEmbedding_of_model (g := fun u => b.symm ((x.1 0 / 2)⁻¹ • (u - x.1)))
      (O := (fun u => (x.1 0 / 2)⁻¹ • (u - x.1)) ⁻¹' Metric.ball 0 1)
      (Metric.isOpen_ball.preimage (by fun_prop)) h4
      (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.comp (by fun_prop) fun u hu => hu)
      (fun v => ?_) (fun v => ?_) fun u hu => ?_
    · rw [mem_preimage, mem_ball_zero_iff]
      exact (congrArg norm (h5 v)).trans_lt (hb v)
    · change b.symm ((x.1 0 / 2)⁻¹ • (g (x.1, v) - x.1)) = v
      rw [h5]
      exact b.left_inv (mem_univ v)
    · change x.1 + (x.1 0 / 2) • b (b.symm _) = u
      rw [b.right_inv hu, smul_inv_smul₀ hx, add_sub_cancel]
  refine ⟨⟨f, contMDiff_of_model hg fun _ => rfl, fun x => Subtype.ext ?_, fun x hx => (key x hx).1,
    fun x hx => (key x hx).2, fun U hU h => ?_⟩, fun x v => rfl⟩
  · change x.1 + (x.1 0 / 2) • b 0 = x.1
    rw [show b 0 = 0 from OpenPartialHomeomorph.univUnitBall_apply_zero, smul_zero, add_zero]
  · refine ⟨interior {x | x ∈ U ∧ ∀ v : EuclideanSpace ℝ (Fin n), f ⟨x, v⟩ ∈ U}, isOpen_interior,
      fun y hy => ?_, fun x hx => (interior_subset hx).1, fun x hx => (interior_subset hx).2⟩
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hU
    obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hW y.1 (h hy)
    refine mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset
      (continuous_subtype_val.continuousAt (Metric.ball_mem_nhds y.1 (half_pos hr))) ?_)
    intro x hx
    have hx : ‖x.1 - y.1‖ < r / 2 := mem_ball_iff_norm.1 hx
    refine ⟨hrW (mem_ball_iff_norm.2 (hx.trans (half_lt_self hr))), fun v => hrW ?_⟩
    rw [boundary_halfSpace] at hy
    have h1 : |x.1 0| < r / 2 := by
      have := (PiLp.norm_apply_le (x.1 - y.1) 0).trans_lt hx
      rwa [PiLp.sub_apply, show y.1 0 = 0 from hy, sub_zero] at this
    have h2 : ‖(x.1 0 / 2) • b v‖ ≤ |x.1 0| / 2 := by
      rw [norm_smul, norm_div, Real.norm_two]
      exact mul_le_of_le_one_right (by positivity) (hb v).le
    have h3 : g (x.1, v) - y.1 = x.1 - y.1 + (x.1 0 / 2) • b v := add_sub_right_comm _ _ _
    rw [mem_ball_iff_norm]
    refine (congrArg norm h3).trans_lt ((norm_add_le _ _).trans_lt ?_)
    linarith

/-- On the half-line `[0, ∞)` the map `e(x, v) = x exp v` is no scanning exponential, though it is
constant on the tangent space of `0`: from each other point it reaches all of `(0, ∞)`. -/
theorem not_exists_exp : ¬ ∃ e : ScanningExponential (𝓡∂ 1) (EuclideanHalfSpace 1),
    ∀ (x : EuclideanHalfSpace 1) (v : EuclideanSpace ℝ (Fin 1)),
      (e.toFun ⟨x, v⟩).1 0 = x.1 0 * Real.exp (v 0) := by
  rintro ⟨e, he⟩
  have hc : Continuous fun x : EuclideanHalfSpace 1 => x.1 0 := by fun_prop
  obtain ⟨O, hO, h1, -, h2⟩ := e.exists_isOpen {x | x.1 0 < 1} (isOpen_lt hc continuous_const)
    fun x hx => by
      rw [boundary_halfSpace] at hx
      exact lt_of_eq_of_lt hx one_pos
  let p (t : ℝ) : EuclideanHalfSpace 1 := ⟨WithLp.toLp 2 fun _ => |t|, abs_nonneg t⟩
  have hp : Continuous p :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_abs)).subtype_mk _
  have hp0 : ∀ᶠ t in 𝓝[>] 0, p t ∈ O := by
    refine (hp.continuousAt.eventually (hO.mem_nhds (h1 ?_))).filter_mono nhdsWithin_le_nhds
    rw [boundary_halfSpace]
    exact abs_zero
  obtain ⟨t, ht, ht0⟩ := (hp0.and self_mem_nhdsWithin).exists
  refine (h2 (p t) ht (WithLp.toLp 2 fun _ => -Real.log t)).ne ((he _ _).trans ?_)
  change |t| * Real.exp (-Real.log t) = 1
  rw [Real.exp_neg, Real.exp_log ht0, abs_of_pos ht0, mul_inv_cancel₀ (ne_of_gt ht0)]

/-- In a vector space, `e(m, v) = m + v` is a scanning exponential. -/
theorem exists_translation :
    ∃ e : ScanningExponential 𝓘(ℝ, V) V, ∀ m v : V, e.toFun ⟨m, v⟩ = m + v := by
  let g (q : V × V) : V := q.1 + q.2
  have key (m : V) := isSmoothEmbedding_of_model (I := 𝓘(ℝ, V)) (f := fun v => g (m, v))
    (g := fun u => u - m) isOpen_univ (contDiff_const.add contDiff_id)
    (contDiff_id.sub contDiff_const).contDiffOn (fun _ => mem_univ _)
    (fun v => add_sub_cancel_left m v) fun u _ => add_sub_cancel m u
  exact ⟨⟨fun p => g (p.1, p.2), contMDiff_of_model (contDiff_fst.add contDiff_snd) fun _ => rfl,
    fun m => add_zero m, fun m _ => (key m).1, fun m _ => (key m).2, fun U _ _ =>
      ⟨∅, isOpen_empty, ModelWithCorners.Boundaryless.boundary_eq_empty.subset, empty_subset U,
        fun _ hm => hm.elim⟩⟩, fun _ _ => rfl⟩

/-- A scanning exponential maps the tangent space of a boundary point to the boundary, and the
tangent space of an interior point to the interior. -/
theorem toFun_mem_boundary_iff [FiniteDimensional ℝ V] [T1Space M] (e : ScanningExponential I M)
    (m : M) (v : V) : e.toFun ⟨m, v⟩ ∈ I.boundary M ↔ m ∈ I.boundary M := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> by_contra h'
  · refine (e.isSmoothEmbedding m ?_).notMem_boundary_of_finrank_eq (by simp) rfl v h
    rwa [← ModelWithCorners.compl_boundary]
  · obtain ⟨O, -, hO, -, h1⟩ := e.exists_isOpen {e.toFun ⟨m, v⟩}ᶜ isOpen_compl_singleton
      fun x hx hx' => h' (mem_singleton_iff.1 hx' ▸ hx)
    exact h1 m (hO h) v rfl

/-- The image of the tangent space of an interior point is a neighbourhood of the point. -/
theorem range_mem_nhds (e : ScanningExponential I M) {m : M} (hm : m ∈ I.interior M) :
    (range fun v : V => e.toFun ⟨m, v⟩) ∈ 𝓝 m :=
  (e.isOpen_range m hm).mem_nhds ⟨0, e.toFun_zero m⟩

/-- A closed set that misses the boundary is not seen from the points near the boundary. -/
theorem exists_forall_notMem (e : ScanningExponential I M) {W : Set M} (hW : IsClosed W)
    (h : Disjoint W (I.boundary M)) : ∃ O : Set M, IsOpen O ∧ I.boundary M ⊆ O ∧
      ∀ m ∈ O, ∀ v : V, e.toFun ⟨m, v⟩ ∉ W := by
  obtain ⟨O, hO, h1, -, h2⟩ := e.exists_isOpen Wᶜ hW.isOpen_compl h.subset_compl_left
  exact ⟨O, hO, h1, h2⟩

/-- The differentials of the embedding of the tangent space of an interior point are injective. -/
theorem injective_mfderiv (e : ScanningExponential I M) {m : M} (hm : m ∈ I.interior M) (v : V) :
    Function.Injective (mfderiv 𝓘(ℝ, V) I (fun w : V => e.toFun ⟨m, w⟩) v) :=
  ((e.isSmoothEmbedding m hm).isImmersion.isImmersionAt v).mfderiv_injective (by simp)

/-- On a manifold without boundary the scanning exponentials are the smooth maps that are the
identity on the zero section and embed each tangent space as an open set. -/
theorem exists_toFun_eq_iff [BoundarylessManifold I M] (f : TangentBundle I M → M) :
    (∃ e : ScanningExponential I M, e.toFun = f) ↔
      ContMDiff I.tangent I ∞ f ∧ (∀ m, f ⟨m, 0⟩ = m) ∧
        ∀ m, IsSmoothEmbedding 𝓘(ℝ, V) I ∞ (fun v : V => f ⟨m, v⟩) ∧
          IsOpen (range fun v : V => f ⟨m, v⟩) := by
  constructor
  · rintro ⟨e, rfl⟩
    have h (m : M) : m ∈ I.interior M := BoundarylessManifold.isInteriorPoint
    exact ⟨e.contMDiff_toFun, e.toFun_zero,
      fun m => ⟨e.isSmoothEmbedding m (h m), e.isOpen_range m (h m)⟩⟩
  · rintro ⟨h, h0, h1⟩
    exact ⟨⟨f, h, h0, fun m _ => (h1 m).1, fun m _ => (h1 m).2, fun U _ _ =>
      ⟨∅, isOpen_empty, ModelWithCorners.Boundaryless.boundary_eq_empty.subset, empty_subset U,
        fun _ hm => hm.elim⟩⟩, rfl⟩

/-- The scanning exponentials are those of `Canon.Geometry.Manifold.EmbeddedSubmanifold`. -/
theorem exists_toFun_eq_iff_withBoundary (f : TangentBundle I M → M) :
    haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
    (∃ e : ScanningExponential I M, e.toFun = f) ↔
      ∃ e : Manifold.ScanningExponentialWithBoundary I M, e.toFun = f := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨⟨e.toFun, e.contMDiff_toFun, e.toFun_zero, e.isSmoothEmbedding, e.isOpen_range,
      fun U hU h => ?_⟩, rfl⟩
    obtain ⟨O, hO, h1, h2, h3⟩ := e.exists_isOpen U hU h
    exact ⟨O, hO, h1, h2, fun m hm => range_subset_iff.2 (h3 m hm)⟩
  · rintro ⟨e, rfl⟩
    refine ⟨⟨e.toFun, e.contMDiff, e.map_zeroSection, e.isSmoothEmbedding, e.isOpen_range,
      fun U hU h => ?_⟩, rfl⟩
    obtain ⟨O, hO, h1, h2, h3⟩ := e.degenerate U hU h
    exact ⟨O, hO, h1, h2, fun m hm => range_subset_iff.1 (h3 m hm)⟩

end Published5.ScanningExponentialSanity
