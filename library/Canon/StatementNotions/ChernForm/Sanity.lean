/-
Tests for the Chern form of a line bundle.
-/
import Canon.Lemmas.Manifold.HermitianLineConnection.Curvature
import Canon.Lemmas.StatementNotions.ChernForm.Connection
import Canon.Lemmas.StatementNotions.ChernForm.MetricOperations
import Canon.Lemmas.StatementNotions.ChernForm.WarpedPlane

/-!
# Tests for the Chern form

Chern forms are curvatures of Hermitian line bundles with connection, so they are smooth and closed.
Those of one line bundle differ by the forms `d (du ∘ J)`, and they add up for tensor products.  On
the projective line they are normalised by the degree: a multiple `c` of the Fubini–Study form of
area one is a Chern form of `𝒪(m)` exactly for `c = m`.
-/

namespace StatementNotions.ChernFormSanity

open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.ValuedPoints SchemePoints
open scoped Manifold ContDiff Topology

section General

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] {X : Over (Spec (CommRingCat.of ℂ))} {j : M → analyticPoints X}
  {N N' : X.left.Modules} {J J' : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {w w' : (x : M) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ}

/-- There is at most one complex structure. -/
theorem eq_of_isComplexStructure (h : IsComplexStructure 𝓘(ℝ, E) j J)
    (h' : IsComplexStructure 𝓘(ℝ, E) j J') : J = J' :=
  funext fun x => ContinuousLinearMap.ext fun v => sub_eq_zero.1 (h.2.2 x _ fun f hx => by
    rw [map_sub, (h.2.1 f).2 x hx, (h'.2.1 f).2 x hx, sub_self])

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Where there is a Chern form, there is exactly one complex structure, and its square is `-1`. -/
theorem existsUnique_isComplexStructure (h : HasChernForm 𝓘(ℝ, E) j N w) :
    ∃! J, IsComplexStructure 𝓘(ℝ, E) j J ∧ ∀ x v, J x (J x v) = -v := by
  obtain ⟨-, J, hJ, -⟩ := h
  refine ⟨J, ⟨hJ, fun x v => eq_neg_of_add_eq_zero_left (hJ.2.2 x _ fun f hx => ?_)⟩,
    fun J' hJ' => eq_of_isComplexStructure hJ'.1 hJ⟩
  rw [map_add, (hJ.2.1 f).2 x hx, (hJ.2.1 f).2 x hx, ← mul_assoc, Complex.I_mul_I, neg_one_mul,
    neg_add_cancel]

variable [FiniteDimensional ℝ E]

/-- **Chern forms are curvatures**: `i/2π` times the curvature of a Hermitian line bundle with
connection.  It has a unit frame for every local generator of `N`, and those of `s` and `f s` differ
by `f / |f|`. -/
theorem exists_hasCurvature (h : HasChernForm 𝓘(ℝ, E) j N w) :
    ∃ (B : Manifold.HermitianLineConnection 𝓘(ℝ, E) M)
      (σ : ∀ {W : X.left.Opens} (s : Γ(N, W)), IsGenerator N s → B.Index), B.HasCurvature w ∧
        ∀ {W : X.left.Opens} (s : Γ(N, W)) (hs : IsGenerator N s) (f : Γ(X.left, W))
          (hf : IsGenerator N (f • s)), ∀ x ∈ pointsOver j W, x ∈ B.domain (σ s hs) ∧
            inner ℂ (B.frame (σ s hs) x) (B.frame (σ (f • s) hf) x) =
              evalOrZero f (j x) / (‖evalOrZero f (j x)‖ : ℂ) :=
  h.exists_connection

/-- Chern forms are smooth and closed. -/
theorem isSmoothForm_and_extDeriv_eq_zero (h : HasChernForm 𝓘(ℝ, E) j N w) :
    Manifold.IsSmoothForm 𝓘(ℝ, E) w ∧ Manifold.extDeriv 𝓘(ℝ, E) w = 0 := by
  obtain ⟨B, -, hB, -⟩ := h.exists_connection
  exact ⟨hB.isSmoothForm, hB.extDeriv_eq_zero⟩

/-- The complex structure is differentiable. -/
theorem differentiableAt_of_isComplexStructure (h : IsComplexStructure 𝓘(ℝ, E) j J) (x : M) :
    DifferentiableAt ℝ (endomorphismInChart J x) (extChartAt 𝓘(ℝ, E) x x) := by
  have h' := h.contDiffWithinAt_inChart x
  rw [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ] at h'
  exact h'.differentiableAt (by simp)

/-- **The Chern forms of a line bundle.**  They differ by the forms `d (du ∘ J)` of smooth functions
`u`: multiplying the metric by `exp u` adds `(1/4π) d (du ∘ J)`. -/
theorem hasChernForm_iff (hJ : IsComplexStructure 𝓘(ℝ, E) j J) (h : HasChernForm 𝓘(ℝ, E) j N w) :
    HasChernForm 𝓘(ℝ, E) j N w' ↔ ∃ u : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u ∧ ∀ x,
      w' x = w x + (4 * Real.pi)⁻¹ • Manifold.extDeriv 𝓘(ℝ, E) (twistedDifferential J u) x := by
  obtain ⟨hN, J₁, hJ₁, h, hh, hw⟩ := h
  obtain rfl := eq_of_isComplexStructure hJ hJ₁
  have hU : ∀ W : X.left.Opens, IsOpen (j ⁻¹' pointsIn W) := fun W =>
    (isOpen_pointsIn W).preimage hJ.1.continuous
  have hlog : ∀ {h : ∀ {W : X.left.Opens}, Γ(N, W) → M → ℝ}, IsHermitianMetric 𝓘(ℝ, E) j N h →
      ∀ {W : X.left.Opens} (s : Γ(N, W)), IsGenerator N s → ∀ x, j x ∈ pointsIn W →
        ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => Real.log (h s y)) x := fun hh W s hs x hx =>
    ((Real.contDiffAt_log (n := ∞)).2 ((hh.2 s hs).2 x hx).ne').contMDiffAt.comp x
      ((hh.2 s hs).1.contMDiffAt ((hU W).mem_nhds hx))
  have hadd : ∀ {u : M → ℝ}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u →
      ∀ {W : X.left.Opens} (s : Γ(N, W)), IsGenerator N s → ∀ x, j x ∈ pointsIn W → ∀ {φ : M → ℝ},
        (∀ y, j y ∈ pointsIn W → φ y = Real.log (h s y) + u y) →
          (4 * Real.pi)⁻¹ • Manifold.extDeriv 𝓘(ℝ, E) (twistedDifferential J φ) x =
            w x + (4 * Real.pi)⁻¹ • Manifold.extDeriv 𝓘(ℝ, E) (twistedDifferential J u) x :=
    fun {u} hu W s hs x hx φ hφ => by
      have e : φ =ᶠ[𝓝 x] (fun y => Real.log (h s y)) + u :=
        Filter.eventually_of_mem ((hU W).mem_nhds hx) hφ
      rw [extDeriv_twistedDifferential_congr J e, extDeriv_twistedDifferential_add J
        ((hlog hh s hs x hx).of_le ENat.LEInfty.out) ((hu x).of_le ENat.LEInfty.out)
        (differentiableAt_of_isComplexStructure hJ x), smul_add]
      exact congrArg (· + _) (hw s hs x hx).symm
  constructor
  · rintro ⟨-, J₂, hJ₂, h', hh', hw'⟩
    obtain rfl := eq_of_isComplexStructure hJ hJ₂
    obtain ⟨u, hu⟩ := exists_log_eq_log_add (j := j) (h := h) (h' := h')
      (fun hW t f x hx => hh.1 hW t f x hx) (fun hW t f x hx => hh'.1 hW t f x hx)
      (fun t ht => (hh.2 t ht).2) (fun t ht => (hh'.2 t ht).2) hN
    have hus : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u := fun x => by
      obtain ⟨W, s, hs, hx⟩ := exists_isGenerator_pointsIn hN (j x)
      refine ((hlog hh' s hs x hx).sub (hlog hh s hs x hx)).congr_of_eventuallyEq ?_
      refine Filter.eventually_of_mem ((hU W).mem_nhds hx) fun y hy => ?_
      exact eq_sub_of_add_eq' (hu s hs y hy).symm
    refine ⟨u, hus, fun x => ?_⟩
    obtain ⟨W, s, hs, hx⟩ := exists_isGenerator_pointsIn hN (j x)
    exact (hw' s hs x hx).trans (hadd hus s hs x hx fun y hy => hu s hs y hy)
  · rintro ⟨u, hu, hw'⟩
    refine ⟨hN, J, hJ, fun t x => Real.exp (u x) * h t x, ⟨fun hW t f x hx =>
      (congrArg (Real.exp (u x) * ·) (hh.1 hW t f x hx)).trans (mul_left_comm _ _ _), fun t ht =>
        ⟨(Real.contDiff_exp.contMDiff.comp hu).contMDiffOn.smul (hh.2 t ht).1,
          fun x hx => mul_pos (Real.exp_pos _) ((hh.2 t ht).2 x hx)⟩⟩,
      fun s hs x hx => (hw' x).trans (hadd hu s hs x hx fun y hy => ?_).symm⟩
    rw [Real.log_mul (Real.exp_pos _).ne' ((hh.2 s hs).2 y hy).ne', Real.log_exp, add_comm]

/-- **Tensor products**: Chern forms add up. -/
theorem hasChernForm_tensorObj (h : HasChernForm 𝓘(ℝ, E) j N w)
    (h' : HasChernForm 𝓘(ℝ, E) j N' w') :
    HasChernForm 𝓘(ℝ, E) j (tensorObj N N') fun x => w x + w' x := by
  obtain ⟨hN, J, hJ, h, hh, hw⟩ := h
  obtain ⟨hN', J₂, hJ₂, h', hh', hw'⟩ := h'
  obtain rfl := eq_of_isComplexStructure hJ hJ₂
  have hU : ∀ W : X.left.Opens, IsOpen (j ⁻¹' pointsIn W) := fun W =>
    (isOpen_pointsIn W).preimage hJ.1.continuous
  obtain ⟨k, hk, hk'⟩ := exists_tensor_metric hJ.1.continuous
    (fun f x hx => (hJ.2.1 f).1.contMDiffAt ((hU _).mem_nhds hx))
    (fun f x hx v => (hJ.2.1 f).2 x hx v)
    (differentiableAt_of_isComplexStructure hJ)
    (h := h) (h' := h') (fun hW t f x hx => hh.1 hW t f x hx) (fun hW t f x hx => hh'.1 hW t f x hx)
    (fun t ht x hx => ⟨(hh.2 t ht).2 x hx, (hh.2 t ht).1.contMDiffAt ((hU _).mem_nhds hx)⟩)
    (fun t ht x hx => ⟨(hh'.2 t ht).2 x hx, (hh'.2 t ht).1.contMDiffAt ((hU _).mem_nhds hx)⟩) hN hN'
  refine ⟨hN.tensorObj hN', J, hJ, k, ⟨hk, fun t ht => ⟨fun x hx =>
    (hk' t ht x hx).2.1.contMDiffWithinAt, fun x hx => (hk' t ht x hx).1⟩⟩, fun t ht x hx => ?_⟩
  obtain ⟨V, s, s', hs, hs', hV, e⟩ := (hk' t ht x hx).2.2
  refine (congrArg₂ (· + ·) (hw s hs x hV) (hw' s' hs' x hV)).trans ((smul_add _ _ _).symm.trans ?_)
  exact congrArg ((4 * Real.pi)⁻¹ • ·) e.symm

end General

section ProjectiveLine

attribute [local instance] linePointsChartedSpace isManifold_linePoints

/-- Multiplication by `i` is the complex structure of the projective line. -/
theorem isComplexStructure_lineI : IsComplexStructure 𝓘(ℝ, ℂ) lineInclusion lineI :=
  ⟨.id, fun f => ⟨fun _ hx => (contMDiffAt_evalOrZero_linePoints f hx).contMDiffWithinAt,
    fun _ hx v => mvfderiv_evalOrZero_lineI f hx v⟩, fun _ _ h => eq_zero_of_mvfderiv_lineRatio h⟩

/-- **The Fubini–Study metric** on `𝒪(m)`.  With `z` the quotient of the other homogeneous
coordinate by a homogeneous coordinate, the `m`-th power of this coordinate has length `(1 +
|z|²)^(-m/2)`, and the Chern form is `m` times the Fubini–Study form. -/
theorem hasChernForm_twist (m : ℕ) :
    (∃ h : ∀ {W : (projectiveLine ℂ).left.Opens}, Γ(lineTwist m, W) → LinePoints → ℝ,
      IsHermitianMetric 𝓘(ℝ, ℂ) lineInclusion (lineTwist m) h ∧
        ∀ i, ∀ x ∈ pointsOver lineInclusion (lineChart i),
          h (coordinatePower m i) x = ((1 + ‖lineCoord i x‖ ^ 2) ^ m)⁻¹) ∧
      HasChernForm 𝓘(ℝ, ℂ) lineInclusion (lineTwist m) fun x => (m : ℝ) • fubiniStudy x := by
  obtain ⟨h, h1, h2, h3⟩ := exists_fubiniStudyMetric m
  have hh : IsHermitianMetric 𝓘(ℝ, ℂ) lineInclusion (lineTwist m) h := ⟨h1, fun t ht =>
    ⟨fun x hx => (h3 t ht x hx).2.1.contMDiffWithinAt, fun x hx => (h3 t ht x hx).1⟩⟩
  refine ⟨⟨h, hh, h2⟩, isInvertible_twist _ m, lineI, isComplexStructure_lineI, h, hh,
    fun {W} t ht x hx => Eq.trans ?_ (congrArg ((4 * Real.pi)⁻¹ • ·) (h3 t ht x hx).2.2).symm⟩
  dsimp only
  rw [smul_smul, inv_mul_cancel_left₀ (by positivity)]

/-- **The degree.**  A multiple `c` of the Fubini–Study form is a Chern form of `𝒪(m)` exactly when
`c` is `m`. -/
theorem hasChernForm_twist_iff (m : ℕ) (c : ℝ) :
    HasChernForm 𝓘(ℝ, ℂ) lineInclusion (lineTwist m) (fun x => c • fubiniStudy x) ↔ c = m := by
  refine ⟨?_, fun h => h ▸ (hasChernForm_twist m).2⟩
  rintro ⟨-, J, hJ, h, hh, hw⟩
  obtain rfl := eq_of_isComplexStructure hJ isComplexStructure_lineI
  rw [eq_mul_of_extDeriv_log (a := 2) (by positivity) (fun hW t f x hx => hh.1 hW t f x hx)
    (fun t ht => (hh.2 t ht).2) (fun t ht => (hh.2 t ht).1) fun t ht x hx => hw t ht x hx]
  field_simp
  norm_num

/-- The integral of this Chern form is the degree. -/
theorem integral_eq_of_hasChernForm {m : ℕ} {c : ℝ}
    (h : HasChernForm 𝓘(ℝ, ℂ) lineInclusion (lineTwist m) fun x => c • fubiniStudy x) :
    ∫ z : ℂ, c * fubiniStudy ((linePointsChart 0).symm z) ![(1 : ℂ), Complex.I] = m := by
  rw [MeasureTheory.integral_const_mul, (hasChernForm_twist_iff m c).1 h]
  refine (congrArg ((m : ℝ) * ·) (Eq.trans (congrArg (MeasureTheory.integral _)
    (funext fun z => ?_)) integral_inv_pi_mul_sq)).trans (mul_one _)
  have h : chartAt ℂ ((linePointsChart 0).symm z) = linePointsChart 0 :=
    if_pos ((linePointsChart 0).map_target trivial)
  rw [fubiniStudy_one_I, h, (linePointsChart 0).right_inv trivial]

/-- A single point is not an open set of the projective line. -/
theorem not_hasChernForm_point (p : LinePoints) (N : (projectiveLine ℂ).left.Modules)
    (w : (x : Unit) → TangentSpace 𝓘(ℝ, Unit) x [⋀^Fin 2]→L[ℝ] ℝ) :
    ¬ HasChernForm 𝓘(ℝ, Unit) (fun _ => p) N w := fun ⟨_, _, h, _⟩ =>
  not_isOpenEmbedding_const p h.1

/-- A wrong smooth structure: for the embedding of the plane by `z ↦ |z|² z` the differentials of
regular functions do not separate tangent vectors at the origin. -/
theorem not_hasChernForm_warpedChart (N : (projectiveLine ℂ).left.Modules)
    (w : (z : ℂ) → TangentSpace 𝓘(ℝ, ℂ) z [⋀^Fin 2]→L[ℝ] ℝ) :
    ¬ HasChernForm 𝓘(ℝ, ℂ) warpedChart N w := fun ⟨_, _, h, _⟩ =>
  one_ne_zero (α := ℂ) (h.2.2 0 (1 : ℂ) fun f hf => by
    obtain ⟨c, hc⟩ := mvfderiv_evalOrZero_warpedChart f hf
    exact (hc 1).trans (by simp [(hasFDerivAt_warp 0).fderiv]))

end ProjectiveLine

end StatementNotions.ChernFormSanity
