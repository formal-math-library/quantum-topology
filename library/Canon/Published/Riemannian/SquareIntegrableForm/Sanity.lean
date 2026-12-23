import Canon.Lemmas.Checks.HodgeStar
import Canon.Lemmas.Manifold.FlatTorusVolumeMeasure
import Canon.Lemmas.Manifold.HodgeDecomposition.Operator
import Canon.Lemmas.Manifold.HodgeDecomposition.TopDensity
import Canon.Lemmas.Manifold.WedgeAlgebra.AlternatizeWedge
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise
import Canon.Manifold.DeRham
import Canon.Published.Riemannian.SquareIntegrableForm
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Square-integrable differential forms: first properties

* The inner product of forms may be taken in any orthonormal basis.
* The smooth forms are dense in the Hilbert space, and different smooth forms stay different.
* On an oriented manifold the inner product of two real smooth forms is `∫ α ∧ ⋆β`.
* In degree zero the Hilbert space is the space `L²(M)` of square-integrable functions, so it has
  elements which are not smooth.
* Above the dimension of the manifold it is zero.
-/

namespace Published.Riemannian

open Bundle MeasureTheory Module Set UniformSpace
open scoped Manifold ContDiff InnerProductSpace ComplexConjugate Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}

/-- The inner product of two forms at a point, in an arbitrary orthonormal basis. -/
theorem formInner_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α β : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] 𝕜) {x : M}
    (b : Basis ι ℝ (TangentSpace (𝓡 n) x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    formInner g α β x = (k.factorial : ℝ)⁻¹ • ∑ f : Fin k → ι, ⟪α x (b ∘ f), β x (b ∘ f)⟫_𝕜 := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have _ : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have hon : Orthonormal ℝ b := orthonormal_iff_ite.2 hb
  rw [← b.coe_toOrthonormalBasis hon]
  exact congrArg _ (Links.sum_inner_comp_eq (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)) _ _ _)

/-- On a surface a form of degree two has length one where it takes the value one on an orthonormal
basis. -/
theorem formInner_area {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S]
    {g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S => TangentSpace (𝓡 2) x)}
    (α : (x : S) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ) {x : S}
    (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (hα : α x b = 1) :
    formInner g α α x = 1 := by
  have h0 : ∀ i : Fin 2, α x ![b i, b i] = 0 := fun i =>
    (α x).map_eq_zero_of_eq ![b i, b i] (i := 0) (j := 1) rfl (by decide)
  have hb' : ![b 0, b 1] = b := by
    funext i
    fin_cases i <;> rfl
  have h1 : α x ![b 0, b 1] = 1 := by rw [hb', hα]
  have h2 : α x ![b 1, b 0] = -1 := by
    have h3 := (α x).toAlternatingMap.map_swap ![b 0, b 1] (i := 0) (j := 1) (by decide)
    have h4 : ![b 0, b 1] ∘ Equiv.swap 0 1 = ![b 1, b 0] := by
      funext i
      fin_cases i <;> rfl
    rw [h4] at h3
    exact h3.trans (congrArg Neg.neg h1)
  rw [formInner_eq α α b hb, ← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  have h6 : ∀ i j : Fin 2, b ∘ (finTwoArrowEquiv (Fin 2)).symm (i, j) = ![b i, b j] := by
    intro i j
    funext l
    fin_cases l <;> rfl
  simp only [h6, Fin.sum_univ_two, h0, h1, h2]
  norm_num

/-- The inner product of two forms of degree zero is that of their values. -/
theorem formInner_zero (α β : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 0]→L[ℝ] 𝕜) (x : M) :
    formInner g α β x = ⟪α x ![], β x ![]⟫_𝕜 := by
  simp [formInner, Subsingleton.elim _ (![] : Fin 0 → TangentSpace (𝓡 n) x)]

/-- The values of a smooth form of degree zero form a continuous function. -/
theorem continuous_zeroForm (α : smoothForms (n := n) (M := M) 𝕜 0) :
    Continuous fun x => α.1 x ![] := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  simpa [Subsingleton.elim _ (![] : Fin 0 → _)] using
    Links.continuousAt_form_apply α.2 (X := fun i => i.elim0) (x := x) fun i => i.elim0

omit [IsManifold (𝓡 n) ∞ M] in
/-- A point of a manifold of positive dimension lies in the closure of the part of its chart where
the first coordinate is larger, or smaller, than at the point. -/
theorem mem_closure_side [NeZero n] {c : ℝ} (hc : c ≠ 0) (p : M) :
    p ∈ closure ((chartAt (EuclideanSpace ℝ (Fin n)) p).source ∩
      (chartAt (EuclideanSpace ℝ (Fin n)) p) ⁻¹'
        {y | 0 < c * (y 0 - chartAt (EuclideanSpace ℝ (Fin n)) p p 0)}) := by
  set φ := chartAt (EuclideanSpace ℝ (Fin n)) p
  have hT : Filter.Tendsto (fun t : ℝ => φ p + (t * c) • EuclideanSpace.single (0 : Fin n) (1 : ℝ))
      (𝓝[>] 0) (𝓝 (φ p)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have h : Continuous fun t : ℝ => φ p + (t * c) • EuclideanSpace.single (0 : Fin n) (1 : ℝ) := by
      fun_prop
    simpa using h.tendsto 0
  have hp : p ∈ φ.source := mem_chart_source _ p
  have h1 : Filter.Tendsto (fun t : ℝ =>
      φ.symm (φ p + (t * c) • EuclideanSpace.single (0 : Fin n) (1 : ℝ))) (𝓝[>] 0) (𝓝 p) := by
    have h := (φ.continuousAt_symm (φ.map_source hp)).tendsto.comp hT
    rwa [φ.left_inv hp] at h
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [hT (φ.open_target.mem_nhds (φ.map_source hp)), self_mem_nhdsWithin] with t ht h0
  refine ⟨φ.map_target ht, ?_⟩
  rw [mem_preimage, φ.right_inv ht]
  have hc' : 0 < c * c := mul_self_pos.2 hc
  have h0' : (0 : ℝ) < t := h0
  simpa [mul_left_comm c t c] using mul_pos h0' hc'

/-- The smooth real forms are those of the de Rham complex. -/
theorem smoothForms_real : smoothForms (n := n) (M := M) ℝ k = Manifold.smoothForms (𝓡 n) M k :=
  rfl

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- The inner product of smooth forms in the Hilbert space. -/
theorem inner_coe (α β : SmoothForm g 𝕜 k) :
    ⟪(α : SquareIntegrableForm g 𝕜 k), β⟫_𝕜 =
      ∫ x, formInner g α.1 β.1 x ∂(Riemannian.volumeMeasure g) :=
  Completion.inner_coe α β

/-- On the flat torus `ℝ² / ℤ²` the area form `dx ∧ dy` is an element of norm one. -/
theorem exists_norm_torus_eq_one :
    ∃ α : SmoothForm (Manifold.FlatTorus.metric 2) ℝ 2,
      (∀ q, α.1 q (EuclideanSpace.basisFun (Fin 2) ℝ) = 1) ∧
        ‖(α : SquareIntegrableForm (Manifold.FlatTorus.metric 2) ℝ 2)‖ = 1 := by
  set b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hF : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  let A : EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ := b.toBasis.orientation.volumeFormL rfl
  have hA : A b = 1 := by
    have h1 := b.toBasis.orientation.volumeForm_robust b rfl
    exact (congrArg (fun f => f b) h1).trans b.toBasis.det_self
  let α : SmoothForm (Manifold.FlatTorus.metric 2) ℝ 2 :=
    ⟨fun _ => A, (Manifold.FlatTorus.isSmoothForm_iff _).2 contDiff_const⟩
  refine ⟨α, fun _ => hA, ?_⟩
  have h2 : ∀ q, formInner (Manifold.FlatTorus.metric 2) α.1 α.1 q = 1 := fun q =>
    formInner_area α.1 b.toBasis b.inner_eq_ite hA
  have h3 : ⟪(α : SquareIntegrableForm (Manifold.FlatTorus.metric 2) ℝ 2), α⟫_ℝ = 1 := by
    rw [inner_coe]
    simp only [h2]
    rw [Manifold.FlatTorus.volumeMeasure_metric]
    simp
  rw [norm_eq_sqrt_real_inner, h3, Real.sqrt_one]

/-- The smooth forms are dense in the Hilbert space. -/
theorem denseRange_coe :
    DenseRange fun α : SmoothForm g 𝕜 k => (α : SquareIntegrableForm g 𝕜 k) :=
  Completion.denseRange_coe

/-- Different smooth forms give different elements of the Hilbert space. -/
theorem coe_injective :
    Function.Injective fun α : SmoothForm g 𝕜 k => (α : SquareIntegrableForm g 𝕜 k) :=
  Completion.coe_injective _

/-- On an oriented manifold the inner product of real forms is `∫ α ∧ ⋆β`. -/
theorem inner_coe_eq_integral_wedge_hodgeStar [NeZero n] (o : Manifold.Orientation (𝓡 n) M)
    {l : ℕ} (h : k + l = n) (α β : SmoothForm g ℝ k) :
    ⟪(α : SquareIntegrableForm g ℝ k), β⟫_ℝ =
      Manifold.integral (𝓡 n) o (Manifold.wedgeForms α.1 (Manifold.hodgeStar g o l β.1)) := by
  subst h
  have hα : Manifold.IsSmoothForm (𝓡 (k + l)) α.1 := α.2
  have hβ : Manifold.IsSmoothForm (𝓡 (k + l)) (Manifold.hodgeStar g o l β.1) :=
    Manifold.IsSmoothForm.hodgeStar β.2 l
  have hs : Manifold.IsSmoothForm (𝓡 (k + l))
      (Manifold.wedgeForms α.1 (Manifold.hodgeStar g o l β.1)) := by
    obtain ⟨B, hB⟩ := Manifold.WedgeAlgebra.exists_continuousBilinear_wedgeAt
      (E := EuclideanSpace ℝ (Fin (k + l))) (A := ℝ) (p := k) (q := l)
    intro x₀
    refine ((B.contDiff.comp_contDiffOn (hα x₀)).clm_apply (hβ x₀)).congr fun z _ => ?_
    refine Eq.trans ?_ (hB _ _).symm
    exact (Manifold.WedgeAlgebra.wedgeAt_compContinuousLinearMap
      (E := EuclideanSpace ℝ (Fin (k + l))) (F := EuclideanSpace ℝ (Fin (k + l))) _ _ _).symm
  rw [inner_coe, Manifold.integral_eq_integral_topDensity (g := g) hs]
  refine integral_congr_ae (.of_forall fun x => ?_)
  obtain ⟨B, hB, hBn, hBo⟩ := Manifold.isPosOrthoFrame_positiveFrameMap (g := g) (o := o)
    (mem_extChartAt_source (I := 𝓡 (k + l)) x)
  have : Nontrivial (EuclideanSpace ℝ (Fin (k + l))) := inferInstance
  have h1 := (Checks.HodgeStar.eq_manifoldHodgeStar_iff g o finrank_euclideanSpace_fin.symm β.1
    (Manifold.hodgeStar g o l β.1)).1 rfl α.1 x B hBn hBo
  refine (formInner_eq α.1 β.1 B hBn).trans ?_
  simp only [Manifold.topDensity, hB]
  refine Eq.trans ?_ h1.symm
  simp [mul_comm]

/-- The function of the values of a smooth form of degree zero, as an element of `L²(M)`. -/
noncomputable def zeroFormToLp : SmoothForm g 𝕜 0 →ₗ[𝕜] Lp 𝕜 2 (Riemannian.volumeMeasure g) :=
  haveI := Riemannian.volumeMeasure_isFiniteMeasure g
  (ContinuousMap.toLp 2 (Riemannian.volumeMeasure g) 𝕜).toLinearMap ∘ₗ
    { toFun := fun α => ⟨fun x => α.1 x ![], continuous_zeroForm α⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The element of `L²(M)` of a form of degree zero is represented by its values. -/
theorem coeFn_zeroFormToLp (α : SmoothForm g 𝕜 0) :
    zeroFormToLp α =ᵐ[Riemannian.volumeMeasure g] fun x => α.1 x ![] :=
  haveI := Riemannian.volumeMeasure_isFiniteMeasure g
  ContinuousMap.coeFn_toLp (Riemannian.volumeMeasure g) _

/-- The map from forms of degree zero to `L²(M)` keeps the norm. -/
theorem norm_zeroFormToLp (α : SmoothForm g 𝕜 0) : ‖zeroFormToLp α‖ = ‖α‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜), norm_eq_sqrt_re_inner (𝕜 := 𝕜) α, L2.inner_def]
  refine congrArg (fun z : 𝕜 => √(RCLike.re z)) (integral_congr_ae ?_)
  filter_upwards [coeFn_zeroFormToLp α] with x hx
  rw [hx, formInner_zero]

/-- The functions of smooth forms of degree zero are dense in `L²(M)`. -/
theorem denseRange_zeroFormToLp :
    DenseRange (zeroFormToLp : SmoothForm g 𝕜 0 → Lp 𝕜 2 (Riemannian.volumeMeasure g)) := by
  have _ := Riemannian.volumeMeasure_isFiniteMeasure g
  have hc : Dense {f : C(M, 𝕜) | ContMDiff (𝓡 n) 𝓘(ℝ, 𝕜) ∞ f} := by
    refine Metric.dense_iff.2 fun f ε hε => ?_
    obtain ⟨u, hu, -⟩ := f.continuous.exists_contMDiff_approx (𝓡 n) (⊤ : ℕ∞)
      (continuous_const (y := ε)) fun _ => hε
    exact ⟨⟨u, u.contMDiff.continuous⟩, (ContinuousMap.dist_lt_iff hε).2 hu, u.contMDiff⟩
  have _ := Manifold.metrizableSpace (𝓡 n) M
  refine ((ContinuousMap.toLp_denseRange 𝕜 (Riemannian.volumeMeasure g) 𝕜 (p := 2)
    (by simp)).dense_image (ContinuousMap.toLp 2 _ 𝕜).continuous hc).mono ?_
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨⟨fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 n) x) (Fin 0) (f x),
    (Manifold.isSmoothForm_constOfIsEmpty_iff f).2 hf⟩, rfl⟩

/-- In degree zero the Hilbert space of square-integrable forms is `L²(M)`. -/
theorem exists_equiv_lp : ∃ Φ : SquareIntegrableForm g 𝕜 0 ≃ₗᵢ[𝕜]
    Lp 𝕜 2 (Riemannian.volumeMeasure g), ∀ α : SmoothForm g 𝕜 0,
      Φ α =ᵐ[Riemannian.volumeMeasure g] fun x => α.1 x ![] := by
  refine ⟨(LinearEquiv.refl 𝕜 (SmoothForm g 𝕜 0)).extendOfIsometry
    (Completion.toComplL (𝕜 := 𝕜) (E := SmoothForm g 𝕜 0)).toLinearMap zeroFormToLp
    Completion.denseRange_coe denseRange_zeroFormToLp fun α => ?_, fun α => ?_⟩
  · exact (norm_zeroFormToLp α).trans (Completion.norm_coe α).symm
  · refine Filter.EventuallyEq.trans (.of_eq ?_) (coeFn_zeroFormToLp α)
    exact congrArg (fun f : Lp 𝕜 2 (Riemannian.volumeMeasure g) => (f : M → 𝕜))
      (LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ α)

/-- In positive dimension the Hilbert space has elements which are not smooth forms. -/
theorem exists_forall_ne_coe [NeZero n] [Nonempty M] :
    ∃ a : SquareIntegrableForm g 𝕜 0, ∀ α : SmoothForm g 𝕜 0, a ≠ α := by
  have _ := Riemannian.volumeMeasure_isFiniteMeasure g
  have _ := Riemannian.volumeMeasure_isOpenPosMeasure g
  obtain ⟨Φ, hΦ⟩ := exists_equiv_lp (g := g) (𝕜 := 𝕜)
  obtain ⟨p⟩ := ‹Nonempty M›
  set φ := chartAt (EuclideanSpace ℝ (Fin n)) p
  have ho : ∀ c : ℝ, IsOpen (φ.source ∩ φ ⁻¹' {y | 0 < c * (y 0 - φ p 0)}) := fun c =>
    φ.isOpen_inter_preimage (isOpen_lt continuous_const (by fun_prop))
  refine ⟨Φ.symm (indicatorConstLp 2 (ho 1).measurableSet (measure_ne_top _ _) 1), fun α h => ?_⟩
  have h1 : (fun x => α.1 x ![]) =ᵐ[Riemannian.volumeMeasure g]
      (φ.source ∩ φ ⁻¹' {y | 0 < 1 * (y 0 - φ p 0)}).indicator fun _ => (1 : 𝕜) := by
    have h2 := hΦ α
    rw [← h, Φ.apply_symm_apply] at h2
    exact h2.symm.trans indicatorConstLp_coeFn
  have key : ∀ (c : ℝ) (z : 𝕜), c ≠ 0 → (∀ x ∈ φ.source ∩ φ ⁻¹' {y | 0 < c * (y 0 - φ p 0)},
      (φ.source ∩ φ ⁻¹' {y | 0 < 1 * (y 0 - φ p 0)}).indicator (fun _ => (1 : 𝕜)) x = z) →
        α.1 p ![] = z := fun c z hc hz => by
    have h3 : EqOn (fun x => α.1 x ![]) (fun _ => z)
        (φ.source ∩ φ ⁻¹' {y | 0 < c * (y 0 - φ p 0)}) := by
      refine Measure.eqOn_open_of_ae_eq (μ := Riemannian.volumeMeasure g) ?_ (ho c)
        (continuous_zeroForm α).continuousOn continuousOn_const
      filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem (ho c).measurableSet] with x hx hx'
      exact hx.trans (hz x hx')
    exact h3.closure (continuous_zeroForm α) continuous_const (mem_closure_side hc p)
  refine one_ne_zero (α := 𝕜) ((key 1 1 one_ne_zero fun x hx => indicator_of_mem hx _).symm.trans
    (key (-1) 0 (by norm_num) fun x hx => indicator_of_notMem (fun hx' => ?_) _))
  have h4 : 0 < 1 * (φ x 0 - φ p 0) := hx'.2
  have h5 : 0 < -1 * (φ x 0 - φ p 0) := hx.2
  linarith

/-- Above the dimension of the manifold the Hilbert space is zero. -/
theorem subsingleton_of_lt (h : n < k) : Subsingleton (SquareIntegrableForm g 𝕜 k) := by
  have h0 : ∀ α : SmoothForm g 𝕜 k, α = 0 := fun α => Subtype.ext (funext fun x =>
    ContinuousAlternatingMap.toAlternatingMap_injective (Basis.ext_alternating
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis fun v hv =>
        absurd (Fintype.card_le_of_injective v hv) (by simpa using h)))
  refine ⟨fun a b => ?_⟩
  have h1 : ∀ a : SquareIntegrableForm g 𝕜 k, a = 0 := fun a => by
    induction a using Completion.induction_on with
    | hp => exact isClosed_eq continuous_id continuous_const
    | ih α => rw [h0 α, Completion.coe_zero]
  rw [h1 a, h1 b]

end Published.Riemannian
