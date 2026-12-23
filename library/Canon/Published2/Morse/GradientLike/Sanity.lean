/-
Tests for Morse charts, gradient-like vector fields and self-indexing functions.
-/
import Canon.Published2.Morse.GradientLike
import Canon.Export.Manifold.PseudoGradient.Sanity
import Canon.HeegaardFloer.SpinClass
import Canon.Lemmas.Analysis.MorseLemma
import Canon.Lemmas.Manifold.CubicLine
import Canon.Lemmas.Manifold.HalfLineField
import Canon.Lemmas.Manifold.MorseInvariance
import Canon.Models.Export.CliffordMorseDiagram
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.LinearAlgebra.Trace

/-!
# Tests for Morse charts, gradient-like vector fields and self-indexing functions

The linear fields and their orbits; the index of a Morse chart is the index of the function there,
and that of a linear chart depends on the field alone; the derivative along a gradient-like field,
its zeros and its linearisation; the comparison with pseudo-gradients, for which the field is the
Euclidean gradient in the charts, and with the standard zeros of the fields of Heegaard diagrams;
the Morse lemma in the plane; examples on `ℝⁿ`, on a half-line and on the three-sphere; and fields,
functions and coordinates that fail the definitions.
-/

noncomputable section

namespace Published2.Morse.GradientLikeSanity

open Set Filter Manifold
open scoped Manifold ContDiff Topology

open Export.Manifold.DiagQuadratic

section StandardField

/-- In the plane the standard field of index one is `(-x, y)`. -/
theorem standardField_plane (x y : ℝ) : standardField 1 !₂[x, y] = !₂[-x, y] := by
  ext i
  fin_cases i <;> simp [standardField]

/-- The standard field of index zero is the radial field. -/
theorem standardField_zero {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : standardField 0 v = v := by
  ext i
  simp [standardField]

/-- The standard field of index `n` on `ℝⁿ` is the radial field pointing to the origin. -/
theorem standardField_dim {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : standardField n v = -v := by
  ext i
  simp [standardField]

/-- Beyond the dimension the index makes no difference. -/
theorem standardField_of_le {n k : ℕ} (h : n ≤ k) (v : EuclideanSpace ℝ (Fin n)) :
    standardField k v = standardField n v := by
  ext i
  simp [standardField, i.2.trans_le h]

/-- The orbits of the standard field: the first `k` coordinates decay and the others grow. -/
theorem hasDerivAt_orbit {n : ℕ} (k : ℕ) (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s => (WithLp.toLp 2 fun i => Real.exp (if (i : ℕ) < k then -s else s) * v i :
      EuclideanSpace ℝ (Fin n)))
      (standardField k (WithLp.toLp 2 fun i => Real.exp (if (i : ℕ) < k then -t else t) * v i))
      t := by
  have h : HasDerivAt (fun s (i : Fin n) => Real.exp (if (i : ℕ) < k then -s else s) * v i)
      (fun i => standardField k (WithLp.toLp 2 fun i =>
        Real.exp (if (i : ℕ) < k then -t else t) * v i) i) t := by
    refine hasDerivAt_pi.2 fun i => ?_
    by_cases h : (i : ℕ) < k
    · simpa [standardField, h] using (hasDerivAt_neg t).exp.mul_const (v i)
    · simpa [standardField, h] using (Real.hasDerivAt_exp t).mul_const (v i)
  exact (PiLp.hasFDerivAt_toLp 2 _).comp_hasDerivAt t h

end StandardField

section Signs

/-- The signs of the normal form of index `k`. -/
private def sign (n k : ℕ) (i : Fin n) : ℝ := if (i : ℕ) < k then -1 else 1

private theorem sign_eq (n k : ℕ) (i : Fin n) : sign n k i = 1 ∨ sign n k i = -1 := by
  rw [sign]
  split <;> simp

private theorem sign_ne_zero (n k : ℕ) (i : Fin n) : sign n k i ≠ 0 := by
  rw [sign]
  split <;> simp

private theorem sum_sign {n k : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, if (i : ℕ) < k then -v i ^ 2 else v i ^ 2) = quad (sign n k) v := by
  rw [quad_apply]
  exact Finset.sum_congr rfl fun i _ => by simp only [sign]; split <;> ring

private theorem ncard_sign {n k : ℕ} (hk : k ≤ n) : {i | sign n k i < 0}.ncard = k := by
  have : {i | sign n k i < 0} = {i : Fin n | (i : ℕ) < k} := by
    ext i
    simp only [sign, mem_ofPred_eq]
    split_ifs with h <;> simp [h]
  rw [this, Set.ncard_eq_toFinset_card']
  simp [Fin.card_filter_val_lt, hk]

private theorem standardField_eq {n k : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    standardField k v i = sign n k i * v i := by
  simp only [standardField, sign]
  split <;> ring

end Signs

section Charts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n k : ℕ} {p : M} {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- A smooth chart is a local diffeomorphism at each point of its domain. -/
theorem isLocalDiffeomorphAt (h : IsCentredChart I p φ) {x : M} (hx : x ∈ φ.source) :
    IsLocalDiffeomorphAt I (𝓡 n) ∞ φ x :=
  PartialDiffeomorph.isLocalDiffeomorphAt I (𝓡 n) ∞
    ⟨φ.toPartialEquiv, φ.open_source, φ.open_target, h.contMDiffOn, h.contMDiffOn_symm⟩ hx

/-- No chart is centred at a boundary point. -/
theorem isInteriorPoint (h : IsCentredChart I p φ) : I.IsInteriorPoint p :=
  ((isLocalDiffeomorphAt h h.mem_source).isInteriorPoint_iff (by simp)).2
    BoundarylessManifold.isInteriorPoint

/-- The number of coordinates is the dimension of the manifold. -/
theorem finrank_eq (h : IsCentredChart I p φ) : Module.finrank ℝ E = n := by
  have := ((isLocalDiffeomorphAt h h.mem_source).mfderivToContinuousLinearEquiv
    (by simp)).toLinearEquiv.finrank_eq
  exact this.trans finrank_euclideanSpace_fin

variable {f : M → ℝ} {ξ : ∀ x : M, TangentSpace I x}

private theorem eventuallyEq_comp (h : IsMorseChart I f p k φ) {x : M} (hx : x ∈ φ.source) :
    f =ᶠ[𝓝 x] (fun v => f p + quad (sign n k) v) ∘ φ := by
  filter_upwards [φ.open_source.mem_nhds hx] with y hy
  rw [Function.comp_apply, ← sum_sign]
  exact h.apply_eq y hy

private theorem contDiff_const_add_quad (c : ℝ) :
    ContDiff ℝ ∞ fun v => c + quad (sign n k) v := contDiff_const.add (contDiff_quad _)

private theorem fderiv_const_add_quad (c : ℝ) :
    fderiv ℝ (fun v => c + quad (sign n k) v) 0 = 0 := by
  rw [fderiv_const_add]
  exact ((isCriticalPoint_iff_fderiv.1 ((isCriticalPoint_quad_iff _ (sign_ne_zero n k) 0).2 rfl))).2

/-- The index of a Morse chart is the index of the function at its centre. So it is the same for
all Morse charts there. -/
theorem morseIndexB_eq (h : IsMorseChart I f p k φ) : morseIndexB I f p = k := by
  have hl := isLocalDiffeomorphAt h.toIsCentredChart h.mem_source
  have hq := contDiff_const_add_quad (n := n) (k := k) (f p)
  have h0 := fderiv_const_add_quad (n := n) (k := k) (f p)
  rw [← h.apply_eq_zero] at h0
  rw [morseIndex_of_eventuallyEq_comp (isInteriorPoint h.toIsCentredChart)
    (hl.contMDiffAt.of_le (by norm_cast))
    (hl.mfderivToContinuousLinearEquiv (by simp)).bijective
    (hq.of_le (by norm_cast)).contDiffAt h0 (eventuallyEq_comp h h.mem_source),
    show fderiv ℝ (fun v => f p + quad (sign n k) v) = fderiv ℝ (quad (sign n k)) from
      funext fun v => fderiv_const_add _,
    ← morseIndex_eq_sigNeg_fderiv, morseIndexB_quad, ncard_sign h.index_le]

/-- The centre of a Morse chart is a non-degenerate critical point. -/
theorem isNondegenerateCriticalPointB [FiniteDimensional ℝ E] (h : IsMorseChart I f p k φ) :
    IsNondegenerateCriticalPointB I f p := by
  have hl := isLocalDiffeomorphAt h.toIsCentredChart h.mem_source
  have hq := contDiff_const_add_quad (n := n) (k := k) (f p)
  have h0 := fderiv_const_add_quad (n := n) (k := k) (f p)
  rw [← h.apply_eq_zero] at h0
  refine isNondegenerateCriticalPoint_of_eventuallyEq_comp (isInteriorPoint h.toIsCentredChart)
    (hl.contMDiffAt.of_le (by norm_cast)) (hl.mfderivToContinuousLinearEquiv (by simp)).bijective
    (hq.of_le (by norm_cast)).contDiffAt h0 ?_ (eventuallyEq_comp h h.mem_source)
  rw [show fderiv ℝ (fun v => f p + quad (sign n k) v) = fderiv ℝ (quad (sign n k)) from
      funext fun v => fderiv_const_add _, h.apply_eq_zero]
  exact (isNondegenerateCriticalPoint_iff_fderiv.1
    (isNondegenerateCriticalPointB_quad _ (sign_ne_zero n k))).2

/-- Where a chart is a Morse chart of a function and linear for a field, the derivative of the
function along the field is twice the squared norm of the coordinates. -/
theorem mfderiv_apply_eq (h : IsMorseChart I f p k φ) (h' : IsLinearChart I ξ p k φ)
    {x : M} (hx : x ∈ φ.source) : mfderiv I 𝓘(ℝ, ℝ) f x (ξ x) = (2 * ‖φ x‖ ^ 2 : ℝ) := by
  have hl := isLocalDiffeomorphAt h.toIsCentredChart hx
  have hq := (contDiff_const_add_quad (n := n) (k := k) (f p)).differentiable (by simp) (φ x)
  rw [(eventuallyEq_comp h hx).mfderiv_eq, mfderiv_comp x hq.mdifferentiableAt
    (hl.mdifferentiableAt (by simp))]
  show (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun v => f p + quad (sign n k) v) (φ x)
    (mfderiv I (𝓡 n) φ x (ξ x)) : ℝ) = _
  rw [h'.mfderiv_apply x hx, mfderiv_eq_fderiv, fderiv_const_add]
  refine (fderiv_quad_apply _ _ _).trans ?_
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [standardField_eq, Real.norm_eq_abs, sq_abs]
  rcases sign_eq n k i with h | h <;> rw [h] <;> ring

/-- Where a chart is linear for a field, the field vanishes at the centre alone. -/
theorem eq_zero_iff_of_isLinearChart (h : IsLinearChart I ξ p k φ) {x : M} (hx : x ∈ φ.source) :
    ξ x = 0 ↔ x = p := by
  have hl := (isLocalDiffeomorphAt h.toIsCentredChart hx).mfderivToContinuousLinearEquiv (by simp)
  have h0 : ξ x = 0 ↔ standardField k (φ x) = 0 := by
    rw [← h.mfderiv_apply x hx]
    exact (map_eq_zero_iff _ (((isLocalDiffeomorphAt h.toIsCentredChart
      hx).mfderivToContinuousLinearEquiv (by simp)).injective)).symm
  have h1 : standardField k (φ x) = 0 ↔ φ x = 0 := by
    constructor
    · intro h
      ext i
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) h
      simpa [standardField_eq, sign_ne_zero] using this
    · intro h
      rw [h]
      ext i
      simp [standardField_eq]
  rw [h0, h1, ← h.apply_eq_zero]
  exact φ.injOn.eq_iff hx h.mem_source

/-- A gradient-like field vanishes exactly at the critical points of the function. -/
theorem eq_zero_iff (h : IsGradientLike I f ξ) (x : M) : ξ x = 0 ↔ IsCriticalPoint I f x := by
  by_cases hx : IsCriticalPoint I f x
  · obtain ⟨n, k, φ, -, hφ⟩ := h.exists_chart x hx
    simpa [hx] using (eq_zero_iff_of_isLinearChart hφ hφ.mem_source).2 rfl
  · refine iff_of_false (fun h0 => ?_) hx
    have := h.pos x hx
    rw [h0, map_zero] at this
    exact lt_irrefl _ this

/-- A function with a gradient-like field has only non-degenerate critical points. -/
theorem isNondegenerateCriticalPointB_of_isGradientLike [FiniteDimensional ℝ E]
    (h : IsGradientLike I f ξ) (hp : IsCriticalPoint I f p) :
    IsNondegenerateCriticalPointB I f p := by
  obtain ⟨n, k, φ, hφ, -⟩ := h.exists_chart p hp
  exact isNondegenerateCriticalPointB hφ

end Charts

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n k : ℕ}
  {φ : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin n))}

/-- The standard linear field as a linear map. -/
private def linearField (n k : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := standardField k
      map_add' := fun v w => by
        ext i
        simp only [standardField, PiLp.add_apply]
        split <;> ring
      map_smul' := fun c v => by
        ext i
        simp only [standardField, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split <;> ring }

private theorem trace_linearField (hk : k ≤ n) :
    LinearMap.trace ℝ _ (linearField n k).toLinearMap = n - 2 * k := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis, Matrix.trace]
  have : ∀ i, (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (linearField n k).toLinearMap).diag i =
      sign n k i := fun i => by
    simp [LinearMap.toMatrix_apply, linearField, standardField_eq]
  have h1 : (Finset.univ.filter fun i : Fin n => (i : ℕ) < k).card = k := by
    simp [Fin.card_filter_val_lt, hk]
  have h2 : ∀ i, sign n k i = 1 - 2 * if (i : ℕ) < k then 1 else 0 := fun i => by
    rw [sign]
    split <;> norm_num
  simp only [this, h2]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, h1]
  simp

/-- **Linearisation.** In a linear chart the derivative `A` of a vector field on a vector space at
its zero becomes the standard linear field. So `A` is an involution, and its trace is `n - 2 k`. -/
theorem linearisation_of_isLinearChart {ξ : E → E} {A : E →L[ℝ] E} (hξ : HasFDerivAt ξ A 0)
    (h : IsLinearChart 𝓘(ℝ, E) ξ (0 : E) k φ) :
    (∀ v, A (A v) = v) ∧ LinearMap.trace ℝ E A.toLinearMap = n - 2 * k := by
  have hl := isLocalDiffeomorphAt h.toIsCentredChart h.mem_source
  let T : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := hl.mfderivToContinuousLinearEquiv (by simp)
  have hT : (T : E →L[ℝ] EuclideanSpace ℝ (Fin n)) = fderiv ℝ φ 0 := mfderiv_eq_fderiv
  have hφ : ContDiffAt ℝ ∞ φ 0 := hl.contMDiffAt.contDiffAt
  have h1 := ((hφ.fderiv_right (m := 1) (by norm_cast)).differentiableAt
    (by simp)).hasFDerivAt.clm_apply hξ
  have h2 := ((linearField n k).hasFDerivAt (x := φ 0)).comp 0
    (hφ.differentiableAt (by simp)).hasFDerivAt
  have h3 : (fun v => fderiv ℝ φ v (ξ v)) =ᶠ[𝓝 0] linearField n k ∘ φ := by
    filter_upwards [φ.open_source.mem_nhds h.mem_source] with v hv
    have := h.mfderiv_apply v hv
    rwa [mfderiv_eq_fderiv] at this
  have h4 : ∀ v, T (A v) = linearField n k (T v) := fun v => by
    have := DFunLike.congr_fun (h1.unique (h2.congr_of_eventuallyEq h3)) v
    have h0 : ξ 0 = (0 : E) := (eq_zero_iff_of_isLinearChart h h.mem_source).2 rfl
    rw [h0, ← hT] at this
    simpa using this
  have h5 : ∀ v, linearField n k (linearField n k v) = v := fun v => by
    ext i
    change standardField k (standardField k v) i = v i
    rw [standardField_eq, standardField_eq, sign]
    split <;> ring
  refine ⟨fun v => T.injective (by rw [h4, h4, h5]), ?_⟩
  rw [← trace_linearField h.index_le, ← LinearMap.trace_conj' _ T.toLinearEquiv]
  congr 1
  refine LinearMap.ext fun v => ?_
  change T (A (T.symm v)) = linearField n k v
  rw [h4, T.apply_symm_apply]

/-- **The index of a linear chart** depends on the field alone: all linear charts of a field at a
point have the same index. -/
theorem index_eq_of_isLinearChart {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {ξ : ∀ x : M, TangentSpace I x}
    {p : M} {l : ℕ} {φ φ' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (h : IsLinearChart I ξ p k φ) (h' : IsLinearChart I ξ p l φ') : k = l := by
  have h0 : φ.symm 0 = p := by rw [← h.apply_eq_zero, φ.left_inv h.mem_source]
  -- in the coordinates of the first chart the second is linear for the standard field
  have key : IsLinearChart 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (linearField n k)
      (0 : EuclideanSpace ℝ (Fin n)) l (φ.symm.trans φ') := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, h'.index_le, fun x hx => ?_⟩
    · exact h'.contMDiffOn.comp (h.contMDiffOn_symm.mono fun x hx => hx.1) fun x hx => hx.2
    · exact h.contMDiffOn.comp (h'.contMDiffOn_symm.mono fun x hx => hx.1) fun x hx => hx.2
    · exact ⟨h.apply_eq_zero ▸ φ.map_source h.mem_source, mem_preimage.2 (h0 ▸ h'.mem_source)⟩
    · exact (congrArg φ' h0).trans h'.apply_eq_zero
    · have h1 : MDifferentiableAt (𝓡 n) I φ.symm x :=
        (h.contMDiffOn_symm.contMDiffAt (φ.open_target.mem_nhds hx.1)).mdifferentiableAt (by simp)
      have h2 := isLocalDiffeomorphAt h.toIsCentredChart (φ.map_target hx.1)
      have h3 := (isLocalDiffeomorphAt h'.toIsCentredChart hx.2).mdifferentiableAt (by simp)
      have h4 : mfderiv (𝓡 n) I φ.symm x (standardField k x) = ξ (φ.symm x) := by
        refine (h2.mfderivToContinuousLinearEquiv (by simp)).injective ?_
        refine (mfderiv_comp_apply x (h2.mdifferentiableAt (by simp)) h1 _).symm.trans ?_
        have h5 : φ ∘ φ.symm =ᶠ[𝓝 x] id :=
          eventually_of_mem (φ.open_target.mem_nhds hx.1) fun y hy => φ.right_inv hy
        rw [h5.mfderiv_eq, mfderiv_id]
        exact ((h.mfderiv_apply _ (φ.map_target hx.1)).trans
          (congrArg _ (φ.right_inv hx.1))).symm
      exact (mfderiv_comp_apply x h3 h1 _).trans
        ((congrArg _ h4).trans (h'.mfderiv_apply _ hx.2))
  have h1 := (linearisation_of_isLinearChart (linearField n k).hasFDerivAt key).2
  rw [trace_linearField h.index_le] at h1
  have h2 : (k : ℝ) = l := by linarith
  exact_mod_cast h2

/-- The field `2 x` on the line, with a zero of rate two, has no linear chart. -/
theorem not_isLinearChart_double (k : ℕ) (φ : OpenPartialHomeomorph ℝ (EuclideanSpace ℝ (Fin n))) :
    ¬IsLinearChart 𝓘(ℝ, ℝ) (fun x : ℝ => (2 * x : ℝ)) (0 : ℝ) k φ := fun h => by
  have hA : HasFDerivAt (fun x : ℝ => 2 * x) ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 0 :=
    ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).hasFDerivAt
  have := (linearisation_of_isLinearChart hA h).1 1
  norm_num at this

end Linear

section Boundaryless

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} {ξ : ∀ x : M, TangentSpace (𝓡 n) x} {p : M}

/-- On a manifold without boundary the charts centred at `p` are those of the maximal atlas that
send `p` to the origin. -/
theorem isCentredChart_iff {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} :
    IsCentredChart (𝓡 n) p φ ↔ φ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M ∧ p ∈ φ.source ∧ φ p = 0 := by
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.3, h.4⟩, fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩

/-- **The two normalisations.** A field is gradient-like in Milnor's sense exactly when its double
is a pseudo-gradient, for which the field is the Euclidean gradient in the chart. -/
theorem isGradientLike_iff_isPseudoGradient :
    IsGradientLike (𝓡 n) f ξ ↔ Export.Manifold.IsPseudoGradient n f fun x => (2 : ℝ) • ξ x := by
  constructor
  · intro h
    refine ⟨⟨h.contMDiff, fun p hp => isNondegenerateCriticalPointB_of_isGradientLike h hp⟩,
      h.contMDiff_field.const_smul_section, fun x hx => ?_, fun p hp => ?_⟩
    · rw [map_smul]
      exact mul_pos two_pos (h.pos x hx)
    · obtain ⟨m, k, φ, hφ, hφ'⟩ := h.exists_chart p hp
      obtain rfl : n = m := finrank_euclideanSpace_fin.symm.trans (finrank_eq hφ.toIsCentredChart)
      obtain ⟨h1, h2, h3⟩ := isCentredChart_iff.1 hφ.toIsCentredChart
      refine ⟨φ, h1, sign n k, h2, h3, sign_eq n k, fun x hx => ⟨?_, ?_⟩⟩
      · rw [← quad_apply, ← sum_sign]
        exact hφ.apply_eq x hx
      · rw [map_smul, hφ'.mfderiv_apply x hx]
        refine PiLp.ext fun i => ?_
        change 2 * standardField k (φ x) i = 2 * sign n k i * φ x i
        rw [standardField_eq, mul_assoc]
  · intro h
    refine ⟨h.isMorseFunction.contMDiff, ?_, fun x hx => ?_, fun p hp => ?_⟩
    · have := h.contMDiff_field.const_smul_section (a := (2⁻¹ : ℝ))
      simpa using this
    · have := h.pos x hx
      rw [map_smul] at this
      exact (mul_pos_iff_of_pos_left two_pos).1 this
    · obtain ⟨φ, h1, k, h2, h3, h4⟩ := h.exists_ordered_normal_form hp
      have hc : IsCentredChart (𝓡 n) p φ := isCentredChart_iff.2 ⟨h1, h2, h3⟩
      have hk : ∀ i : Fin n, (i : ℕ) < min k n ↔ (i : ℕ) < k := fun i => by simp
      refine ⟨n, min k n, φ, ⟨hc, min_le_right _ _, fun x hx => ?_⟩,
        ⟨hc, min_le_right _ _, fun x hx => ?_⟩⟩
      · rw [(h4 x hx).1]
        refine congrArg (f p + ·) (Finset.sum_congr rfl fun i _ => ?_)
        simp only [hk]
        split <;> ring
      · have h5 := (h4 x hx).2
        rw [map_smul] at h5
        refine PiLp.ext fun i => ?_
        have h6 : 2 * (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) φ x (ξ x)) i =
          2 * (if (i : ℕ) < k then -1 else 1) * φ x i := congrArg
            (fun v : EuclideanSpace ℝ (Fin n) => v i) h5
        change (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) φ x (ξ x)) i =
          if (i : ℕ) < min k n then -φ x i else φ x i
        simp only [hk]
        split_ifs at h6 ⊢ <;> linarith

end Boundaryless

section Sphere

open Export.IsDiagramOfFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {f : M → ℝ} {ξ : ∀ x : M, TangentSpace (𝓡 3) x} {p : M} {k : ℕ}

private theorem exists_chart_of_hasMorseZero (h : HasMorseZero f ξ p k) (hk : k ≤ 3) :
    f p = k ∧ ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      IsMorseChart (𝓡 3) f p k φ ∧ IsLinearChart (𝓡 3) ξ p k φ := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := h
  have hf : f p = k := by simpa [h3] using (h4 p h2).1
  have hc : IsCentredChart (𝓡 3) p φ := isCentredChart_iff.2 ⟨h1, h2, h3⟩
  refine ⟨hf, φ, ⟨hc, hk, fun x hx => ?_⟩, ⟨hc, hk, fun x hx => (h4 x hx).2.trans ?_⟩⟩
  · rw [hf, (h4 x hx).1]
    exact congrArg ((k : ℝ) + ·) (Finset.sum_congr rfl fun i _ => by split <;> ring)
  · refine PiLp.ext fun i => ?_
    change (if (i : ℕ) < k then (-1 : ℝ) else 1) * φ x i = if (i : ℕ) < k then -φ x i else φ x i
    split <;> ring

/-- The zeros of a vector field that are called standard in the definition of the spinᶜ structure of
a generator are those with a linear chart. -/
theorem exists_isLinearChart_iff (hk : k ≤ 3) :
    (∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), IsLinearChart (𝓡 3) ξ p k φ) ↔
      HeegaardFloer.IsGeneratorSpinClass.HasStandardZero ξ p k := by
  have key : ∀ v : EuclideanSpace ℝ (Fin 3), standardField k v =
      WithLp.toLp 2 fun i : Fin 3 => (if (i : ℕ) < k then -1 else 1) * v i := fun v =>
    PiLp.ext fun i => standardField_eq v i
  constructor
  · rintro ⟨φ, h⟩
    obtain ⟨h1, h2, h3⟩ := isCentredChart_iff.1 h.toIsCentredChart
    exact ⟨φ, h1, h2, h3, fun q hq => (h.mfderiv_apply q hq).trans (key _)⟩
  · rintro ⟨φ, h1, h2, h3, h4⟩
    exact ⟨φ, isCentredChart_iff.2 ⟨h1, h2, h3⟩, hk, fun q hq => (h4 q hq).trans (key _).symm⟩

/-- The functions and fields that give Heegaard diagrams are self-indexing and gradient-like. -/
theorem isGradientLike_of_isSelfIndexingPair {g : ℕ} {a₀ b₀ : M} {a b : Fin g → M}
    (h : IsSelfIndexingPair f ξ a₀ b₀ a b) : IsGradientLike (𝓡 3) f ξ ∧ IsSelfIndexing (𝓡 3) f := by
  obtain ⟨hf, hξ, -, -, ha₀, ha, hb, hb₀, hpos⟩ := h
  have key : ∀ p ∈ insert a₀ (range a) ∪ insert b₀ (range b), ∃ k : ℕ, f p = k ∧
      ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
        IsMorseChart (𝓡 3) f p k φ ∧ IsLinearChart (𝓡 3) ξ p k φ := by
    rintro p ((rfl | ⟨i, rfl⟩) | (rfl | ⟨i, rfl⟩))
    · exact ⟨0, exists_chart_of_hasMorseZero ha₀ (by norm_num)⟩
    · exact ⟨1, exists_chart_of_hasMorseZero (ha i) (by norm_num)⟩
    · exact ⟨3, exists_chart_of_hasMorseZero hb₀ (by norm_num)⟩
    · exact ⟨2, exists_chart_of_hasMorseZero (hb i) (by norm_num)⟩
  have hmem : ∀ p, IsCriticalPoint (𝓡 3) f p → p ∈ insert a₀ (range a) ∪ insert b₀ (range b) := by
    intro p hp
    by_contra hmem
    have := hpos p hmem
    rw [hp.2] at this
    exact lt_irrefl _ this
  refine ⟨⟨hf, hξ, fun x hx => hpos x fun h => hx ?_, fun p hp => ?_⟩,
    ⟨hf, fun p hp => ?_, fun p hp => ?_⟩⟩
  · obtain ⟨k, -, φ, h, -⟩ := key x h
    exact (isNondegenerateCriticalPointB h).2.1
  · obtain ⟨k, -, φ, h⟩ := key p (hmem p hp)
    exact ⟨3, k, φ, h⟩
  · obtain ⟨k, -, φ, h, -⟩ := key p (hmem p hp)
    exact isNondegenerateCriticalPointB h
  · obtain ⟨k, hk, φ, h, -⟩ := key p (hmem p hp)
    rw [hk, morseIndexB_eq h]

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

open Export.CliffordMorse FloerAnalysis.CliffordGradient in
/-- **Example.** The three-sphere has a self-indexing Morse function with a gradient-like field and
with exactly one critical point of each of the indices `0`, `1`, `2`, `3`. -/
theorem exists_isGradientLike_sphere :
    ∃ (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ) (ξ : ∀ x, TangentSpace (𝓡 3) x),
      IsGradientLike (𝓡 3) f ξ ∧ IsSelfIndexing (𝓡 3) f ∧
        ∀ k ≤ 3, ∃! p, IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = k := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  let f : S3 → ℝ := fun q => morseHeight q
  let ξ : ∀ x : S3, TangentSpace (𝓡 3) x := FloerAnalysis.SphereVectorField.field V
  have h0 : HasMorseZero f ξ (point 0 0 1 0 (by norm_num)) 0 :=
    hasMorseZero_snd (.inl rfl) (coe_point ..) (.inl ⟨rfl, rfl⟩)
  have h1 : HasMorseZero f ξ (point 0 0 (-1) 0 (by norm_num)) 1 :=
    hasMorseZero_snd (.inr rfl) (coe_point ..) (.inr ⟨rfl, rfl⟩)
  have h2 : HasMorseZero f ξ (point (-1) 0 0 0 (by norm_num)) 2 :=
    hasMorseZero_fst (.inr rfl) (coe_point ..) (.inr ⟨rfl, rfl⟩)
  have h3 : HasMorseZero f ξ (point 1 0 0 0 (by norm_num)) 3 :=
    hasMorseZero_fst (.inl rfl) (coe_point ..) (.inl ⟨rfl, rfl⟩)
  have hpair : IsSelfIndexingPair f ξ (point 0 0 1 0 (by norm_num)) (point 1 0 0 0 (by norm_num))
      (fun _ : Fin 1 => point 0 0 (-1) 0 (by norm_num))
      fun _ => point (-1) 0 0 0 (by norm_num) := by
    refine ⟨contDiff_morseHeight.contMDiff.comp contMDiff_coe_sphere,
      FloerAnalysis.SphereVectorField.contMDiff_field inner_V contDiff_V,
      fun i j _ => Subsingleton.elim i j, fun i j _ => Subsingleton.elim i j,
      h0, fun _ => h1, fun _ => h2, h3, fun q hq => ?_⟩
    have hne : ξ q ≠ 0 := fun h => hq <| by
      simpa only [range_const, mem_union, mem_insert_iff, mem_singleton_iff]
        using (field_eq_zero_iff q).1 h
    have h := morseHeight_increases (q := q) fun h => hne
      ((FloerAnalysis.SphereVectorField.field_eq_zero_iff (inner_V q)).2 h)
    rwa [← FloerAnalysis.SphereVectorField.mfderiv_comp_field inner_V q
      (contDiff_morseHeight.differentiable (by simp) _)] at h
  obtain ⟨hg, hs⟩ := isGradientLike_of_isSelfIndexingPair hpair
  have key : ∀ {p : S3} {k : ℕ}, HasMorseZero f ξ p k → k ≤ 3 →
      IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = k := fun h hk => by
    obtain ⟨-, φ, hφ, -⟩ := exists_chart_of_hasMorseZero h hk
    exact ⟨(isNondegenerateCriticalPointB hφ).2.1, morseIndexB_eq hφ⟩
  have e0 := key h0 (by norm_num)
  have e1 := key h1 (by norm_num)
  have e2 := key h2 (by norm_num)
  have e3 := key h3 (by norm_num)
  have uniq : ∀ {p : S3} {k : ℕ}, IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = k →
      ∃! p, IsCriticalPoint (𝓡 3) f p ∧ morseIndexB (𝓡 3) f p = k := fun {p k} hp => by
    refine ⟨p, hp, fun q hq => ?_⟩
    rcases (field_eq_zero_iff q).1 ((eq_zero_iff hg q).2 hq.1) with (rfl | rfl) | (rfl | rfl) <;>
      rcases (field_eq_zero_iff p).1 ((eq_zero_iff hg p).2 hp.1) with (rfl | rfl) | (rfl | rfl) <;>
        first
        | rfl
        | exact absurd (hq.2.trans hp.2.symm) (by rw [e0.2, e1.2]; norm_num)
        | exact absurd (hq.2.trans hp.2.symm) (by rw [e0.2, e2.2]; norm_num)
        | exact absurd (hq.2.trans hp.2.symm) (by rw [e0.2, e3.2]; norm_num)
        | exact absurd (hq.2.trans hp.2.symm) (by rw [e1.2, e2.2]; norm_num)
        | exact absurd (hq.2.trans hp.2.symm) (by rw [e1.2, e3.2]; norm_num)
        | exact absurd (hq.2.trans hp.2.symm) (by rw [e2.2, e3.2]; norm_num)
  refine ⟨f, ξ, hg, hs, fun k hk => ?_⟩
  interval_cases k
  exacts [uniq e0, uniq e1, uniq e2, uniq e3]

end Sphere

section Line

/-- The real line as Euclidean space. -/
private def line : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).symm

/-- No chart of the real line has two coordinates. -/
theorem not_isCentredChart_line_plane (φ : OpenPartialHomeomorph ℝ (EuclideanSpace ℝ (Fin 2))) :
    ¬IsCentredChart 𝓘(ℝ, ℝ) (0 : ℝ) φ := fun h => by
  simpa using finrank_eq h

/-- The map `v ↦ v - c` is a chart of `ℝⁿ` centred at `c` and at no other point. -/
theorem isCentredChart_sub_iff {n : ℕ} (c p : EuclideanSpace ℝ (Fin n)) :
    IsCentredChart (𝓡 n) p (Homeomorph.subRight c).toOpenPartialHomeomorph ↔ p = c := by
  refine ⟨fun h => sub_eq_zero.1 h.apply_eq_zero, ?_⟩
  rintro rfl
  exact ⟨(contDiff_id.sub contDiff_const).contMDiff.contMDiffOn,
    (contDiff_id.add contDiff_const).contMDiff.contMDiffOn, mem_univ _, sub_self p⟩

/-- The cube is no chart of the real line at the origin: its inverse is not smooth. -/
theorem not_isCentredChart_cube :
    ¬IsCentredChart 𝓘(ℝ, ℝ) (0 : ℝ) (cubing.trans line.toHomeomorph).toOpenPartialHomeomorph := by
  intro h
  have h1 : ContDiff ℝ ∞ fun v => cubing.symm (line.symm v) :=
    (contMDiffOn_univ.1 h.contMDiffOn_symm).contDiff
  have h2 : ContDiff ℝ ∞ cubing.symm := by
    simpa [Function.comp_def] using h1.comp line.contDiff
  exact not_differentiableAt_cubing_symm (h2.differentiable (by simp) 0)

/-- The cube root is no chart of the real line at the origin: it is not smooth. -/
theorem not_isCentredChart_cubeRoot :
    ¬IsCentredChart 𝓘(ℝ, ℝ) (0 : ℝ)
      (cubing.symm.trans line.toHomeomorph).toOpenPartialHomeomorph := by
  intro h
  have h1 : ContDiff ℝ ∞ fun t => line (cubing.symm t) :=
    (contMDiffOn_univ.1 h.contMDiffOn).contDiff
  have h2 : ContDiff ℝ ∞ cubing.symm := by
    simpa [Function.comp_def] using line.symm.contDiff.comp h1
  exact not_differentiableAt_cubing_symm (h2.differentiable (by simp) 0)

end Line

section Plane

/-- The pairs of real numbers as the Euclidean plane. -/
private def plane : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).symm

private theorem plane_apply (q : ℝ × ℝ) : plane q = !₂[q.1, q.2] := by
  rw [plane, ContinuousLinearEquiv.symm_apply_eq]
  rfl

/-- **The Morse lemma in the plane.** Each non-degenerate critical point has a Morse chart. -/
theorem exists_isMorseChart_plane {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : IsNondegenerateCriticalPointB (𝓡 2) f p) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      IsMorseChart (𝓡 2) f p (morseIndexB (𝓡 2) f p) φ := by
  obtain ⟨⟨-, h1⟩, h2⟩ := isNondegenerateCriticalPoint_iff_fderiv.1 hp
  obtain ⟨ψ, ε₁, ε₂, hψ, hψ0, hs, hs', hε₁, hε₂, hle, hform⟩ :=
    MorseLemma.exists_chart (.of_forall fun y => hf.contDiffAt) h1 h2
  obtain ⟨k, hk, e1, e2⟩ : ∃ k ≤ 2, (ε₁ = if 0 < k then -1 else 1) ∧
      ε₂ = if 1 < k then -1 else 1 := by
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
    · exact ⟨0, by norm_num⟩
    · norm_num at hle
    · exact ⟨1, by norm_num⟩
    · exact ⟨2, by norm_num⟩
  have h : IsMorseChart (𝓡 2) f p k (ψ.transHomeomorph plane.toHomeomorph) := by
    refine ⟨⟨?_, ?_, hψ, ?_⟩, hk, fun x hx => ?_⟩
    · exact plane.contDiff.comp_contDiffOn hs |>.contMDiffOn
    · exact (hs'.comp plane.symm.contDiff.contDiffOn fun y hy => hy).contMDiffOn
    · exact (congrArg plane hψ0).trans (map_zero plane)
    · have h3 := hform (ψ x) (ψ.map_source hx)
      rw [ψ.left_inv hx] at h3
      have h4 : (ψ.transHomeomorph plane.toHomeomorph) x = !₂[(ψ x).1, (ψ x).2] := plane_apply _
      rw [h3, h4, Fin.sum_univ_two, add_assoc, e1, e2]
      simp only [Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      congr 1
      split <;> split <;> ring
  exact ⟨_, (morseIndexB_eq h).symm ▸ h⟩

end Plane

section Examples

/-- On the half-line the coordinate has the unit field as a gradient-like field: there is no
critical point, on the boundary either. -/
theorem isGradientLike_halfLine :
    IsGradientLike (𝓡∂ 1) (fun x : EuclideanHalfSpace 1 => x.1 0) fun _ => halfLineInward := by
  have h1 : ∀ x : EuclideanHalfSpace 1,
      HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun x : EuclideanHalfSpace 1 => x.1 0) x
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := fun x =>
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasMFDerivAt (x := (𝓡∂ 1) x)).comp x
      ((𝓡∂ 1).hasMFDerivAt (x := x))
  have h2 : ∀ x : EuclideanHalfSpace 1, (0 : ℝ) <
      mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun x : EuclideanHalfSpace 1 => x.1 0) x halfLineInward := fun x => by
    rw [(h1 x).mfderiv]
    exact one_pos.trans_eq halfLineInward_apply.symm
  refine ⟨?_, contMDiff_halfLineInward, fun x _ => h2 x, fun x hx => absurd (h2 x) ?_⟩
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contMDiff.comp (𝓡∂ 1).contMDiff
  · rw [hx.2]
    exact lt_irrefl _

/-- **Example.** The standard linear field of index `k` is gradient-like for the standard quadratic
function `-x₁² - ⋯ - xₖ² + xₖ₊₁² + ⋯ + xₙ²`. -/
theorem isGradientLike_standardField (n k : ℕ) :
    IsGradientLike (𝓡 n) (fun v : EuclideanSpace ℝ (Fin n) =>
      ∑ i : Fin n, if (i : ℕ) < k then -v i ^ 2 else v i ^ 2) fun v => standardField k v := by
  have h1 : (fun v : EuclideanSpace ℝ (Fin n) => ∑ i : Fin n,
      if (i : ℕ) < k then -v i ^ 2 else v i ^ 2) = quad (sign n k) := funext fun v => sum_sign v
  have h2 : (fun v : EuclideanSpace ℝ (Fin n) => (2 : ℝ) • standardField k v) =
      fun v => grad (sign n k) v := by
    refine funext fun v => PiLp.ext fun i => ?_
    change 2 * standardField k v i = 2 * sign n k i * v i
    rw [standardField_eq, mul_assoc]
  rw [h1]
  refine isGradientLike_iff_isPseudoGradient.2 ?_
  exact h2 ▸ Export.Manifold.isPseudoGradient_quad (sign_eq n k)

/-- The Euclidean gradient `2 x` of `x²` on the line is not gradient-like in Milnor's sense, where
the rates at a zero are `1` and `-1`. -/
theorem not_isGradientLike_grad :
    ¬IsGradientLike (𝓡 1) (quad fun _ : Fin 1 => (1 : ℝ)) fun v => grad (fun _ => 1) v := fun h =>
  Export.Manifold.not_isPseudoGradient_double (isGradientLike_iff_isPseudoGradient.1 h)

/-- The reversed field is not gradient-like: the function decreases along it. -/
theorem not_isGradientLike_neg :
    ¬IsGradientLike (𝓡 3) (quad fun _ : Fin 3 => (1 : ℝ)) fun v => -standardField 0 v := fun h => by
  have h1 : (fun v : EuclideanSpace ℝ (Fin 3) => (2 : ℝ) • -standardField 0 v) =
      fun v => -grad (fun _ => 1) v := by
    refine funext fun v => PiLp.ext fun i => ?_
    change 2 * -standardField 0 v i = -(2 * 1 * v i)
    rw [standardField_zero]
    ring
  refine Export.Manifold.not_isPseudoGradient_neg ?_
  exact h1 ▸ isGradientLike_iff_isPseudoGradient.1 h

/-- The constant fields that are gradient-like for the coordinate on the line are the positive
ones. -/
theorem isGradientLike_coord_iff (c : ℝ) :
    IsGradientLike (𝓡 1) (fun v : EuclideanSpace ℝ (Fin 1) => v 0)
      (fun _ => EuclideanSpace.single 0 c) ↔ 0 < c := by
  have h1 : ∀ v : EuclideanSpace ℝ (Fin 1),
      mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun v : EuclideanSpace ℝ (Fin 1) => v 0) v
        = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := fun v =>
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasMFDerivAt (x := v)).mfderiv
  have hs : ∀ a : ℝ, EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (EuclideanSpace.single 0 a) = a :=
    fun a => by simp
  have h2 : ∀ v, ¬IsCriticalPoint (𝓡 1) (fun v : EuclideanSpace ℝ (Fin 1) => v 0) v :=
    fun v hv => by
      have h3 := DFunLike.congr_fun ((h1 v).symm.trans hv.2) (EuclideanSpace.single 0 1)
      exact one_ne_zero (α := ℝ) ((hs 1).symm.trans h3)
  have h3 : ∀ v : EuclideanSpace ℝ (Fin 1),
      (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun v : EuclideanSpace ℝ (Fin 1) => v 0) v
        (EuclideanSpace.single 0 c) : ℝ) = c := fun v => by
    rw [h1]
    exact hs c
  refine ⟨fun h => (h3 0) ▸ h.pos 0 (h2 0), fun hc => ⟨?_, ?_, fun v _ => ?_, fun v hv => ?_⟩⟩
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contMDiff
  · exact contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  · exact hc.trans_eq (h3 v).symm
  · exact absurd hv (h2 v)

/-- The coordinate on the line has no critical point and increases along the field `1 + |x|`, which
is not gradient-like, since it is not smooth. -/
theorem not_isGradientLike_rough :
    ¬IsGradientLike (𝓡 1) (fun v : EuclideanSpace ℝ (Fin 1) => v 0)
      fun v => EuclideanSpace.single 0 (1 + |v 0|) := fun h => by
  have h1 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 1) =>
      EuclideanSpace.single (0 : Fin 1) (1 + |v 0|) :=
    contMDiff_vectorSpace_iff_contDiff.1 h.contMDiff_field
  have h2 : ContDiff ℝ ∞ fun t : ℝ => 1 + |t| := by
    have h3 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp
      (h1.comp (contDiff_id.smul contDiff_const : ContDiff ℝ ∞ fun t : ℝ =>
        t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
    simpa [Function.comp_def] using h3
  exact not_differentiableAt_abs_zero
    ((differentiableAt_const_add_iff 1).1 (h2.differentiable (by simp) 0))

/-- The field `-v` on the line is linear of index one, and of no other index. -/
theorem isLinearChart_neg_iff (k : ℕ) :
    IsLinearChart (𝓡 1) (fun v => -v) (0 : EuclideanSpace ℝ (Fin 1)) k (.refl _) ↔ k = 1 := by
  constructor
  · intro h
    have h1 := (linearisation_of_isLinearChart (hasFDerivAt_id _).neg h).2
    rw [ContinuousLinearMap.toLinearMap_neg, map_neg, ContinuousLinearMap.coe_id,
      LinearMap.trace_id, finrank_euclideanSpace_fin] at h1
    have h2 : (k : ℝ) = 1 := by
      push_cast at h1
      linarith
    exact_mod_cast h2
  · rintro rfl
    refine ⟨⟨contMDiffOn_id, contMDiffOn_id, mem_univ _, rfl⟩, le_rfl, fun v _ => ?_⟩
    rw [standardField_dim]
    exact DFunLike.congr_fun (mfderiv_id (I := 𝓡 1) (x := v)) (-v)

/-- The function `-v²` on the line has index one, and no other index, in its standard chart. -/
theorem isMorseChart_neg_sq_iff (k : ℕ) :
    IsMorseChart (𝓡 1) (fun v => -v 0 ^ 2) (0 : EuclideanSpace ℝ (Fin 1)) k (.refl _) ↔ k = 1 := by
  have h1 : IsMorseChart (𝓡 1) (fun v => -v 0 ^ 2) (0 : EuclideanSpace ℝ (Fin 1)) 1 (.refl _) :=
    ⟨⟨contMDiffOn_id, contMDiffOn_id, mem_univ _, rfl⟩, le_rfl, fun v _ => by simp⟩
  exact ⟨fun h => (morseIndexB_eq h).symm.trans (morseIndexB_eq h1), by rintro rfl; exact h1⟩

/-- A constant function on the line has no gradient-like field. -/
theorem not_isGradientLike_const (ξ : ∀ x : EuclideanSpace ℝ (Fin 1), TangentSpace (𝓡 1) x) :
    ¬IsGradientLike (𝓡 1) (fun _ => (0 : ℝ)) ξ := fun h =>
  Export.Manifold.not_isMorseFunction_const
    (isGradientLike_iff_isPseudoGradient.1 h).isMorseFunction

/-- On a manifold without boundary a self-indexing function is a Morse function whose critical
values are the indices. -/
theorem isSelfIndexing_iff {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} :
    IsSelfIndexing (𝓡 n) f ↔ Export.Manifold.IsMorseFunction n f ∧
      ∀ p, IsCriticalPoint (𝓡 n) f p → f p = morseIndexB (𝓡 n) f p :=
  ⟨fun h => ⟨⟨h.1, h.2⟩, h.3⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

/-- The function zero on the line is not self-indexing, since it is no Morse function. -/
theorem not_isSelfIndexing_zero :
    ¬IsSelfIndexing (𝓡 1) fun _ : EuclideanSpace ℝ (Fin 1) => (0 : ℝ) := fun h =>
  Export.Manifold.not_isMorseFunction_const (isSelfIndexing_iff.1 h).1

/-- The function `c - x²` on the line is self-indexing for `c = 1` alone: the index is one. -/
theorem isSelfIndexing_sub_sq_iff (c : ℝ) :
    IsSelfIndexing (𝓡 1) (fun v : EuclideanSpace ℝ (Fin 1) => c - v 0 ^ 2) ↔ c = 1 := by
  have hc : IsMorseChart (𝓡 1) (fun v : EuclideanSpace ℝ (Fin 1) => c - v 0 ^ 2) 0 1
      (.refl _) := by
    refine ⟨⟨contMDiffOn_id, contMDiffOn_id, mem_univ _, rfl⟩, le_rfl, fun v _ => ?_⟩
    simp [sub_eq_add_neg]
  have h1 : ∀ v, IsCriticalPoint (𝓡 1) (fun v : EuclideanSpace ℝ (Fin 1) => c - v 0 ^ 2) v →
      v = 0 := fun v hv => by
    have h2 : (fun v : EuclideanSpace ℝ (Fin 1) => c - v 0 ^ 2) =
        fun v => c + quad (fun _ => -1) v := funext fun v => by simp [quad_apply, sub_eq_add_neg]
    rw [h2, isCriticalPoint_iff_fderiv, fderiv_const_add] at hv
    exact (isCriticalPoint_quad_iff _ (by simp) v).1
      (isCriticalPoint_iff_fderiv.2 ⟨(contDiff_quad _).differentiable (by simp) v, hv.2⟩)
  constructor
  · intro h
    have := h.apply_eq 0 (isNondegenerateCriticalPointB hc).2.1
    rw [morseIndexB_eq hc] at this
    simpa using this
  · rintro rfl
    refine ⟨?_, fun p hp => ?_, fun p hp => ?_⟩
    · have := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff (n := ∞)
      exact (contDiff_const.sub (this.pow 2)).contMDiff
    · rw [h1 p hp]
      exact isNondegenerateCriticalPointB hc
    · rw [h1 p hp, morseIndexB_eq hc]
      simp

end Examples

end Published2.Morse.GradientLikeSanity

end
