import Canon.Geometry.Manifold.MorseTheory.GradientTree
import Canon.Published2.Morse.StableManifold
import Canon.Lemmas.Links2.Morse.LinearField
import Canon.Lemmas.Links2.Morse.Trajectory
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Tests for stable and unstable manifolds

In the coordinates of a linear field with non-zero rates the stable manifold of the origin consists
of the vectors without growing coordinates; for the field `(-x, y)` of the plane it is the
`x`-axis, and the unstable manifold is the `y`-axis. A point on a circle around the centre of a
rotation is in no stable manifold of its circle. For a complete flow the stable manifold consists of
the points whose orbit tends to the zero. The two manifolds are exchanged when the field changes its
sign, they contain the zero, and they are empty at points where a continuous field does not vanish.
For the gradient of a function they are the stable and unstable manifolds of its flow lines.
-/

namespace Published2.StableManifoldSanity

open Filter Set Published2.Morse
open scoped Manifold Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {X : ∀ x : M, TangentSpace I x}

/-! ### Properties -/

/-- A zero lies in its stable manifold. -/
theorem self_mem_stableManifold {p : M} (hp : X p = 0) : p ∈ stableManifold X p :=
  Morse.self_mem_stableManifold hp

/-- A zero lies in its unstable manifold. -/
theorem self_mem_unstableManifold {p : M} (hp : X p = 0) : p ∈ unstableManifold X p :=
  Morse.self_mem_unstableManifold hp

/-- Changing the sign of the field turns the unstable manifold into the stable one. -/
theorem stableManifold_neg (p : M) : stableManifold (-X) p = unstableManifold X p :=
  Morse.stableManifold_neg p

/-- For a continuous field only zeros have a non-empty stable manifold. -/
theorem stableManifold_eq_empty [IsManifold I 1 M] {p : M}
    (hX : ContinuousAt (fun x => (⟨x, X x⟩ : TangentBundle I M)) p) (hp : X p ≠ 0) :
    stableManifold X p = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, _, hγ, h⟩ => hp (eq_zero_of_tendsto_atTop hX hγ h)

/-- If `φ` is a complete flow of the field `X`, the stable manifold of `p` is the set of the points
`x` for which `φ t x` tends to `p` as `t` goes to infinity. -/
theorem stableManifold_eq_of_flow [CompleteSpace E] [IsManifold I 1 M] [BoundarylessManifold I M]
    [T2Space M] (hX : ContMDiff I I.tangent 1 fun x => (⟨x, X x⟩ : TangentBundle I M))
    (φ : ℝ → M → M) (h0 : ∀ x, φ 0 x = x) (hφ : ∀ x, IsMIntegralCurve (fun t => φ t x) X) (p : M) :
    stableManifold X p = {x | Tendsto (fun t => φ t x) atTop (𝓝 p)} := by
  ext x
  refine ⟨?_, fun h => ⟨fun t => φ t x, h0 x, (hφ x).isMIntegralCurveOn _, h⟩⟩
  rintro ⟨γ, hγ0, hγ, hp⟩
  refine hp.congr' ?_
  have h := eqOn_Ici_of_isMIntegralCurveOn hX hγ ((hφ x).isMIntegralCurveOn _)
    (hγ0.trans (h0 x).symm)
  exact (eventually_ge_atTop 0).mono fun t ht => h ht

/-- The same for the unstable manifold and negative times. -/
theorem unstableManifold_eq_of_flow [CompleteSpace E] [IsManifold I 1 M] [BoundarylessManifold I M]
    [T2Space M] (hX : ContMDiff I I.tangent 1 fun x => (⟨x, X x⟩ : TangentBundle I M))
    (φ : ℝ → M → M) (h0 : ∀ x, φ 0 x = x) (hφ : ∀ x, IsMIntegralCurve (fun t => φ t x) X) (p : M) :
    unstableManifold X p = {x | Tendsto (fun t => φ t x) atBot (𝓝 p)} := by
  have hφ' : ∀ x, IsMIntegralCurve (fun t => φ (-t) x) (-X) := fun x => by
    have h := (hφ x).comp_mul (-1)
    rw [neg_smul, one_smul] at h
    exact (funext fun t => by simp : (fun t => φ t x) ∘ (· * (-1 : ℝ)) = fun t => φ (-t) x) ▸ h
  rw [← stableManifold_neg, stableManifold_eq_of_flow (X := -X) hX.neg_section (fun t => φ (-t))
    (fun x => by simpa using h0 x) hφ' p]
  ext x
  exact ⟨fun h => (h.comp tendsto_neg_atBot_atTop).congr fun t => by simp,
    fun h => h.comp tendsto_neg_atTop_atBot⟩

/-! ### Gradients -/

/-- The integral curves of the gradient of a function are its flow lines. -/
theorem isMIntegralCurveOn_iff_isGradientTrajectoryOn [IsManifold I 1 M]
    {g : Bundle.ContMDiffRiemannianMetric I ∞ E fun x : M => TangentSpace I x} {f : M → ℝ}
    (hf : MDifferentiable I 𝓘(ℝ, ℝ) f) (hX : ∀ x w, g.inner x (X x) w = mfderiv I 𝓘(ℝ, ℝ) f x w)
    {γ : ℝ → M} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) :
    IsMIntegralCurveOn γ X s ↔ Manifold.IsGradientTrajectoryOn I g f γ s := by
  have hg : ∀ x (v : TangentSpace I x), (∀ w, g.inner x v w = g.inner x (X x) w) → v = X x := by
    intro x v h
    by_contra hv
    have h₁ : g.inner x (v - X x) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact ContinuousLinearMap.ext h
    have h₂ := g.pos x (v - X x) (sub_ne_zero.2 hv)
    rw [h₁] at h₂
    exact lt_irrefl _ h₂
  refine forall₂_congr fun t ht => ⟨fun h => ?_, fun ⟨h₁, _, h₂⟩ => ?_⟩
  · refine ⟨h.mdifferentiableWithinAt, hf _, fun w => ?_⟩
    rw [h.mfderivWithin (hs t ht).uniqueMDiffWithinAt, ← hX]
    exact congrArg (fun v : TangentSpace I (γ t) => g.inner (γ t) v w) (one_smul ℝ _)
  · have h₃ : mfderivWithin 𝓘(ℝ, ℝ) I γ s t = (1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t)) :=
      ContinuousLinearMap.ext_ring ((hg _ _ fun w => (h₂ w).trans (hX _ w).symm).trans
        (one_smul ℝ _).symm)
    exact h₃ ▸ h₁.hasMFDerivWithinAt

/-- For the gradient of a function the points of the stable manifold are those whose gradient line
tends to the point. -/
theorem stableManifold_gradient [IsManifold I 1 M]
    {g : Bundle.ContMDiffRiemannianMetric I ∞ E fun x : M => TangentSpace I x} {f : M → ℝ}
    (hf : MDifferentiable I 𝓘(ℝ, ℝ) f) (hX : ∀ x w, g.inner x (X x) w = mfderiv I 𝓘(ℝ, ℝ) f x w)
    (p : M) : stableManifold X p = Manifold.stableManifold I g univ f p := by
  ext x
  simp only [stableManifold, Manifold.stableManifold, mem_univ, true_and, mem_ofPred_eq,
    isMIntegralCurveOn_iff_isGradientTrajectoryOn hf hX (uniqueDiffOn_Ici 0), mapsTo_univ]

/-- The same for the unstable manifold. -/
theorem unstableManifold_gradient [IsManifold I 1 M]
    {g : Bundle.ContMDiffRiemannianMetric I ∞ E fun x : M => TangentSpace I x} {f : M → ℝ}
    (hf : MDifferentiable I 𝓘(ℝ, ℝ) f) (hX : ∀ x w, g.inner x (X x) w = mfderiv I 𝓘(ℝ, ℝ) f x w)
    (p : M) : unstableManifold X p = Manifold.unstableManifold I g univ f p := by
  ext x
  simp only [unstableManifold, Manifold.unstableManifold, mem_univ, true_and, mem_ofPred_eq,
    isMIntegralCurveOn_iff_isGradientTrajectoryOn hf hX (uniqueDiffOn_Iic 0), mapsTo_univ]

/-! ### Linear fields -/

/-- For a linear field with the non-zero rate `ε i` in the direction of the `i`-th coordinate, the
stable manifold of the origin is the subspace of the contracting directions. -/
theorem stableManifold_linear {n : ℕ} {ε : Fin n → ℝ} (hε : ∀ i, ε i ≠ 0) :
    stableManifold (I := 𝓡 n) (fun v : EuclideanSpace ℝ (Fin n) =>
      (WithLp.toLp 2 fun i => ε i * v i : EuclideanSpace ℝ (Fin n))) 0 =
      {v | ∀ i, 0 < ε i → v i = 0} := Morse.stableManifold_linear hε

/-- The unstable manifold of the origin is the subspace of the expanding directions. -/
theorem unstableManifold_linear {n : ℕ} {ε : Fin n → ℝ} (hε : ∀ i, ε i ≠ 0) :
    unstableManifold (I := 𝓡 n) (fun v : EuclideanSpace ℝ (Fin n) =>
      (WithLp.toLp 2 fun i => ε i * v i : EuclideanSpace ℝ (Fin n))) 0 =
      {v | ∀ i, ε i < 0 → v i = 0} := Morse.unstableManifold_linear hε

/-- For the field `(-x, y)` of the plane the stable manifold of the origin is the `x`-axis. -/
theorem stableManifold_saddle (x y : ℝ) :
    !₂[x, y] ∈ stableManifold (I := 𝓡 2) (fun v : EuclideanSpace ℝ (Fin 2) =>
      (WithLp.toLp 2 fun i => ![-1, 1] i * v i : EuclideanSpace ℝ (Fin 2))) 0 ↔ y = 0 := by
  refine (iff_of_eq (congrArg (!₂[x, y] ∈ ·)
    (stableManifold_linear fun i => by fin_cases i <;> simp))).trans ?_
  simp [Fin.forall_fin_two]

/-- For the field `(-x, y)` of the plane the unstable manifold of the origin is the `y`-axis. -/
theorem unstableManifold_saddle (x y : ℝ) :
    !₂[x, y] ∈ unstableManifold (I := 𝓡 2) (fun v : EuclideanSpace ℝ (Fin 2) =>
      (WithLp.toLp 2 fun i => ![-1, 1] i * v i : EuclideanSpace ℝ (Fin 2))) 0 ↔ x = 0 := by
  refine (iff_of_eq (congrArg (!₂[x, y] ∈ ·)
    (unstableManifold_linear fun i => by fin_cases i <;> simp))).trans ?_
  simp [Fin.forall_fin_two]

/-! ### Rotation -/

/-- The trajectories of the rotation field `(-y, x)` are circles. They return to every point again
and again but do not converge, so the point `(1, 0)` does not lie in its own stable manifold. -/
theorem notMem_stableManifold_rotation :
    !₂[(1 : ℝ), 0] ∉ stableManifold (I := 𝓡 2) (fun v : EuclideanSpace ℝ (Fin 2) =>
      (!₂[-v 1, v 0] : EuclideanSpace ℝ (Fin 2))) !₂[(1 : ℝ), 0] := by
  have hX : ContDiff ℝ 1 fun v : EuclideanSpace ℝ (Fin 2) =>
      (!₂[-v 1, v 0] : EuclideanSpace ℝ (Fin 2)) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  rintro ⟨γ, -, hγ, h⟩
  have h₀ := eq_zero_of_tendsto_atTop
    (contMDiff_vectorSpace_iff_contDiff.2 hX).continuous.continuousAt hγ h
  have h₁ : (1 : ℝ) = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h₀
  exact one_ne_zero h₁

end Published2.StableManifoldSanity
