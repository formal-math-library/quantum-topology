/-
Tests of the first Pontryagin form of the projection connection.
-/
import Canon.Lemmas.Links2.ProjectionConnection.Line
import Canon.Lemmas.Manifold.Pontryagin.DataConnection
import Canon.Published2.ChernCharacter.IdempotentForm.Sanity
import Canon.Published2.ProjectionConnection.PontryaginForm
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Tests of the first Pontryagin form of the projection connection

On the tangent bundle of a four-manifold the form is the first Pontryagin form of the projection
connection.  For a line bundle over the four-space with the connection form `x₀ dx₁ + x₂ dx₃` its
value on the coordinate frame at the origin is `-1 / 4π²`.  If the projections are orthogonal, the
curvature has trace zero.
-/

namespace Published2.ProjectionConnectionSanity

open Bundle ProjectionConnection
open scoped Manifold ContDiff Topology InnerProductSpace

/-- The form of the trivial line bundle with the connection form `x₀ dx₁ + x₂ dx₃`. -/
theorem pontryaginForm_line :
    pontryaginForm Summand.line 0 (fun i => (Pi.single i 1 : Fin 4 → ℝ)) =
      -1 / (4 * Real.pi ^ 2) := by
  refine (congrArg (-1 / (8 * Real.pi ^ 2) * ·) idempotentForm_line).trans ?_
  have := Real.pi_ne_zero
  field_simp
  norm_num

/-- A family of linear maps of a finite-dimensional space is smooth if its values are. -/
private theorem contMDiffAt_clm {E H M F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {A : M → F →L[ℝ] G} {x : M}
    (h : ∀ v, ContMDiffAt I 𝓘(ℝ, G) ∞ (fun y => A y v) x) :
    ContMDiffAt I 𝓘(ℝ, F →L[ℝ] G) ∞ A x := by
  let b := Module.finBasis ℝ F
  have hA : A = fun y => ∑ i,
      (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (A y (b i)) := by
    funext y
    refine ContinuousLinearMap.coe_injective (b.ext fun j => ?_)
    simp [Finsupp.single_apply]
  rw [hA]
  exact contMDiffAt_finsetSum fun i _ => (ContinuousLinearMap.smulRightL ℝ F G
    (LinearMap.toContinuousLinearMap (b.coord i))).contMDiff.contMDiffAt.comp x (h (b i))

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 3))) X]
  [IsManifold ((𝓡∂ 1).prod (𝓡 3)) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private def tangentData (S : Summand ((𝓡∂ 1).prod (𝓡 3)) Manifold.BoundingModel
    (TangentSpace ((𝓡∂ 1).prod (𝓡 3)) (M := X)) W) [FiniteDimensional ℝ W] :
    Manifold.TangentData Manifold.boundingCorners X W where
  incl := S.incl
  proj := S.proj
  proj_incl := S.proj_incl
  smooth_incl x := contMDiffAt_clm fun v => by
    let e := trivializationAt Manifold.BoundingModel (TangentSpace Manifold.boundingCorners) x
    have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt ..
    have he : ∀ᶠ y in 𝓝 x, (e ⟨y, e.symmL ℝ y v⟩).2 = v := by
      filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
      rw [e.symmL_apply hy]
      exact congrArg Prod.snd (e.apply_mk_symm hy v)
    have hs : ContMDiffAt Manifold.boundingCorners (Manifold.boundingCorners.prod
        𝓘(ℝ, Manifold.BoundingModel)) ∞ (fun y => (⟨y, e.symmL ℝ y v⟩ : TotalSpace _ _)) x :=
      (e.contMDiffAt_section_iff hx).2 (contMDiffAt_const.congr_of_eventuallyEq he)
    refine ((S.contMDiff_incl _).comp x hs).congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact congrArg (fun L : Manifold.BoundingModel →L[ℝ] Manifold.BoundingModel => S.incl y (L v))
      (TangentBundle.symmL_trivializationAt_eq_core (by simpa [e] using hy)).symm
  smooth_proj x := contMDiffAt_clm fun w =>
    (contMDiffAt_totalSpace.1 (S.contMDiff_proj.comp (contMDiff_id.prodMk contMDiff_const) x)).2

/-- On the tangent bundle of a four-manifold the form is the first Pontryagin form of the projection
connection. -/
theorem pontryaginForm_connection [T2Space X] [FiniteDimensional ℝ W]
    (S : Summand ((𝓡∂ 1).prod (𝓡 3)) Manifold.BoundingModel
      (TangentSpace ((𝓡∂ 1).prod (𝓡 3)) (M := X)) W) (x : X) :
    Manifold.pontryaginForm (connection S) x = pontryaginForm S x := by
  have h (T : (W →L[ℝ] W) →L[ℝ] ℝ) (a : W →L[ℝ] W) :
      Manifold.idemForm T a = ChernCharacter.idempotentForm T 2 a := by
    ext v
    refine (Manifold.idemForm_apply T a v).trans <|
      .trans (Finset.sum_congr rfl fun σ _ => ?_) (idempotentForm_apply T a v).symm
    simp [mul_assoc, Units.smul_def]
  refine (Manifold.TangentData.pontryaginForm_connection (tangentData S) x).trans ?_
  ext v
  have hc : -(1 / (8 * Real.pi ^ 2)) = -1 / (8 * Real.pi ^ 2) := by ring
  exact congrArg₂ (· * ·) hc (DFunLike.congr_fun (h _ _) _)

/-- **The trace of the curvature.**  If the projections onto the summand are orthogonal, the curvature
`P dP dP` has trace zero.  So the form is then `((tr R)² - tr (R²)) / 8π²`. -/
theorem trace_curvature_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
    [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V] {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (S : Summand I F V W)
    (hS : ∀ y w w', ⟪S.incl y (S.proj y w), w'⟫_ℝ = ⟪w, S.incl y (S.proj y w')⟫_ℝ) (x : M) :
    let P (y : M) : W →L[ℝ] W := (S.incl y).comp (S.proj y)
    let tr : (W →L[ℝ] W) →L[ℝ] ℝ :=
      (LinearMap.trace ℝ W ∘ₗ ContinuousLinearMap.coeLM ℝ).toContinuousLinearMap
    (ChernCharacter.idempotentForm tr 1 (P x)).compContinuousLinearMap (mvfderiv I P x) = 0 := by
  intro P tr
  have hP (y w w') : ⟪P y w, w'⟫_ℝ = ⟪w, P y w'⟫_ℝ := hS y w w'
  have hd (u : TangentSpace I x) (w w' : W) :
      ⟪mvfderiv I P x u w, w'⟫_ℝ = ⟪w, mvfderiv I P x u w'⟫_ℝ := by
    by_cases h : MDifferentiableAt I 𝓘(ℝ, W →L[ℝ] W) P x
    · let L : (W →L[ℝ] W) →L[ℝ] ℝ := (innerSL ℝ w').comp (ContinuousLinearMap.apply ℝ W w) -
        (innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ W w')
      have hL : L ∘ P = fun _ => 0 := by
        funext y
        change ⟪w', P y w⟫_ℝ - ⟪w, P y w'⟫_ℝ = 0
        rw [real_inner_comm, hP, sub_self]
      have h1 : mfderiv I 𝓘(ℝ, ℝ) (L ∘ P) x = L.comp (mfderiv I 𝓘(ℝ, W →L[ℝ] W) P x) := by
        rw [mfderiv_comp x L.mdifferentiableAt h, L.mfderiv_eq]
        rfl
      rw [hL, mfderiv_const] at h1
      have h2 : L (mvfderiv I P x u) = 0 := (DFunLike.congr_fun h1 u).symm
      exact (real_inner_comm _ _).trans (sub_eq_zero.1 h2)
    · have h0 : mvfderiv I P x u = 0 := by
        rw [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt h]
        rfl
      simp [h0]
  ext v
  have hv : (fun i => mvfderiv I P x (v i)) = ![mvfderiv I P x (v 0), mvfderiv I P x (v 1)] := by
    funext i
    fin_cases i <;> rfl
  change ChernCharacter.idempotentForm tr 1 (P x) (fun i => mvfderiv I P x (v i)) = 0
  rw [hv]
  refine (ChernCharacter.Sanity.idempotentForm_one tr _ _ _).trans ?_
  have key (A B C : W →L[ℝ] W) (hA : ∀ w w', ⟪A w, w'⟫_ℝ = ⟪w, A w'⟫_ℝ)
      (hB : ∀ w w', ⟪B w, w'⟫_ℝ = ⟪w, B w'⟫_ℝ) (hC : ∀ w w', ⟪C w, w'⟫_ℝ = ⟪w, C w'⟫_ℝ) :
      tr (A * (B * C)) = tr (C * (B * A)) := by
    change LinearMap.trace ℝ W (A * (B * C) : W →L[ℝ] W) =
      LinearMap.trace ℝ W (C * (B * A) : W →L[ℝ] W)
    rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ W),
      LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ W)]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪_, A (B (C _))⟫_ℝ = ⟪_, C (B (A _))⟫_ℝ
    rw [← hA, ← hB, ← hC, real_inner_comm]
  have hc (A B : W →L[ℝ] W) : tr (A * B) = tr (B * A) :=
    LinearMap.trace_mul_comm ℝ (A : W →ₗ[ℝ] W) B
  rw [mul_sub, map_sub, key _ _ _ (hP x) (hd _) (hd _), ← mul_assoc, hc, sub_self]

end Published2.ProjectionConnectionSanity
