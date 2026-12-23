import Canon.Published.KnottedSurface.CriticalOverCritical
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Tests for the degeneration with two critical points one over the other

* `multijet_mem_iff`: what it says for a smooth map.
* `criticalOverCritical_function`: for functions these are the pairs of critical points with the same
  value.
* `finrank_ker_equations`: the number of independent equations.
* `births_mem`, `births'_notMem`: a surface with two minima of the time one over the other, and one with
  the two minima side by side.
-/

namespace Published.KnottedSurface.CriticalOverCriticalSanity

open Manifold
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {π : W →L[ℝ] V} {τ : W →L[ℝ] ℝ}

/-- The pair of jets of a smooth map at two points lies in the set when the time is critical at both
points and has the same value there, and the two points have the same projection. -/
theorem multijet_mem_iff (f : C^∞⟮I, M; 𝓘(ℝ, W), W⟯) (x : Fin 2 ↪ M) :
    multijet I 𝓘(ℝ, W) (fun _ : Fin 2 => 1) f x ∈ criticalOverCritical I M π τ ↔
      (∀ i, mfderiv I 𝓘(ℝ) (τ ∘ f) (x i) = 0) ∧ τ (f (x 0)) = τ (f (x 1)) ∧
        π (f (x 0)) = π (f (x 1)) := by
  have h (i : Fin 2) : mfderiv I 𝓘(ℝ) (τ ∘ f) (x i) =
      τ ∘L (mfderiv I 𝓘(ℝ, W) f (x i) : E →L[ℝ] W) := by
    rw [mfderiv_comp (x i) τ.differentiableAt.mdifferentiableAt
      (f.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, τ.fderiv]
    rfl
  simp_rw [h]
  rfl

/-- Two critical points at different times are not one over the other. -/
theorem notMem_of_time_ne (f : C^∞⟮I, M; 𝓘(ℝ, W), W⟯) (x : Fin 2 ↪ M)
    (h : τ (f (x 0)) ≠ τ (f (x 1))) :
    multijet I 𝓘(ℝ, W) (fun _ : Fin 2 => 1) f x ∉ criticalOverCritical I M π τ :=
  fun hx => h ((multijet_mem_iff f x).mp hx).2.1

/-- A critical point over or under a regular point is not the degeneration. -/
theorem notMem_of_mfderiv_ne (f : C^∞⟮I, M; 𝓘(ℝ, W), W⟯) (x : Fin 2 ↪ M) (i : Fin 2)
    (h : mfderiv I 𝓘(ℝ) (τ ∘ f) (x i) ≠ 0) :
    multijet I 𝓘(ℝ, W) (fun _ : Fin 2 => 1) f x ∉ criticalOverCritical I M π τ :=
  fun hx => h (((multijet_mem_iff f x).mp hx).1 i)

/-- Two critical points side by side are not one over the other. -/
theorem notMem_of_projection_ne (f : C^∞⟮I, M; 𝓘(ℝ, W), W⟯) (x : Fin 2 ↪ M)
    (h : π (f (x 0)) ≠ π (f (x 1))) :
    multijet I 𝓘(ℝ, W) (fun _ : Fin 2 => 1) f x ∉ criticalOverCritical I M π τ :=
  fun hx => h ((multijet_mem_iff f x).mp hx).2.2

/-- The order of the two points does not matter. -/
theorem mem_iff_swap (f : C^∞⟮I, M; 𝓘(ℝ, W), W⟯) (x : Fin 2 ↪ M) :
    multijet I 𝓘(ℝ, W) (fun _ : Fin 2 => 1) f ((Equiv.swap 0 1).toEmbedding.trans x) ∈
      criticalOverCritical I M π τ ↔
        multijet I 𝓘(ℝ, W) (fun _ : Fin 2 => 1) f x ∈ criticalOverCritical I M π τ := by
  simp only [multijet_mem_iff, Fin.forall_fin_two, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact ⟨fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩, fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩

/-- For functions, with no projection, these are the pairs of critical points with the same value. -/
theorem criticalOverCritical_function :
    criticalOverCritical I M (0 : ℝ →L[ℝ] V) (ContinuousLinearMap.id ℝ ℝ) =
      {p | (∀ i, p.1 i ∈ JetSpace.corankStratum I M le_rfl 1) ∧
        p ∈ MultijetSpace.coincidenceLocus I 𝓘(ℝ) M ℝ _} := by
  ext p
  refine and_congr (forall_congr' fun i => ?_) ?_
  · rw [ContinuousLinearMap.id_comp, JetSpace.corankStratum, Set.mem_ofPred_eq, Nat.add_eq_right,
      Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
    exact ContinuousLinearMap.coe_inj.symm
  · simp only [zero_apply, and_true, MultijetSpace.coincidenceLocus,
      Set.mem_ofPred_eq, Fin.forall_fin_two, true_and]
    exact ⟨fun h => ⟨h, h.symm⟩, fun h => h.1⟩

/-! ### The number of equations -/

variable (π τ E) in
/-- The equations of the degeneration on the values and the derivatives of a pair of jets. -/
def equations : (W × (E →L[ℝ] W)) × (W × (E →L[ℝ] W)) →ₗ[ℝ]
    ((E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) × ℝ × V where
  toFun p := ((τ ∘L p.1.2, τ ∘L p.2.2), τ (p.1.1 - p.2.1), π (p.1.1 - p.2.1))
  map_add' p q := by simp [ContinuousLinearMap.comp_add, add_sub_add_comm]
  map_smul' c p := by simp [← smul_sub]

/-- The degeneration is given by these equations. -/
theorem mem_iff_equations (p : MultijetSpace I 𝓘(ℝ, W) M W fun _ : Fin 2 => 1) :
    p ∈ criticalOverCritical I M π τ ↔ equations E π τ
      (((p.1 0).ends.2, JetSpace.differential le_rfl (p.1 0)),
        ((p.1 1).ends.2, JetSpace.differential le_rfl (p.1 1))) = 0 := by
  simp [criticalOverCritical, equations, Prod.ext_iff, Fin.forall_fin_two, sub_eq_zero]

/-- The equations are independent when the time and the projection are independent coordinates. -/
theorem surjective_equations (h : Function.Surjective fun w => (τ w, π w)) :
    Function.Surjective (equations E π τ) := by
  rintro ⟨⟨a, b⟩, t, v⟩
  obtain ⟨w, hw⟩ := h (t, v)
  obtain ⟨u, hu⟩ := h (1, 0)
  rw [Prod.mk.injEq] at hw hu
  refine ⟨((w, a.smulRight u), (0, b.smulRight u)), ?_⟩
  simp [equations, hw, Prod.ext_iff, ContinuousLinearMap.ext_iff, hu]

/-- The degeneration has codimension `2 dim M + 1 + dim V` in the space of pairs of jets. For a surface
this is `5 + dim V`, while the pairs of points of a surface have dimension `4`: for a projection to a
line the codimension in the space of surfaces is two. -/
theorem finrank_ker_equations [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    [FiniteDimensional ℝ V] (h : Function.Surjective fun w => (τ w, π w)) :
    Module.finrank ℝ (LinearMap.ker (equations E π τ)) +
        (2 * Module.finrank ℝ E + 1 + Module.finrank ℝ V) =
      Module.finrank ℝ ((W × (E →L[ℝ] W)) × (W × (E →L[ℝ] W))) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (equations E π τ)
  have h2 : Module.finrank ℝ (E →L[ℝ] ℝ) = Module.finrank ℝ E := by
    rw [← LinearMap.toContinuousLinearMap.finrank_eq]
    exact Subspace.dual_finrank_eq
  rw [LinearMap.range_eq_top.mpr (surjective_equations h), finrank_top, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_prod, h2, Module.finrank_self] at h1
  omega

/-! ### An example and a surface without the degeneration -/

/-- The projection of `ℝ² × ℝ × ℝ`, with the plane of the frames, the depth and the time, to the plane
of the frames. -/
def plane : (ℝ × ℝ) × ℝ × ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.fst ℝ _ _

/-- The time coordinate of `ℝ² × ℝ × ℝ`. -/
def time : (ℝ × ℝ) × ℝ × ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _

/-- A surface in 4-space on which two circles are born at the time `0`, one over the other. -/
def births : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, (ℝ × ℝ) × ℝ × ℝ), (ℝ × ℝ) × ℝ × ℝ⟯ :=
  ⟨fun p => ((p.2, 0), p.1, (p.1 ^ 2 - 1) ^ 2 + p.2 ^ 2), ContDiff.contMDiff (by fun_prop)⟩

/-- The two points at which the circles are born. -/
def birthPoints : Fin 2 ↪ ℝ × ℝ := ⟨![(-1, 0), (1, 0)], by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> norm_num at h⟩

/-- The surface has no self-intersection. -/
theorem births_injective : Function.Injective births := by
  intro p q h
  simp only [births, ContMDiffMap.coeFn_mk, Prod.mk.injEq] at h
  exact Prod.ext h.2.1 h.1.1

/-- The two births lie one over the other. -/
theorem births_mem : multijet _ _ (fun _ : Fin 2 => 1) births birthPoints ∈
    criticalOverCritical _ _ plane time := by
  have h0 (i : Fin 2) : time (births (birthPoints i)) = 0 := by
    change ((birthPoints i).1 ^ 2 - 1) ^ 2 + (birthPoints i).2 ^ 2 = 0
    fin_cases i <;> norm_num [show birthPoints 0 = (-1, 0) from rfl, show birthPoints 1 = (1, 0) from rfl]
  rw [multijet_mem_iff]
  refine ⟨fun i => ?_, (h0 0).trans (h0 1).symm, ?_⟩
  · rw [mfderiv_eq_fderiv]
    refine IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun p => (h0 i).trans_le ?_)
    change 0 ≤ (p.1 ^ 2 - 1) ^ 2 + p.2 ^ 2
    positivity
  · rfl

/-- The same two births side by side. -/
def births' : C^∞⟮𝓘(ℝ, ℝ × ℝ), ℝ × ℝ; 𝓘(ℝ, (ℝ × ℝ) × ℝ × ℝ), (ℝ × ℝ) × ℝ × ℝ⟯ :=
  ⟨fun p => ((p.2, p.1), 0, (p.1 ^ 2 - 1) ^ 2 + p.2 ^ 2), ContDiff.contMDiff (by fun_prop)⟩

/-- When the births are side by side, the surface has no two critical points one over the other. -/
theorem births'_notMem (x : Fin 2 ↪ ℝ × ℝ) : multijet _ _ (fun _ : Fin 2 => 1) births' x ∉
    criticalOverCritical _ _ plane time := by
  refine notMem_of_projection_ne births' x fun h => zero_ne_one (x.injective ?_)
  simp only [births', plane, ContMDiffMap.coeFn_mk, ContinuousLinearMap.coe_fst', Prod.mk.injEq] at h
  exact Prod.ext h.2 h.1

end Published.KnottedSurface.CriticalOverCriticalSanity
