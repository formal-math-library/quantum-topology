import Canon.Lemmas.FurtherTheory.LagrangianFloer.ProjectiveSpace
import Canon.Lemmas.Links3.Manifold.ProjectiveBundle
import Canon.Lemmas.Links3.Manifold.SwapBundle
import Canon.Published3.Manifold.ProjectiveBundle

/-!
# Tests for the projective bundle
-/

namespace Published3.ProjectiveBundle

open Bundle Module Set FurtherTheory.LagrangianFloer
open scoped Manifold ContDiff LinearAlgebra.Projectivization

/-- The projective bundle of a holomorphic vector bundle is a complex manifold with a holomorphic
map to the base. -/
theorem holomorphic_proj {r : ℕ} {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℂ, V) ω X] {E : X → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace (Fin (r + 1) → ℂ) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Fin (r + 1) → ℂ) E] [VectorBundle ℂ (Fin (r + 1) → ℂ) E]
    [ContMDiffVectorBundle ω (Fin (r + 1) → ℂ) E 𝓘(ℂ, V)] :
    IsManifold (𝓘(ℂ, V).prod 𝓘(ℂ, Fin r → ℂ)) ω (ProjectiveBundle ℂ r E) ∧
      ContMDiff (𝓘(ℂ, V).prod 𝓘(ℂ, Fin r → ℂ)) 𝓘(ℂ, V) ω (proj : ProjectiveBundle ℂ r E → X) :=
  ⟨inferInstance, contMDiff_proj⟩

/-- The complex projective space maps holomorphically to a fibre of the projective bundle of a
trivial bundle. -/
theorem holomorphic_fibre {r : ℕ} {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℂ, V) ω X] (x : X) :
    ContMDiff 𝓘(ℂ, Fin r → ℂ) (𝓘(ℂ, V).prod 𝓘(ℂ, Fin r → ℂ)) ω
      fun p : ProjectiveSpace r => (mk x p : ProjectiveBundle ℂ r (Trivial X (Fin (r + 1) → ℂ))) :=
        fun p => by
  set f := fun p : ProjectiveSpace r =>
    (mk x p : ProjectiveBundle ℂ r (Trivial X (Fin (r + 1) → ℂ)))
  have he := chart_mem_atlas (Fin r → ℂ) p
  have hp := mem_chart_source (Fin r → ℂ) p
  obtain ⟨i, hi⟩ : ∃ i, ⇑(chartAt (Fin r → ℂ) p).symm = ProjectiveSpace.point i := ⟨_, rfl⟩
  have h : ContMDiff 𝓘(ℂ, Fin r → ℂ) (𝓘(ℂ, V).prod 𝓘(ℂ, Fin r → ℂ)) ω
      (f ∘ ProjectiveSpace.point i) :=
    fun u => contMDiffAt_mk (E := Trivial X (Fin (r + 1) → ℂ))
      (v := fun u => ⟨x, i.insertNth (α := fun _ => ℂ) 1 u⟩) (ProjectiveSpace.insertNth_ne_zero i)
      (contMDiffAt_totalSpace.2 ⟨contMDiffAt_const,
        (contDiff_pi.2 (ProjectiveSpace.contDiff_insertNth i)).contMDiff u⟩)
  refine (((h _).comp p (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)
    |>.contMDiffAt ((chartAt (Fin r → ℂ) p).open_source.mem_nhds hp)))).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (Fin r → ℂ) p).open_source.mem_nhds hp] with q hq
  rw [Function.comp_apply, Function.comp_apply, ← hi, (chartAt (Fin r → ℂ) p).left_inv hq]

/-- The projective bundle of a line bundle is the base. -/
theorem isHomeomorph_proj {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
    {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
    [TopologicalSpace (TotalSpace (Fin 1 → 𝕜) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Fin 1 → 𝕜) E] [VectorBundle 𝕜 (Fin 1 → 𝕜) E] :
    IsHomeomorph (proj : ProjectiveBundle 𝕜 0 E → B) := by
  have h (p : ProjectiveBundle 𝕜 0 E) :
      lineAt (trivializationAt (Fin 1 → 𝕜) E p.proj) 0 p.proj 0 = p := by
    obtain ⟨j, hj⟩ := exists_vector_ne_zero (trivializationAt (Fin 1 → 𝕜) E p.proj) p
    rw [Fin.fin_one_eq_zero j] at hj
    exact (congrArg _ (Subsingleton.elim _ _)).trans (lineAt_affineCoord hj)
  refine ⟨continuous_proj, isOpenMap_proj, fun p q hpq => ?_,
    fun x => ⟨lineAt (trivializationAt (Fin 1 → 𝕜) E x) 0 x 0, rfl⟩⟩
  rw [← h p, ← h q, hpq]

/-- The line with the coordinates `(1, 0)` in one trivialisation of a plane bundle is a continuous
function of the point, also where another trivialisation is preferred. -/
theorem continuous_mk_frame : Continuous fun x =>
    (mk x (Projectivization.mk ℝ (SwapBundle.frame x) (SwapBundle.frame_ne_zero x)) :
      ProjectiveBundle ℝ 1 SwapBundle.core.Fiber) :=
  continuous_iff_continuousAt.2 fun x => (contMDiffAt_mk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (n := 0)
    SwapBundle.frame_ne_zero (contMDiff_zero_iff.2 SwapBundle.continuous_frame x)).continuousAt

/-- The projective bundle over a Hausdorff space is Hausdorff. -/
theorem t2Space_of_base {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B] {r : ℕ}
    {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
    [TopologicalSpace (TotalSpace (Fin (r + 1) → 𝕜) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Fin (r + 1) → 𝕜) E] [VectorBundle 𝕜 (Fin (r + 1) → 𝕜) E] [T2Space B] :
    T2Space (ProjectiveBundle 𝕜 r E) := t2Space

/-- The two affine coordinates on the lines of a plane bundle are inverse to each other. -/
theorem chart_trans_inv {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
    {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
    [TopologicalSpace (TotalSpace (Fin 2 → 𝕜) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Fin 2 → 𝕜) E] [VectorBundle 𝕜 (Fin 2 → 𝕜) E]
    (e : Trivialization (Fin 2 → 𝕜) (π (Fin 2 → 𝕜) E)) [MemTrivializationAtlas e] {x : B}
    (hx : x ∈ e.baseSet) (t : Fin 1 → 𝕜) :
    (chart (r := 1) e 0).symm.trans (chart (r := 1) e 1) (x, t) = (x, fun i => (t i)⁻¹) := by
  refine (chart_trans_apply (r := 1) e e 0 1 ⟨hx, hx⟩).trans (Prod.ext rfl (funext fun i => ?_))
  have h : changeVector (r := 1) e e 0 (x, t) = affineVector 0 t := by
    rw [changeVector, Trivialization.coe_coordChangeL e e ⟨hx, hx⟩]
    exact (e.linearEquivAt 𝕜 x hx).apply_symm_apply _
  rw [Fin.fin_one_eq_zero i]
  show affineCoord 1 _ 0 = _
  rw [h]
  exact one_div _

end Published3.ProjectiveBundle
