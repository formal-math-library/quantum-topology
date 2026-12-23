import Canon.Lemmas.Links3.Manifold.TautologicalBundle
import Canon.Published3.Manifold.TautologicalBundle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tests for the tautological line bundle
-/

namespace Published3

open Bundle Module Set ProjectiveBundle
open scoped Manifold ContDiff LinearAlgebra.Projectivization Topology

section General

variable {𝕜 B : Type*} [Field 𝕜] {r : ℕ} {E : B → Type*} [∀ x, AddCommGroup (E x)]
  [∀ x, Module 𝕜 (E x)]

/-- The fibre over the line through `v` is that line. -/
theorem tautologicalLine_mk {x : B} {v : E x} (hv : v ≠ 0) :
    tautologicalLine (mk x (Projectivization.mk 𝕜 v hv) : ProjectiveBundle 𝕜 r E) =
      Submodule.span 𝕜 {v} :=
  Projectivization.submodule_mk v hv

/-- The fibres are lines. -/
theorem finrank_tautologicalLine (p : ProjectiveBundle 𝕜 r E) :
    finrank 𝕜 (tautologicalLine p) = 1 := p.line.finrank_submodule

end General

/-- The tautological line bundle of a holomorphic vector bundle is a holomorphic line bundle. -/
theorem isContMDiff_of_holomorphic {r : ℕ} {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℂ, V) ω X] {E : X → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace (Fin (r + 1) → ℂ) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Fin (r + 1) → ℂ) E] [VectorBundle ℂ (Fin (r + 1) → ℂ) E]
    [ContMDiffVectorBundle ω (Fin (r + 1) → ℂ) E 𝓘(ℂ, V)] :
    (tautologicalBundle ℂ r E).IsContMDiff (𝓘(ℂ, V).prod 𝓘(ℂ, Fin r → ℂ)) ω :=
  isContMDiff_tautologicalBundle

/-- The tautological line bundle of a line bundle is the line bundle itself. -/
theorem tautologicalLine_eq_top {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
    {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
    [TopologicalSpace (TotalSpace (Fin 1 → 𝕜) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Fin 1 → 𝕜) E] [VectorBundle 𝕜 (Fin 1 → 𝕜) E] (p : ProjectiveBundle 𝕜 0 E) :
    tautologicalLine p = ⊤ := by
  have e := fibreEquiv (r := 0) (trivializationAt (Fin 1 → 𝕜) E p.proj) p.proj
  have : FiniteDimensional 𝕜 (E p.proj) := e.symm.finiteDimensional
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [finrank_tautologicalLine, e.finrank_eq, Module.finrank_fin_fun]

/-- **Non-triviality.** Every continuous section of the tautological line bundle on the real
projective line has a zero. -/
theorem exists_eq_zero_of_continuous
    (s : ∀ p : ProjectiveBundle ℝ 1 (Trivial Unit (Fin 2 → ℝ)), tautologicalLine p)
    (hs : Continuous[_, (tautologicalBundle ℝ 1 (Trivial Unit (Fin 2 → ℝ))).totalSpaceTopology]
      fun p => TotalSpace.mk' ℝ p (s p)) : ∃ p, s p = 0 := by
  let _ := (tautologicalBundle ℝ 1 (Trivial Unit (Fin 2 → ℝ))).totalSpaceTopology
  set w : ℝ → Fin 2 → ℝ := fun θ => ![Real.cos θ, Real.sin θ]
  have hw (θ : ℝ) : w θ ≠ 0 := fun h => by
    have h0 : Real.cos θ = 0 := congrFun h 0
    have h1 : Real.sin θ = 0 := congrFun h 1
    simpa [h0, h1] using Real.sin_sq_add_cos_sq θ
  set γ : ℝ → ProjectiveBundle ℝ 1 (Trivial Unit (Fin 2 → ℝ)) := fun θ =>
    mk () (Projectivization.mk ℝ (w θ) (hw θ))
  have hγ : Continuous γ := continuous_iff_continuousAt.2 fun θ =>
    (contMDiffAt_mk (E := Trivial Unit (Fin 2 → ℝ)) (I := 𝓘(ℝ, Unit)) (I' := 𝓘(ℝ, ℝ)) (n := 0)
      (v := fun θ => ⟨(), w θ⟩) hw (contMDiff_zero_iff.2
        ((Trivial.homeomorphProd Unit (Fin 2 → ℝ)).symm.continuous.comp
          (by fun_prop : Continuous fun θ => ((), w θ))) θ)).continuousAt
  set V : ProjectiveBundle ℝ 1 (Trivial Unit (Fin 2 → ℝ)) → Fin 2 → ℝ := fun p => (s p : Fin 2 → ℝ)
  have hV : Continuous V := continuous_snd.comp
    ((Trivial.homeomorphProd Unit (Fin 2 → ℝ)).continuous.comp (continuous_inclusion.comp hs))
  set f : ℝ → ℝ := fun θ => V (γ θ) 0 * Real.cos θ + V (γ θ) 1 * Real.sin θ
  have hf : Continuous f := by fun_prop
  have hπ : γ Real.pi = γ 0 := congrArg (mk ()) <|
    (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨-1, funext fun i => by fin_cases i <;> simp [w]⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, f θ = 0 := by
    have h : f Real.pi = -f 0 := by simp [f, hπ]
    rcases le_total (f 0) 0 with h0 | h0
    · exact mem_range_of_exists_le_of_exists_ge hf ⟨0, h0⟩ ⟨Real.pi, by linarith⟩
    · exact mem_range_of_exists_le_of_exists_ge hf ⟨Real.pi, by linarith⟩ ⟨0, h0⟩
  refine ⟨γ θ, ?_⟩
  have hs' : V (γ θ) ∈ (Projectivization.mk ℝ (w θ) (hw θ)).submodule := (s (γ θ)).2
  rw [Projectivization.submodule_mk] at hs'
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hs'
  have ha0 : a = 0 := by
    have h : f θ = a * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
      simp only [f, ← ha, w, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rwa [hθ, Real.sin_sq_add_cos_sq, mul_one, eq_comm] at h
  exact Subtype.ext (by rw [ha0, zero_smul] at ha; exact ha.symm)

end Published3
