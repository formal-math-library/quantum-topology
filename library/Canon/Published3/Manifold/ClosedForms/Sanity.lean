/-
Tests for the closed differential forms on a manifold.
-/
import Canon.Lemmas.Analysis.AlternatingWedge
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Published3.Manifold.ClosedForms
import Canon.Published3.Manifold.DeRhamAlgebra

namespace Published3.ClosedFormsSanity

open scoped Manifold ContDiff
open Manifold

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {p q : ℕ}

/-- A form is closed when it is smooth and its derivative vanishes. -/
theorem mem_iff (η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    η ∈ closedForms I M q ↔ IsSmoothForm I η ∧ extDeriv I η = 0 :=
  ⟨fun ⟨θ, h, e⟩ => e ▸ ⟨θ.2, h⟩, fun h => ⟨⟨η, h.1⟩, h.2, rfl⟩⟩

/-- Property: the derivative of a smooth form is closed. -/
theorem exactForms_le (q : ℕ) : exactForms I M q ≤ closedForms I M q := fun η hη => by
  cases q with
  | zero => exact (Submodule.mem_bot ℝ).1 hη ▸ zero_mem _
  | succ q =>
    obtain ⟨ζ, rfl⟩ := hη
    exact (mem_iff _).2 ⟨ζ.2.extDeriv, extDeriv_extDeriv ζ.2⟩

/-- Comparison: the de Rham cohomology of degree `q` vanishes exactly if all closed forms of degree
`q` are exact. -/
theorem subsingleton_deRhamCohomology_iff (q : ℕ) :
    Subsingleton (deRhamCohomology I M q) ↔ closedForms I M q ≤ exactForms I M q := by
  refine Submodule.Quotient.subsingleton_iff.trans ⟨fun h η hη => ?_, fun h => ?_⟩
  · obtain ⟨θ, hθ, rfl⟩ := hη
    exact h.ge (show (⟨θ, hθ⟩ : LinearMap.ker (extDerivLinear I M q)) ∈ ⊤ from trivial)
  · exact eq_top_iff.2 fun η _ => h ⟨η.1, η.2, rfl⟩

/-- Comparison: the closed forms are the cycles of the de Rham complex. -/
theorem d_of_eq_zero_iff (η : smoothForms I M q) :
    (deRhamAlgebra I M).obj.d (DeRhamForms.of I M q η) = 0 ↔ η.1 ∈ closedForms I M q := by
  refine Iff.trans ?_ ((mem_iff η.1).trans (and_iff_right η.2)).symm
  refine ⟨fun h => ?_, fun h => (DeRhamForms.d_of η).trans ?_⟩
  · exact congrArg Subtype.val (DeRhamForms.of_injective
      ((DeRhamForms.d_of η).symm.trans (h.trans (map_zero _).symm)))
  · exact (congrArg _ (show DeRhamForms.diff I M q η = 0 from Subtype.ext h)).trans (map_zero _)

/-- Value: on a connected manifold the closed forms of degree zero are the constant functions. -/
theorem functionForm_mem_iff [ConnectedSpace M] (f : M → ℝ) :
    functionForm I f ∈ closedForms I M 0 ↔ ∃ c, ∀ x, f x = c := by
  rw [mem_iff]
  refine ⟨fun ⟨h, h'⟩ => ?_, fun ⟨c, hc⟩ => ?_⟩
  · obtain ⟨x₀⟩ : Nonempty M := inferInstance
    exact ⟨f x₀, fun x => eq_of_extDeriv_eq_zero h h' x x₀⟩
  · obtain rfl : f = fun _ => c := funext hc
    refine ⟨isSmoothForm_functionForm contMDiff_const, funext fun x =>
      ContinuousAlternatingMap.ext fun v => ?_⟩
    have hv : v = ![v 0] := funext fun i => by fin_cases i; rfl
    rw [hv]
    refine (differential_apply (mdifferentiable_const x) (v 0)).trans ?_
    rw [mfderiv_const]
    rfl

/-- Example: the constant function `1` on the line is closed. -/
theorem one_mem : functionForm 𝓘(ℝ) (fun _ : ℝ => 1) ∈ closedForms 𝓘(ℝ) ℝ 0 :=
  (functionForm_mem_iff _).2 ⟨1, fun _ => rfl⟩

/-- Value: a smooth form whose degree is the dimension of the manifold is closed. -/
theorem mem_of_finrank_le [FiniteDimensional ℝ E] (hq : Module.finrank ℝ E ≤ q)
    {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hη : IsSmoothForm I η) :
    η ∈ closedForms I M q :=
  (mem_iff η).2 ⟨hη, funext fun x => ContinuousAlternatingMap.eq_zero_of_finrank_lt (E := E)
    (Nat.lt_succ_of_le hq) (extDeriv I η x)⟩

/-- Non-example: the one-form `x dy` on the plane is not closed. -/
theorem xdy_notMem : (fun p : ℝ × ℝ => p.1 • ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ
    (0 : Fin 1) (ContinuousLinearMap.snd ℝ ℝ ℝ)) ∉ closedForms 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 1 := fun h => by
  have h1 := congrFun (((extDeriv_self (E := ℝ × ℝ) (V := ℝ) (k := 1) _)).symm.trans
    ((mem_iff _).1 h).2) 0
  have h2 := ContinuousAlternatingMap.extDeriv_fst_smul_ofSubsingleton_snd 0 (1, 0) (0, 1)
  rw [h1] at h2
  have h3 : (0 : ℝ) = 1 * 1 - 0 * 0 := h2
  norm_num at h3

/-- Property: a smooth map pulls closed forms back to closed forms. -/
theorem pullback_mem {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N] {f : N → M} (hf : ContMDiff J I ∞ f)
    {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hη : η ∈ closedForms I M q) :
    pullback J I f η ∈ closedForms J N q := by
  obtain ⟨h, h'⟩ := (mem_iff η).1 hη
  refine (mem_iff _).2 ⟨h.pullback hf, (extDeriv_pullback h hf).trans ?_⟩
  rw [h', pullback_zero]

/-- Property: the wedge product of closed forms is closed. -/
theorem wedgeForms_mem {α : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    {β : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hα : α ∈ closedForms I M p)
    (hβ : β ∈ closedForms I M q) : wedgeForms α β ∈ closedForms I M (p + q) := by
  have hα' := hα
  have hβ' := hβ
  rw [mem_iff] at hα hβ
  have h1 : DeRhamForms.d I M (DeRhamForms.of I M p ⟨α, hα.1⟩) = 0 := (d_of_eq_zero_iff _).2 hα'
  have h2 : DeRhamForms.d I M (DeRhamForms.of I M q ⟨β, hβ.1⟩) = 0 := (d_of_eq_zero_iff _).2 hβ'
  refine (d_of_eq_zero_iff (DeRhamForms.wedge I M p q ⟨α, hα.1⟩ ⟨β, hβ.1⟩)).1 ?_
  refine (congrArg (DeRhamForms.d I M) (DeRhamForms.of_mul_of _ _).symm).trans
    ((DeRhamForms.d_of_mul_of _ _).trans ?_)
  rw [h1, h2, zero_mul, mul_zero, smul_zero, add_zero]
  rfl

end Published3.ClosedFormsSanity
