import Canon.Other.Proofs.CharacterVariety.CurveLift
import Canon.Other.Proofs.Lemmas.CharacterVariety.TraceIdentities
import Canon.Other.Proofs.Lemmas.Skein.Derivation.Crossing
import Canon.Other.Proofs.Lemmas.Skein.Spin.TangentLoops
import Canon.Other.Proofs.Lemmas.Skein.Spin.TwistedShadow
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedLoops
import Canon.Other.Proofs.Skein.TraceHom

/-!
# The bracket of two loops that cross once

A trace homomorphism at `A = 1` has one sign on the two resolutions of two curves that cross once,
the product of their signs. So the derivation of a threaded curve, read on trace functions, sends
the trace of a loop crossing it once to a non-zero multiple of the difference of the traces of the
two resolutions.

## Main results

* `SkeinAlgebra.exists_sign_skein`: the values of a trace homomorphism;
* `SkeinAlgebra.exists_curveDerivation_trace_eq`: the bracket.
-/

noncomputable section

open scoped Manifold ContDiff MatrixGroups
open Polynomial Function

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold J ∞ F']

/-- The image of a simple closed curve under an injective immersion. -/
def SimpleClosedCurve.image (γ : SimpleClosedCurve I F) {f : F → F'} (hf : ContMDiff I J ∞ f)
    (hinj : Injective f) (himm : ∀ x, Injective (mfderiv I J f x)) : SimpleClosedCurve J F' where
  toFun := f ∘ γ.toFun
  contMDiff_toFun := hf.comp γ.contMDiff_toFun
  periodic t := congrArg f (γ.periodic t)
  injective_mod s t h := γ.injective_mod s t (hinj h)
  immersion t h0 := γ.immersion t <| himm _ <| by
    rw [mfderiv_comp t (hf.mdifferentiableAt (by simp))
      (γ.contMDiff_toFun.mdifferentiableAt (by simp))] at h0
    exact h0.trans (map_zero _).symm

variable {o : ManifoldOrientation I F}

open CharacterVariety in
/-- A trace homomorphism at `A = 1` sends each simple loop to plus or minus its trace function. -/
theorem SkeinAlgebra.exists_sign_skein [T2Space F] {x : F}
    {e : SkeinAlgebra o ℂ (1 : ℂˣ) →ₐ[ℂ] coordinateRing (FundamentalGroup F x)}
    (he : IsTraceHom x e) (γ : SimpleClosedCurve I F) {a : FundamentalGroup F x}
    (ha : LoopRepresents γ a) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ e (γ.skein o ℂ 1) = s • regularTraceFunction _ a := by
  obtain ⟨hE, hF, ⟨h, -⟩ | ⟨v₀, σ, -, -, hσ⟩⟩ := he
  · exact absurd (congrArg Units.val h) (by norm_num)
  · have := NonzeroTangent.pathConnectedSpace (I := I) (F := F) (by omega)
    obtain ⟨g', hg'⟩ := γ.exists_loopRepresents_velocityLift (v₀ := v₀)
    refine ⟨((σ.sign g' : ℤ) : ℂ), ?_, Subtype.ext (hσ γ a g' ha hg')⟩
    rcases Int.units_eq_one_or (σ.sign g') with e | e <;> simp [e]

namespace SkeinAlgebra

open CharacterVariety Skein.Torus

variable [I.Boundaryless] [T2Space F]

/-- Let a punctured torus be embedded with longitude `γ` and meridian `η`, let `a` and `b` be
their classes, and let `f` be the composite of an inverse of a trace homomorphism at `1` and a
Chebyshev–Frobenius map. The derivation of `γ` sends `f (t b)` to a non-zero multiple of
`f (t (b a) - t (b⁻¹ a))`. -/
theorem exists_curveDerivation_trace_eq (hE : Module.finrank ℝ E = 2) {N : ℕ} (hN : 0 < N)
    {ζ : ℂˣ} (hζ : IsPrimitiveRoot ((ζ : ℂ) ^ 4) N) (hζN : (ζ : ℂ) ^ N = 1)
    [Module.Free (DualNumber ℂ) (SkeinAlgebra o (DualNumber ℂ) (dualUnit ζ))] {x : F}
    {e : SkeinAlgebra o ℂ (1 : ℂˣ) ≃ₐ[ℂ] coordinateRing (FundamentalGroup F x)}
    (he : IsTraceHom x e.toAlgHom)
    {Ch : SkeinAlgebra o ℂ (1 : ℂˣ) →ₐ[ℂ] SkeinAlgebra o ℂ ζ} (hCh : IsChebyshevThreading N Ch)
    {Φ : punctured → F} (hΦ : ContMDiff ((𝓡 1).prod (𝓡 1)) I ∞ Φ) (hinj : Injective Φ)
    (ho : IsOrientationPreserving puncturedOrientation o Φ) {γ : SimpleClosedCurve I F}
    (hγ : Φ '' x₁.range = γ.range)
    (h : FundamentalGroup punctured crossingPoint →* FundamentalGroup F x)
    (hh : ∀ (δ : ℝ → punctured) g, LoopRepresents δ g → LoopRepresents (Φ ∘ δ) (h g)) :
    ∃ c : ℂ, c ≠ 0 ∧
      curveDerivation hE hζN γ (Ch (e.symm (regularTraceFunction _ (h meridianClass)))) =
        c • Ch (e.symm (regularTraceFunction _ (h meridianClass * h longitudeClass) -
          regularTraceFunction _ ((h meridianClass)⁻¹ * h longitudeClass))) := by
  set a := h longitudeClass
  set b := h meridianClass
  let push := fun δ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured =>
    δ.image hΦ hinj ho.injective_mfderiv
  have hrange : ∀ δ, Φ '' SimpleClosedCurve.range δ = (push δ).range := fun δ =>
    (Set.range_comp Φ δ.toFun).symm
  let γ' := push x₁
  obtain ⟨hr₃, hr₄⟩ := loopRepresents_resolutions
  obtain ⟨s₁, hs₁, e₁⟩ := exists_sign_skein he γ' (hh _ _ loopRepresents_longitudeClass)
  obtain ⟨s₂, hs₂, e₂⟩ := exists_sign_skein he (push x₂) (hh _ _ loopRepresents_meridianClass)
  obtain ⟨s₃, hs₃, e₃⟩ := exists_sign_skein he (push x₃) (a := b * a) (by
    rw [← map_mul]; exact hh _ _ hr₃)
  obtain ⟨s₄, hs₄, e₄⟩ := exists_sign_skein he (push otherResolution) (a := b⁻¹ * a) (by
    rw [← map_inv, ← map_mul]; exact hh _ _ hr₄)
  -- the signs
  have hprod : (γ'.skein o ℂ 1) * (push x₂).skein o ℂ 1 =
      (push x₃).skein o ℂ 1 + (push otherResolution).skein o ℂ 1 := by
    have h := congrArg (inducedMap ℂ 1 hΦ hinj ho) (x₁_mul_x₂ (R := ℂ) 1)
    rw [← otherResolution] at h
    simp only [map_mul, map_add, inv_one, Units.val_one, one_smul,
      fun δ => map_mk_flatLift_of_range_eq (R := ℂ) 1 hΦ hinj ho δ (push δ) (hrange δ)] at h
    exact h
  have hsign : s₁ * s₂ = s₃ ∧ s₁ * s₂ = s₄ := by
    have h := congrArg e.toAlgHom hprod
    rw [map_mul, map_add, e₁, e₂, e₃, e₄] at h
    have h₀ := congrFun (congrArg Subtype.val h) (⟨character (1 : FundamentalGroup F x →* SL(2, ℂ)), Set.mem_range_self _⟩ : characterVariety _)
    simp [regularTraceFunction, traceFunction, character] at h₀
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> rcases hs₃ with rfl | rfl <;>
      rcases hs₄ with rfl | rfl <;> first | (norm_num; done) | (norm_num at h₀)
  have hsymm : ∀ (δ : SimpleClosedCurve I F) (g : FundamentalGroup F x) (s : ℂ),
      (s = 1 ∨ s = -1) → e.toAlgHom (δ.skein o ℂ 1) = s • regularTraceFunction _ g →
      Ch (e.symm (regularTraceFunction _ g)) =
        s • aeval (δ.skein o ℂ ζ) (Chebyshev.C ℂ (N : ℤ)) := by
    intro δ g s hs h
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [show regularTraceFunction _ g = e (s • δ.skein o ℂ 1) by
      rw [map_smul]
      exact ((congrArg (s • ·) h).trans (by rw [smul_smul, hss, one_smul])).symm,
      e.symm_apply_apply, map_smul, hCh δ]
  have key := curveDerivation_aeval_chebyshev hE hN hζ hζN hΦ hinj ho hγ (hrange x₂) (hrange x₃)
    (hrange otherResolution)
  refine ⟨2 * (N : ℂ) ^ 2 / ζ * s₁, ?_, ?_⟩
  · have : s₁ ≠ 0 := by rcases hs₁ with rfl | rfl <;> norm_num
    simp [hN.ne', this]
  · have hlin : ∀ (r : ℂ) (y : SkeinAlgebra o ℂ ζ),
        curveDerivation hE hζN γ (r • y) = r • curveDerivation hE hζN γ y :=
      fun r y => curveDerivation_smul hE hζN γ r y
    rw [hsymm _ b s₂ hs₂ e₂, hlin, key, map_sub, map_sub, hsymm _ _ s₃ hs₃ e₃,
      hsymm _ _ s₄ hs₄ e₄]
    simp only [smul_sub, smul_smul]
    have hss : s₁ * s₁ = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
    congr 2 <;> [rw [← hsign.1]; rw [← hsign.2]] <;>
      linear_combination (-(2 * (N : ℂ) ^ 2 / ζ) * s₂) * hss

end SkeinAlgebra

end Canon

end
