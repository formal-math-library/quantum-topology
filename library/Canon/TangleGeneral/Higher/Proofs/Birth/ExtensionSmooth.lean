import Canon.Lemmas.Analysis.Hadamard
import Canon.TangleGeneral.Higher.Proofs.Birth.Squeeze.Levels

/-!
# Smooth cut-offs and primitives of smooth profiles

Over an extended simplex a profile is smooth when it is smooth on all parameters, read at their
points of the simplex.  So primitives from a moving smooth time and cut-offs between moving smooth
times are smooth profiles.

## Main results

* `TangleGeneral.Higher.IsSmoothProfile.primitive`: the primitive of a smooth profile.
* `TangleGeneral.Higher.isSmoothProfile_windowCutoff`: the cut-off between smooth times.
-/

open Set HigherBord Real
open CobordismLow
open CobordismLow.Sites (windowCutoff primitiveFrom)
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val contDiff_simplexPoint_val)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {l : ℕ} {μ : ℝ × ExtSimplex l → ℝ}

/-- A smooth map is one on all parameters, read at their points of the simplex. -/
theorem contDiff_comp_simplexPoint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ExtSimplex l → F} (ha : ExtSimplex.IsSmooth a) :
    ContDiff ℝ ∞ fun w ↦ a (simplexPoint w) := by
  obtain ⟨A, hA, e⟩ := ha
  simpa only [Function.comp_def, e] using hA.comp contDiff_simplexPoint_val

/-- A function is a smooth profile exactly when it is smooth on all parameters, read at their
points of the simplex. -/
theorem isSmoothProfile_iff :
    IsSmoothProfile μ ↔
      ContDiff ℝ ∞ fun q : ℝ × (Fin (l + 1) → ℝ) ↦ μ (q.1, simplexPoint q.2) := by
  refine ⟨fun ⟨G, hG, e⟩ ↦ ?_, fun h ↦ ⟨_, h, fun X s ↦ by simp [simplexPoint_val]⟩⟩
  simpa only [Function.comp_def, e] using hG.comp
    (contDiff_fst.prodMk (contDiff_simplexPoint_val.comp contDiff_snd))

/-- The sum of smooth profiles is one. -/
theorem IsSmoothProfile.add {ν : ℝ × ExtSimplex l → ℝ} (hμ : IsSmoothProfile μ)
    (hν : IsSmoothProfile ν) : IsSmoothProfile fun z ↦ μ z + ν z :=
  isSmoothProfile_iff.2 ((isSmoothProfile_iff.1 hμ).add (isSmoothProfile_iff.1 hν))

/-- The primitive of a smooth profile from a smooth time is one. -/
theorem IsSmoothProfile.primitive {c : C(ExtSimplex l, ℝ)} (hμ : IsSmoothProfile μ)
    (hc : ExtSimplex.IsSmooth c) : IsSmoothProfile (primitiveFrom c μ) := by
  have hf := isSmoothProfile_iff.1 hμ
  have hC := contDiff_comp_simplexPoint hc
  have h₁ : ContDiff ℝ ∞ (Function.uncurry fun (q : ℝ × (Fin (l + 1) → ℝ)) (u : ℝ) ↦
      μ (c (simplexPoint q.2) + (q.1 - c (simplexPoint q.2)) * u, simplexPoint q.2)) := by
    have hC' : ContDiff ℝ ∞ fun r : (ℝ × (Fin (l + 1) → ℝ)) × ℝ ↦ c (simplexPoint r.1.2) :=
      hC.comp (contDiff_snd.comp contDiff_fst)
    exact hf.comp ((hC'.add (((contDiff_fst.comp contDiff_fst).sub hC').mul contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_fst))
  refine isSmoothProfile_iff.2 ?_
  convert (contDiff_fst.sub (hC.comp contDiff_snd)).smul
    (contDiff_intervalIntegral_of_contDiff h₁) using 1
  funext q
  show primitiveFrom c μ _ = _
  simp only [Pi.smul_apply', Function.comp_apply]
  rw [intervalIntegral.smul_integral_comp_add_mul
    (fun t ↦ μ (t, simplexPoint q.2))]
  simp [primitiveFrom]

variable {a' a b b' : C(ExtSimplex l, ℝ)} (ha : ∀ s, a' s < a s) (hb : ∀ s, b s < b' s)
  (ha' : ExtSimplex.IsSmooth a') (has : ExtSimplex.IsSmooth a) (hbs : ExtSimplex.IsSmooth b)
  (hb' : ExtSimplex.IsSmooth b')
include ha hb ha' has hbs hb'

/-- The cut-off between smooth times is a smooth profile. -/
theorem isSmoothProfile_windowCutoff : IsSmoothProfile (windowCutoff a' a b b') := by
  have hA' := contDiff_comp_simplexPoint ha'
  have hA := contDiff_comp_simplexPoint has
  have hB := contDiff_comp_simplexPoint hbs
  have hB' := contDiff_comp_simplexPoint hb'
  exact isSmoothProfile_iff.2 ((smoothTransition.contDiff.comp
    ((contDiff_fst.sub (hA'.comp contDiff_snd)).mul
      (((hA.sub hA').inv fun _ ↦ (sub_pos.2 (ha _)).ne').comp contDiff_snd))).mul
    (smoothTransition.contDiff.comp (((hB'.comp contDiff_snd).sub contDiff_fst).mul
      (((hB'.sub hB).inv fun _ ↦ (sub_pos.2 (hb _)).ne').comp contDiff_snd))))

end TangleGeneral.Higher
