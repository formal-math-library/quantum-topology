import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The variation of a function along a link

The variation of a function along a framed link is the integral of the absolute value of its
derivative along the components. It adds up over unions and is pulled back by maps, so for smooth
functions it measures how long a link is without a choice of metric.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]

/-- The total variation of a function along the components of a framed link. -/
def variation (L : FramedLink I M) (h : M → ℝ) : ℝ :=
  ∑ i, ∫ t in (0 : ℝ)..1, |deriv (fun s => h (L.band i s).proj) t|

/-- The variation is not negative. -/
lemma variation_nonneg (L : FramedLink I M) (h : M → ℝ) : 0 ≤ L.variation h :=
  Finset.sum_nonneg fun _ _ =>
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _

/-- The variation along a union is the sum of the variations. -/
lemma variation_union (L₁ L₂ : FramedLink I M) (hd : Disjoint L₁.image L₂.image) (h : M → ℝ) :
    (L₁.union L₂ hd).variation h = L₁.variation h + L₂.variation h := by
  change ∑ i : Fin (L₁.numComponents + L₂.numComponents), ∫ t in (0 : ℝ)..1,
    |deriv (fun s => h (Fin.append L₁.band L₂.band i s).proj) t| = _
  rw [Fin.sum_univ_add]
  simp [variation]

/-- The variation along the image of a link is the variation of the pulled back function. -/
lemma variation_map (L : FramedLink I M) {f : M → N} (hf : ContMDiff I J ∞ f)
    (hinj : Function.Injective f) (himm : ∀ x, Function.Injective (mfderiv I J f x)) (h : N → ℝ) :
    (L.map hf hinj himm).variation h = L.variation (h ∘ f) :=
  rfl

end Canon.FramedLink
