import Canon.Other.Proofs.Lemmas.Knot.LinkingNumber
import Canon.Other.Proofs.Lemmas.Skein.FramingParity.ModelTangency
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy

/-!
# Collapsing part of a chart to a point

A cutoff in a positive chart gives a map of space that moves the part where it is one to a centre.
Pushing one of two disjoint loops by it keeps their linking number if the segments to the centre
miss the other loop.
-/

noncomputable section

open Set Function
open scoped ContDiff Manifold

namespace Canon.Skein.WritheForm

open FrameParity

/-- The cutoff that is one for `|x| ≤ r` and zero for `|x| ≥ R`. -/
def plateau (r R x : ℝ) : ℝ := Real.smoothTransition ((R ^ 2 - x ^ 2) / (R ^ 2 - r ^ 2))

lemma contDiff_plateau (r R : ℝ) : ContDiff ℝ ∞ (plateau r R) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

lemma plateau_eq_one {r R x : ℝ} (hr : 0 ≤ r) (hR : r < R) (hx : |x| ≤ r) : plateau r R x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [one_le_div (by nlinarith)]
  nlinarith [sq_abs x, abs_nonneg x]

lemma abs_lt_of_plateau_ne_zero {r R x : ℝ} (hr : 0 ≤ r) (hR : r < R) (hx : plateau r R x ≠ 0) :
    |x| < R := by
  by_contra hle
  push Not at hle
  refine hx (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ ?_)) <;>
    nlinarith [sq_abs x, abs_nonneg x]

lemma plateau_nonneg (r R x : ℝ) : 0 ≤ plateau r R x := Real.smoothTransition.nonneg _

lemma plateau_le_one (r R x : ℝ) : plateau r R x ≤ 1 := Real.smoothTransition.le_one _

variable {o : ManifoldOrientation (𝓡 3) E3} {φ : E3 → E3}

/-- The map that in the chart moves a point the fraction `b` of the way to the centre `c`, and is
the identity outside the chart. -/
def collapse (φ : E3 → E3) (b : E3 → ℝ) (c : E3) : E3 → E3 :=
  extendById φ fun q => q + b q • (c - q)

lemma collapse_apply (hφ : Injective φ) (b : E3 → ℝ) (c q : E3) :
    collapse φ b c (φ q) = φ (q + b q • (c - q)) :=
  extendById_apply hφ _ q

lemma collapse_of_eq_one (hφ : Injective φ) {b : E3 → ℝ} {c q : E3} (hb : b q = 1) :
    collapse φ b c (φ q) = φ c := by
  rw [collapse_apply hφ, hb, one_smul, add_sub_cancel]

/-- Pushing the second loop by a collapse keeps the linking number, if it stays off the first. -/
lemma linkingNumber_collapse (hφ : IsPositiveEmbedding o φ) {γ δ : ℝ → E3}
    (h : AreDisjointLoops γ δ) (hδ : ContDiff ℝ 1 δ) {b : E3 → ℝ} (hb : ContDiff ℝ ∞ b) {C : Set E3}
    (hC : IsCompact C) (hbC : ∀ q, q ∉ C → b q = 0) {c : E3}
    (havoid : ∀ u q, b q ≠ 0 → φ q = δ u → ∀ w ∈ Icc (0 : ℝ) 1, ∀ t,
      γ t ≠ φ (q + (w * b q) • (c - q))) :
    ∃ h' : AreDisjointLoops γ (fun u => collapse φ b c (δ u)),
      linkingNumber h' = linkingNumber h := by
  let g : ℝ → E3 → E3 := fun w q => q + (w * b q) • (c - q)
  have hg : ContDiff ℝ ∞ fun p : ℝ × E3 => g p.1 p.2 :=
    contDiff_snd.add ((contDiff_fst.mul (hb.comp contDiff_snd)).smul
      (contDiff_const.sub contDiff_snd))
  have hG : ContDiff ℝ 1 fun p : ℝ × ℝ => extendById φ (g p.1) (δ p.2) :=
    ((contMDiff_extendById (I := 𝓡 3) hφ.2.1 hφ.1 hφ.bijective_mfderiv hg hC
      fun w q hq => by simp [g, hbC q hq]).of_le (by simp)).comp
        (contDiff_fst.contMDiff.prodMk (hδ.comp contDiff_snd).contMDiff) |>.contDiff
  have hper : ∀ w, Periodic (fun u => extendById φ (g w) (δ u)) 1 := fun w u => by
    simp only [h.periodic_right u]
  have hne : ∀ w ∈ Icc (0 : ℝ) 1, ∀ t u, γ t ≠ extendById φ (g w) (δ u) := fun w hw t u => by
    by_cases hu : ∃ q, φ q = δ u
    · obtain ⟨q, hq⟩ := hu
      rcases eq_or_ne (b q) 0 with h0 | h0
      · rw [← hq, extendById_apply hφ.1.injective]
        simpa [g, h0, hq] using h.apply_ne t u
      · rw [← hq, extendById_apply hφ.1.injective]
        exact havoid u q h0 hq w hw t
    · rw [extendById, extend_apply' _ _ _ hu]
      exact h.apply_ne t u
  have hd : ∀ w : Icc (0 : ℝ) 1,
      AreDisjointLoops γ fun u => extendById φ (g w) (δ u) := fun w =>
    ⟨h.contDiff_left, hG.comp (contDiff_const.prodMk contDiff_id), h.periodic_left, hper w,
      hne w w.2⟩
  have key := gaussLinkingIntegral_eq_of_homotopy (Γ := fun _ : Icc (0 : ℝ) 1 => γ)
    (Δ := fun w u => extendById φ (g w) (δ u)) (h.contDiff_left.continuous.comp continuous_snd)
    ((h.contDiff_left.continuous_deriv le_rfl).comp continuous_snd)
    (hG.continuous.comp (f := fun p : Icc (0 : ℝ) 1 × ℝ => ((p.1 : ℝ), p.2)) (by fun_prop))
    (((hG.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
      (f := fun p : Icc (0 : ℝ) 1 × ℝ => ((p.1 : ℝ), p.2)) (by fun_prop) |>.congr fun p => by
        exact (((hG.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt (p.2 : ℝ)
          ((hasDerivAt_const _ (p.1 : ℝ)).prodMk (hasDerivAt_id _))).deriv).symm)
    hd ⟨1, zero_le_one, le_rfl⟩ ⟨0, le_rfl, zero_le_one⟩
  have hd1 : AreDisjointLoops γ fun u => collapse φ b c (δ u) := by
    simpa [g, collapse] using hd ⟨1, zero_le_one, le_rfl⟩
  refine ⟨hd1, linkingNumber_eq_of_eq_intCast _ ?_⟩
  rw [linkingNumber_cast h]
  have e0 : (fun u => extendById φ (fun q => q) (δ u)) = δ := funext fun u => by
    by_cases hu : ∃ q, φ q = δ u
    · obtain ⟨q, hq⟩ := hu
      rw [← hq, extendById_apply hφ.1.injective]
    · rw [extendById, extend_apply' _ _ _ hu]; rfl
  simpa [g, collapse, e0] using key

end Canon.Skein.WritheForm

end
