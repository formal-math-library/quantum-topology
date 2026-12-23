/-
Strands of either sense along the loop through two halves of a handle.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.LoopFigures

/-!
# Strands along the loop

The loop in the standard narrow column about it.  Whatever increasing heights a column about the
loop has, its axis is a strand of this column over the images of the heights; and a rod in
coordinates turned over, with the height running backwards, is a strand which runs downwards.

## Main definitions

* `BordismPresentation.ModularFunctor.strandPlace`: the standard column.

## Main results

* `BordismPresentation.ModularFunctor.IsHandleMap.image_axisPoints_loop`.
* `BordismPresentation.ModularFunctor.IsHandleMap.rod_loop_eq_strand`.
* `BordismPresentation.ModularFunctor.IsHandleMap.rod_turned_eq_strand`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Function Manifold

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- The standard column about the loop, its heights not changed. -/
def strandPlace : ℝ × ℝ × ℝ → ℂ × ℝ :=
  loopCoord ∘ columnShape 0 (1 / 16) (1 / 16) (1 / 2) fun t => t

/-- The standard column on its axis. -/
theorem strandPlace_axis (t : ℝ) : strandPlace (1 / 2, 1 / 2, t) = ((0 : ℂ), t) := by
  simp [strandPlace, loopCoord_apply, columnShape]

/-- Points of the axis with their heights changed by an increasing function. -/
theorem image_reparam_axisPoints {C : Type u} (x : C × Bool) {η : ℝ → ℝ} {T : Set ℝ}
    (hη : ∀ t ∈ T, ∃ d > (0 : ℝ), HasDerivAt η d t) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
        ((fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, η p.2.2)) z.1,
          fderiv ℝ (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, η p.2.2)) z.1 z.2.1,
          fderiv ℝ (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, η p.2.2)) z.1 z.2.2.1, z.2.2.2)) ''
      axisPoints x T = axisPoints x (η '' T) := by
  have hd : ∀ t ∈ T, ∃ d > (0 : ℝ), ∀ v : ℝ × ℝ × ℝ,
      fderiv ℝ (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, η p.2.2)) (1 / 2, 1 / 2, t) v =
        (v.1, v.2.1, d * v.2.2) := by
    intro t ht
    obtain ⟨d, hd0, hd⟩ := hη t ht
    let P : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    let Q : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let R : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have h : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, η p.2.2)) _
        ((1 / 2, 1 / 2, t) : ℝ × ℝ × ℝ) :=
      P.hasFDerivAt.prodMk (Q.hasFDerivAt.prodMk (hd.comp_hasFDerivAt _ R.hasFDerivAt))
    refine ⟨d, hd0, fun v => ?_⟩
    rw [h.fderiv]
    simp [P, Q, R]
  ext z
  constructor
  · rintro ⟨_, ⟨t, ht, α, hα, β, hβ, γ, rfl⟩, rfl⟩
    obtain ⟨d, hd0, hd'⟩ := hd t ht
    refine ⟨η t, ⟨t, ht, rfl⟩, d * α, by positivity, β, hβ, d * γ, ?_⟩
    simp only [hd']
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · simp [mul_assoc]
    · simp
  · rintro ⟨_, ⟨t, ht, rfl⟩, α, hα, β, hβ, γ, rfl⟩
    obtain ⟨d, hd0, hd'⟩ := hd t ht
    refine ⟨_, ⟨t, ht, α / d, div_pos hα hd0, β, hβ, γ / d, rfl⟩, ?_⟩
    simp only [hd']
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · simp [← mul_assoc, mul_div_cancel₀ _ hd0.ne']
    · simp [mul_div_cancel₀ _ hd0.ne']

variable {C : Type u} {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T}
  {X : SmoothModel S} {Y : SmoothModel T} {B : BordismB X.surface Y.surface}
  {Z : BordismB Y.surface Y.surface}
  {j₁ : (BordismB.reverse B).carrier → Z.carrier} {j₂ : B.carrier → Z.carrier}
  {q : X.surface.carrier × ℝ → B.carrier}
  (hg : IsGluing (BordismB.reverse B) B Z j₁ j₂) (hq : IsHandleMap G X Y B q (1 / 4))

include hg hq

/-- The standard column is differentiable on its axis. -/
theorem IsHandleMap.mdifferentiableAt_strandPlace (t : ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ strandPlace)
      (1 / 2, 1 / 2, t) := by
  have h : ContDiff ℝ ∞ strandPlace :=
    (tubeDiffeo (0, 0) 0 (one_ne_zero : (1 : ℝ) ≠ 0)
      (one_ne_zero : (1 : ℝ) ≠ 0)).contMDiff_toFun.contDiff.comp
      ((contDiff_const.mul (contDiff_fst.sub contDiff_const)).prodMk
        (((contDiff_const.mul (contDiff_snd.fst.sub contDiff_const)).add contDiff_const).prodMk
          contDiff_snd.snd))
  refine MDifferentiableAt.comp (I' := 𝓘(ℝ, ℂ × ℝ)) (1 / 2, 1 / 2, t) ?_
    (h.differentiable (by simp) _).mdifferentiableAt
  rw [strandPlace_axis]
  exact hq.mdifferentiableAt_loopLine hg (w := 0) (by norm_num) t

/-- **The axis of a column about the loop is a strand over its heights.** -/
theorem IsHandleMap.image_axisPoints_loop {η : ℝ → ℝ} {I : Set ℝ} (hη' : Differentiable ℝ η)
    (hη : ∀ t ∈ I, ∃ d > (0 : ℝ), HasDerivAt η d t) (x : C × Bool) :
    pushPoint (loopLine X a b q j₁ j₂ ∘ loopCoord ∘ columnShape 0 (1 / 16) (1 / 16) (1 / 2) η) ''
        axisPoints x I =
      pushPoint (loopLine X a b q j₁ j₂ ∘ strandPlace) '' axisPoints x (η '' I) := by
  rw [← image_reparam_axisPoints x hη, image_image]
  refine image_congr fun z hz => ?_
  obtain ⟨t, -, α, -, β, -, γ, rfl⟩ := hz
  exact pushPoint_comp (φ := loopLine X a b q j₁ j₂ ∘ strandPlace)
    (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, η p.2.2)) _
    (hq.mdifferentiableAt_strandPlace hg (η t))
    (differentiable_fst.prodMk (differentiable_snd.fst.prodMk
      (hη'.comp differentiable_snd.snd)) _)

/-- A rod on the loop is a strand which runs upwards. -/
theorem IsHandleMap.rod_loop_eq_strand (I : Set ℝ) (V : C) :
    rod (loopLine X a b q j₁ j₂) I V =
      pushPoint (loopLine X a b q j₁ j₂ ∘ strandPlace) '' axisPoints (V, true) I := by
  refine Eq.symm ((image_axisPoints_place (Γ := loopLine X a b q j₁ j₂) (w := 0) (by norm_num)
    (η := fun t => t) (fun t _ => ⟨1, one_pos, hasDerivAt_id' t⟩)
    (fun t _ => hq.mdifferentiableAt_loopLine hg (by norm_num) _) V).trans ?_)
  simp

/-- **A rod in coordinates turned over is a strand which runs downwards.** -/
theorem IsHandleMap.rod_turned_eq_strand (c : ℝ) (I : Set ℝ) (V : C) :
    rod (fun p => loopLine X a b q j₁ j₂ (seamReflection p.1, c - p.2)) I V =
      pushPoint (loopLine X a b q j₁ j₂ ∘ strandPlace) ''
        axisPoints (V, false) ((fun t => c - t) '' I) := by
  set Γ : ℂ × ℝ → Z.carrier := fun p => loopLine X a b q j₁ j₂ (seamReflection p.1, c - p.2)
  set R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1, 1 - p.2.1, c - p.2.2)
  have hR : ∀ p v, fderiv ℝ R p v = (v.1, -v.2.1, -v.2.2) := fun p v => by
    let P : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    let Q : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let U : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have h : HasFDerivAt R _ p :=
      P.hasFDerivAt.prodMk ((Q.hasFDerivAt.const_sub 1).prodMk (U.hasFDerivAt.const_sub c))
    rw [h.fderiv]
    simp [P, Q, U]
  have hRd : Differentiable ℝ R := differentiable_fst.prodMk
    ((differentiable_snd.fst.const_sub 1).prodMk (differentiable_snd.snd.const_sub c))
  have hΓ : ∀ t : ℝ, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) Γ ((0 : ℂ), t) := fun t => by
    refine MDifferentiableAt.comp (I' := 𝓘(ℝ, ℂ × ℝ)) (g := loopLine X a b q j₁ j₂)
      (f := fun p : ℂ × ℝ => (seamReflection p.1, c - p.2)) ((0 : ℂ), t) ?_ ?_
    · simpa [seamReflection] using hq.mdifferentiableAt_loopLine hg (w := 0) (by norm_num) (c - t)
    · exact (((Complex.conjCLE.toContinuousLinearMap.differentiable.comp
        differentiable_fst).neg).prodMk (differentiable_snd.const_sub c) _).mdifferentiableAt
  have hcomp : Γ ∘ loopCoord ∘ columnShape 0 (1 / 16) (1 / 16) (1 / 2) (fun t => t) =
      (loopLine X a b q j₁ j₂ ∘ strandPlace) ∘ R := funext fun p => by
    refine congrArg (loopLine X a b q j₁ j₂) (Prod.ext ?_ ?_)
    · simp only [comp_apply, strandPlace, loopCoord_apply, columnShape, R, seamReflection]
      apply Complex.ext <;> simp
      ring
    · simp [strandPlace, loopCoord_apply, columnShape, R]
  have h := image_axisPoints_place (Γ := Γ) (w := 0) (sx := 1 / 16) (sy := 1 / 16) (by norm_num)
    (η := fun t => t) (T := I) (fun t _ => ⟨1, one_pos, hasDerivAt_id' t⟩)
    (fun t _ => by simpa using hΓ t) V
  simp only [hcomp, image_id', Complex.ofReal_zero, add_zero] at h
  rw [← h]
  have hR' : ∀ t : ℝ, R (1 / 2, 1 / 2, t) = (1 / 2, 1 / 2, c - t) := fun t => by
    simp [R]; norm_num
  have key : ∀ t α β γ : ℝ,
      pushPoint ((loopLine X a b q j₁ j₂ ∘ strandPlace) ∘ R)
          (((1 / 2, 1 / 2, t), (0, 0, α * outward true), (β, 0, γ), V) :
            (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) =
        pushPoint (loopLine X a b q j₁ j₂ ∘ strandPlace)
          ((1 / 2, 1 / 2, c - t), (0, 0, α * outward false), (β, 0, -γ), V) := fun t α β γ => by
    rw [pushPoint_comp _ ((hR' t).symm ▸ hq.mdifferentiableAt_strandPlace hg (c - t)) (hRd _),
      hR', hR, hR]
    simp [outward]
  ext z
  constructor
  · rintro ⟨_, ⟨t, ht, α, hα, β, hβ, γ, rfl⟩, rfl⟩
    exact ⟨_, ⟨c - t, ⟨t, ht, rfl⟩, α, hα, β, hβ, -γ, rfl⟩, (key t α β γ).symm⟩
  · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, α, hα, β, hβ, γ, rfl⟩, rfl⟩
    refine ⟨_, ⟨t, ht, α, hα, β, hβ, -γ, rfl⟩, ?_⟩
    exact (key t α β (-γ)).trans (by rw [neg_neg])

end BordismPresentation.ModularFunctor

end
