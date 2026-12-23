/-
A projected link in the position of the edges of the bands, at period 2π.
-/
import Canon.Bridge.Proofs.Knot.SeifertCircleSurface

/-!
# The link of Seifert's algorithm at period `2π`

A link with a plane diagram, and a frame of the projection of its form of period one, give a link
with the same plane diagram and parameters at the heights of the edges of the bands: zero away from
the crossings, negative at them.  It is isotopic to the link with the numbering and the
parametrisations kept, and its form of period one is the link of the frame.

## Main results

* `StandardForms.AlexanderBreadth.exists_bottomPlaneLink`: the link and its properties.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Real

namespace StandardForms.AlexanderBreadth

open Diagram

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {D : PlaneDiagram n}
  {C : Canon.LinkDiagram}

/-- The parameter of period `2π`, read in period one and reduced to `[0, 1)`, gives the point of
the same circle. -/
theorem apply_fract (i : Fin n) (s : ℝ) :
    D i (2 * π * Int.fract (s / (2 * π))) = D i s ∧
      L i (2 * π * Int.fract (s / (2 * π))) = L i s := by
  obtain ⟨-, k, hk⟩ := sameParam_fract i s
  have he : 2 * π * Int.fract (s / (2 * π)) = s + k * (2 * π) := by linarith
  rw [he]
  exact ⟨(D.periodic i).int_mul k s, (L.periodic i).int_mul k s⟩

/-- At a crossing the higher branch of the link has the higher edge. -/
theorem bottomHeight_lt_of_lt (hD : D.IsProjectionOf L)
    (F : Canon.LinkDiagram.ProjectionFrame C L.toPeriodOne) {i j : Fin n} {s t : ℝ}
    (h : D i s = D j t) (hlt : L i s 2 < L j t 2) :
    F.bottomHeight i (s / (2 * π)) < F.bottomHeight j (t / (2 * π)) := by
  have hfr : ∀ (i : Fin n) (s : ℝ),
      F.bottomHeight i (Int.fract (s / (2 * π))) = F.bottomHeight i (s / (2 * π)) := fun i s => by
    rw [Int.fract]
    simpa using (F.periodic_bottomHeight i).sub_int_mul_eq (x := s / (2 * π)) ⌊s / (2 * π)⌋
  rw [← hfr i s, ← hfr j t]
  refine F.bottomHeight_lt (p := (i, Int.fract (s / (2 * π))))
    (q := (j, Int.fract (t / (2 * π)))) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ((shadow_eq_shadow_iff hD).2 ?_) ?_
  · exact (apply_fract (L := L) i s).1.trans (h.trans (apply_fract (L := L) j t).1.symm)
  · show L.toPeriodOne.curve i _ 2 < L.toPeriodOne.curve j _ 2
    rw [Knot.Link.toPeriodOne_curve, Knot.Link.toPeriodOne_curve, (apply_fract (D := D) i s).2,
      (apply_fract (D := D) j t).2]
    exact hlt

/-- **The link at the heights of the edges.**  It has the same plane diagram, is isotopic to the
given link, and is the link of the frame after passing to period one. -/
theorem exists_bottomPlaneLink (hD : D.IsProjectionOf L)
    (F : Canon.LinkDiagram.ProjectionFrame C L.toPeriodOne) :
    ∃ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L₀ ∧ D.IsProjectionOf L₀ ∧ L₀.toPeriodOne = F.bottomLink ∧
        ∀ i t, L₀ i t = !₂[L i t 0, L i t 1, F.bottomHeight i (t / (2 * π))] := by
  set h : Fin n → ℝ → ℝ := fun i t => F.bottomHeight i (t / (2 * π))
  set σ := Real.smoothTransition
  set z : ℝ → Fin n → ℝ → ℝ := fun u i t => (1 - σ u) * L i t 2 + σ u * h i t with hz
  set γ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun u i t => !₂[L i t 0, L i t 1, z u i t] with hγ
  have hh : ∀ i, ContDiff ℝ ∞ (h i) := fun i =>
    (F.contDiff_bottomHeight i).comp (contDiff_id.div_const _)
  have hco : ∀ i (j : Fin 3), ContDiff ℝ ∞ fun t => L i t j := fun i j =>
    contDiff_euclidean.1 (L.contDiff i) j
  have hjoint : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 i p.2 := fun i => by
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    · simpa [hγ, Function.comp_def] using (hco i 0).comp (contDiff_snd (E := ℝ) (F := ℝ))
    · simpa [hγ, Function.comp_def] using (hco i 1).comp (contDiff_snd (E := ℝ) (F := ℝ))
    · simpa [hγ, hz] using
        ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
          ((hco i 2).comp contDiff_snd)).add
          ((Real.smoothTransition.contDiff.comp contDiff_fst).mul ((hh i).comp contDiff_snd))
  have hper : ∀ u i, Function.Periodic (γ u i) (2 * π) := fun u i t => by
    have h1 : h i (t + 2 * π) = h i t := by
      simp only [h, add_div, div_self (by positivity : (2 * π) ≠ 0)]
      exact F.periodic_bottomHeight i _
    simp only [hγ, hz, L.periodic i t, h1]
  have hproj : ∀ u i t, vertProj (γ u i t) = D i t := fun u i t => by
    rw [hD.1 i t]
    simp [hγ, vertProj]
  have hsmooth : ∀ u i, ContDiff ℝ ∞ (γ u i) := fun u i =>
    (hjoint i).comp (contDiff_const.prodMk contDiff_id)
  have hderiv : ∀ u i t, deriv (γ u i) t ≠ 0 := fun u i t h0 => by
    refine D.deriv_ne_zero i t ?_
    have h1 := vertProjL.hasFDerivAt.comp_hasDerivAt t
      (((hsmooth u i).differentiable (by simp) t).hasDerivAt)
    rw [h0, map_zero] at h1
    have h2 : (⇑vertProjL ∘ γ u i) = D i := funext fun t => hproj u i t
    exact (h2 ▸ h1).deriv
  have hord : ∀ u i j s t, D i s = D j t → L i s 2 < L j t 2 → z u i s < z u j t := by
    intro u i j s t he hlt
    have hb : h i s < h j t := bottomHeight_lt_of_lt hD F he hlt
    have h0 : 0 ≤ σ u := Real.smoothTransition.nonneg u
    have h1 : σ u ≤ 1 := Real.smoothTransition.le_one u
    simp only [hz]
    rcases h0.eq_or_lt with e | hpos
    · rw [← e]
      linarith
    · nlinarith [mul_pos hpos (sub_pos.2 hb), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hlt.le)]
  have hheight : ∀ u i j s t, D i s = D j t → ¬ SameParam i j s t →
      (D.IsOver i s ↔ z u j t < z u i s) := by
    intro u i j s t he hne
    rw [hD.2 i j s t he hne]
    constructor
    · exact hord u j i t s he.symm
    · intro hlt
      by_contra hle
      rcases (not_lt.1 hle).eq_or_lt with heq | hlt'
      · have : L i s = L j t := by
          ext k
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
            ((hD.1 i s).symm.trans (he.trans (hD.1 j t)))
          have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1)
            ((hD.1 i s).symm.trans (he.trans (hD.1 j t)))
          simp [vertProj] at h0 h1
          fin_cases k
          exacts [h0, h1, heq]
        exact hne (L.injective this)
      · exact absurd (hord u i j s t he hlt') hlt.not_gt
  have hinj : ∀ u i j s t, γ u i s = γ u j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
    intro u i j s t he
    have he' : D i s = D j t := by rw [← hproj u, ← hproj u, he]
    have hz' : z u i s = z u j t := by
      simpa [hγ] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) he
    by_contra hne
    by_cases hov : D.IsOver i s
    · exact ((hheight u i j s t he' hne).1 hov).ne' hz'
    · have hne' : ¬ SameParam j i t s := fun h' => hne h'.symm
      have hov' : D.IsOver j t := by
        by_contra hb
        exact hov ((D.isOver_xor he' hne).2 hb)
      exact ((hheight u j i t s he'.symm hne').1 hov').ne hz'
  let G : ℝ → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n := fun u =>
    Knot.Link.ofContDiff (γ u) (hsmooth u) (hper u) (hderiv u) (hinj u)
  have h0 : G 0 = L := Knot.Link.ext fun i t => by
    ext k
    fin_cases k <;> simp [G, hγ, hz, σ]
  have h1 : ∀ i t, G 1 i t = !₂[L i t 0, L i t 1, F.bottomHeight i (t / (2 * π))] := fun i t => by
    simp [G, hγ, hz, σ, h]
  refine ⟨G 1, ⟨G, fun i => ?_, h0, rfl⟩,
    ⟨fun i t => (hproj 1 i t).symm, fun i j s t he hne => ?_⟩, ?_, h1⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (hjoint i).contMDiff
  · simpa [G, hγ] using hheight 1 i j s t he hne
  · show Canon.Link.mk _ _ _ _ _ _ = F.bottomLink
    unfold Canon.LinkDiagram.ProjectionFrame.bottomLink Canon.Link.withHeight
    congr 1
    funext i t
    show G 1 i (2 * π * t) = _
    rw [h1, mul_div_cancel_left₀ t (by positivity : (2 * π) ≠ 0)]
    rfl

end StandardForms.AlexanderBreadth
