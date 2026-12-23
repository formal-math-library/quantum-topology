/-
Tests for crossing discs of links.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Diagram.PlaneCircles
import Canon.Lemmas.Links2.CrossingDisc
import Canon.Published2.CrossingDisc
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Tests for crossing discs

* A link has a crossing disc at every crossing of its diagram, through both strands.
* A flat disc that the unit circle passes through twice is a crossing disc of the circle.
* A disc that a link meets once, or on its boundary, or only touches, is not a crossing disc.
* A diffeomorphism of space takes crossing discs to crossing discs, so that they need not be flat.
* Together with the boundary of a crossing disc, a crossing circle, the link is again a link, with
  one more component.
-/

namespace Published2.CrossingDiscSanity

open Diagram Metric Set
open scoped Manifold ContDiff

variable {n : ℕ} {D : PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {p : EuclideanSpace ℝ (Fin 2)} {δ : ℂ → EuclideanSpace ℝ (Fin 3)}

/-- A link together with the boundary circle of a crossing disc is a link with one more
component. -/
theorem exists_link (h : IsCrossingDisc L δ) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1),
      (∀ i, L' (Fin.castSucc i) = L i) ∧ range (L' (Fin.last n)) = δ '' sphere 0 1 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := δ ∘ circleMap 0 1
  have hmem (t : ℝ) : circleMap 0 1 t ∈ closedBall (0 : ℂ) 1 :=
    circleMap_mem_closedBall 0 zero_le_one t
  have hinj {s t} (hst : γ s = γ t) : ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    obtain ⟨k, hk⟩ := (circleMap_eq_circleMap_iff 0 one_ne_zero).1 (h.injOn (hmem s) (hmem t) hst)
    have := congrArg Complex.im hk
    simp at this
    exact ⟨k, by linarith⟩
  have hne (t) : deriv γ t ≠ 0 := by
    have h1 : HasDerivAt γ (fderiv ℝ δ (circleMap 0 1 t) (circleMap 0 1 t * Complex.I)) t :=
      (h.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_circleMap 0 1 t)
    rw [h1.deriv, Ne, map_eq_zero_iff _ (h.injective_fderiv _ (hmem t))]
    exact mul_ne_zero (circleMap_ne_center one_ne_zero) Complex.I_ne_zero
  have hLγ (i s t) : L i s ≠ γ t := fun h' =>
    h.notMem_sphere i s ⟨_, circleMap_mem_sphere 0 zero_le_one t, h'.symm⟩
  let δ' : Fin (n + 1) → ℝ → EuclideanSpace ℝ (Fin 3) :=
    Fin.snoc (α := fun _ => ℝ → EuclideanSpace ℝ (Fin 3)) (fun i => L i) γ
  have hδ (i : Fin n) : δ' i.castSucc = L i := Fin.snoc_castSucc (α := fun _ => ℝ → _) _ _ _
  have hδ' : δ' (Fin.last n) = γ := Fin.snoc_last (α := fun _ => ℝ → _) _ _
  have h₁ : ∀ i, ContDiff ℝ ∞ (δ' i) := Fin.lastCases
    (hδ' ▸ h.contDiff.comp (contDiff_circleMap 0 1)) fun i => hδ i ▸ L.contDiff i
  have h₂ : ∀ i, Function.Periodic (δ' i) (2 * Real.pi) := Fin.lastCases
    (hδ' ▸ (periodic_circleMap 0 1).comp δ) fun i => hδ i ▸ L.periodic i
  have h₃ : ∀ i t, deriv (δ' i) t ≠ 0 := Fin.lastCases (hδ' ▸ hne) fun i =>
    hδ i ▸ L.deriv_ne_zero i
  have h₄ : ∀ i j s t, δ' i s = δ' j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    refine Fin.lastCases (Fin.lastCases ?_ fun j => ?_) fun i => Fin.lastCases ?_ fun j => ?_
    · exact hδ' ▸ fun s t h => ⟨rfl, hinj h⟩
    · exact hδ' ▸ hδ j ▸ fun s t h => (hLγ j t s h.symm).elim
    · exact hδ' ▸ hδ i ▸ fun s t h => (hLγ i s t h).elim
    · exact hδ i ▸ hδ j ▸ fun s t h => ⟨congrArg _ (L.injective h).1, (L.injective h).2⟩
  refine ⟨.ofContDiff δ' h₁ h₂ h₃ h₄, hδ, (congrArg range hδ').trans ?_⟩
  rw [range_comp, range_circleMap, abs_one]

/-- At every crossing of its diagram a link has a crossing disc that contains both strands. -/
theorem exists_isCrossingDisc (hD : D.IsProjectionOf L) (hp : p ∈ D.crossings) :
    ∃ δ, IsCrossingDisc L δ ∧ ∀ i t, D i t = p → L i t ∈ δ '' closedBall 0 1 := by
  have hp' := hp
  obtain ⟨i, j, s, t, hs, ht, hne⟩ := hp
  have hdet := planeDet_ne_zero_of_linearIndependent (D.transversal (hs.trans ht.symm) hne)
  have hr : L i s 2 ≠ L j t 2 := fun h0 => hne (L.injective (eq_of_vertProj_eq_of_apply_two_eq
    ((hD.1 i s).symm.trans (hs.trans (ht.symm.trans (hD.1 j t)))) h0))
  have h : ∀ k x, D k x = p → planeDet (deriv (D k) x) (deriv (D i) s + deriv (D j) t) ≠ 0 ∧
      |L k x 2 - (L i s 2 + L j t 2) / 2| < |L i s 2 - L j t 2| := fun k x hx => by
    have hr' := abs_pos.2 (sub_ne_zero.2 hr)
    have h1 : |L i s 2 - (L i s 2 + L j t 2) / 2| = |L i s 2 - L j t 2| / 2 := by
      rw [← abs_two, ← abs_div, abs_two]
      congr 1
      ring
    have h2 : |L j t 2 - (L i s 2 + L j t 2) / 2| = |L i s 2 - L j t 2| / 2 := by
      rw [← abs_two, ← abs_div, abs_two, ← abs_neg]
      congr 1
      ring
    simp only [planeDet, PiLp.add_apply] at hdet ⊢
    rcases D.no_triple (hs.trans ht.symm) (ht.trans hx.symm) with h | h | h
    · exact (hne h).elim
    · rw [← D.deriv_eq_of_sameParam h, ← PlaneDiagram.link_apply_eq_of_sameParam L h, h2]
      exact ⟨fun h0 => hdet (by linarith), half_lt_self hr'⟩
    · rw [← D.deriv_eq_of_sameParam h, ← PlaneDiagram.link_apply_eq_of_sameParam L h, h1]
      exact ⟨fun h0 => hdet (by linarith), half_lt_self hr'⟩
  obtain ⟨ε, hε⟩ := ((eventually_isCrossingDisc_iff hD (abs_pos.2 (sub_ne_zero.2 hr))).2
    ⟨hp', h⟩).exists
  exact ⟨_, hε, fun k x hx => mem_image_vertDisc (abs_pos.2 (sub_ne_zero.2 hr))
    ((hD.1 k x).symm.trans hx) (h k x hx).2.le⟩

/-- The vertical disc through two opposite points of the unit circle is a crossing disc. -/
theorem isCrossingDisc_unknot :
    IsCrossingDisc Knot.unknot (vertDisc !₂[0, 0] !₂[2, 0] 0 1) := by
  have hu : (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h => by
    simpa using congrArg (fun x => x 0) h
  refine ⟨contDiff_vertDisc, (vertDisc_injective hu one_ne_zero).injOn, fun z _ => ?_, ?_, ?_, ?_⟩
  · rw [hasFDerivAt_vertDisc.fderiv]
    exact vertDiscL_injective hu one_ne_zero
  · refine ncard_unknot_inter ?_ ⟨1 / 2, by norm_num, ?_⟩ ⟨-1 / 2, by norm_num, ?_⟩
    · rintro _ ⟨z, -, rfl⟩
      simp [vertDisc, vertDiscL]
    all_goals
      ext k
      fin_cases k <;> norm_num [vertDisc, vertDiscL]
  · rintro i t ⟨z, hz, hzt⟩
    obtain ⟨h1, h2, h3⟩ := unknot_eq_vertDisc hzt.symm
    rw [mem_sphere_zero_iff_norm, ← Complex.abs_re_eq_norm.2 h3, abs_eq zero_le_one] at hz
    rcases Real.sin_eq_zero_iff_cos_eq.1 h2 with h4 | h4 <;> rw [h4] at h1 <;>
      rcases hz with hz | hz <;> norm_num [hz] at h1
  · rintro i t z - hzt ⟨w, hw⟩
    rw [hasFDerivAt_vertDisc.fderiv] at hw
    have h1 := congrArg (fun x => x 1) (hw.trans (Knot.hasDerivAt_unknotCurve t).deriv)
    have h2 := Real.sin_sq_add_cos_sq t
    simp [vertDiscL] at h1
    norm_num [(unknot_eq_vertDisc hzt).2.1, ← h1] at h2

/-- A disc that the unit circle meets in one point is not a crossing disc. -/
theorem not_isCrossingDisc_meridian :
    ¬ IsCrossingDisc Knot.unknot (vertDisc !₂[1, 0] !₂[1, 0] 0 1) := fun h => by
  have h1 : Knot.unknot.carrier ∩ vertDisc !₂[1, 0] !₂[1, 0] 0 1 '' closedBall 0 1 ⊆
      {Knot.unknot 0 0} := by
    rintro _ ⟨hx, z, hz, rfl⟩
    obtain ⟨i, t, ht⟩ := Knot.Link.mem_carrier.1 hx
    obtain ⟨h1, h2, -⟩ := unknot_eq_vertDisc ht
    have h3 := (abs_le.1 ((Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz))).1
    rcases Real.sin_eq_zero_iff_cos_eq.1 h2 with h4 | h4
    · rw [← ht]
      change !₂[Real.cos t, Real.sin t, 0] = !₂[Real.cos 0, Real.sin 0, 0]
      simp [h2, h4]
    · linarith
  have := (ncard_le_ncard h1).trans_eq (ncard_singleton _)
  rw [h.ncard_inter] at this
  omega

/-- A disc whose boundary meets the unit circle is not a crossing disc. -/
theorem not_isCrossingDisc_boundary :
    ¬ IsCrossingDisc Knot.unknot (vertDisc !₂[0, 0] !₂[1, 0] 0 1) := fun h => by
  refine h.notMem_sphere 0 0 ⟨1, by simp, ?_⟩
  ext k
  fin_cases k <;> simp [vertDisc, vertDiscL, Knot.unknot, Knot.unknotCurve]

/-- A disc that is not immersed along its vertical axis is not a crossing disc. -/
theorem not_isCrossingDisc_cubic : ¬ IsCrossingDisc Knot.unknot
    fun z => vertDisc !₂[0, 0] !₂[8, 0] 0 1 ⟨z.re ^ 3, z.im⟩ := fun h => by
  have h1 := (h.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => vertDisc !₂[0, 0] !₂[8, 0] 0 1 ⟨(t : ℂ).re ^ 3, (t : ℂ).im⟩)
      0 0 := by
    refine Knot.hasDerivAt_euclidean_iff.2 fun k => ?_
    fin_cases k
    · simpa [vertDisc, vertDiscL] using (hasDerivAt_pow 3 (0 : ℝ)).mul_const 8
    · simpa [vertDisc, vertDiscL] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [vertDisc, vertDiscL] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have h3 := h1.unique h2
  rw [Complex.ofRealCLM_apply, Complex.ofReal_zero, map_eq_zero_iff _
    (h.injective_fderiv 0 (by simp))] at h3
  simp at h3

/-- A disc that two circles only touch is not a crossing disc. -/
theorem not_isCrossingDisc_tangent :
    ¬ IsCrossingDisc PlaneExample.stackedLink
      (vertDisc !₂[1 / 2, 1] !₂[1, 0] (1 / 2) 1) := fun h => by
  refine h.transverse 0 (Real.pi / 2) ⟨-(1 / 2), -(1 / 2)⟩ ?_ ?_ ⟨-1, ?_⟩
  · rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
      Complex.normSq_mk]
    norm_num
  · ext k
    fin_cases k <;> simp [vertDisc, vertDiscL, PlaneExample.stackedLink, PlaneExample.stackedCurve]
  · rw [hasFDerivAt_vertDisc.fderiv]
    refine Eq.trans ?_ (PlaneExample.hasDerivAt_stackedCurve 0 _).deriv.symm
    ext k
    fin_cases k <;> simp [vertDiscL]

/-- A diffeomorphism of space takes the crossing discs of a link to those of its image. -/
theorem comp_isCrossingDisc (h : IsCrossingDisc L δ)
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (fderiv ℝ f x)) :
    IsCrossingDisc (L.map f hf.contMDiff hinj fun x => by
      rw [mfderiv_eq_fderiv]
      exact hd x) (f ∘ δ) := by
  have hf' (x) := (hf.differentiable (by simp) x).hasFDerivAt
  have hδ (z) : fderiv ℝ (f ∘ δ) z = (fderiv ℝ f (δ z)).comp (fderiv ℝ δ z) :=
    ((hf' _).comp z (h.contDiff.differentiable (by simp) z).hasFDerivAt).fderiv
  refine ⟨hf.comp h.contDiff, hinj.comp_injOn h.injOn, fun z hz => ?_, ?_, fun i t => ?_,
    fun i t z hz hit => ?_⟩
  · rw [hδ]
    exact (hd _).comp (h.injective_fderiv z hz)
  · rw [Knot.Link.carrier_map, image_comp, ← image_inter hinj, ncard_image_of_injective _ hinj,
      h.ncard_inter]
  · rintro ⟨z, hz, hzt⟩
    exact h.notMem_sphere i t ⟨z, hz, hinj hzt⟩
  · have hit' : L i t = δ z := hinj hit
    have h1 : deriv (fun s => f (L i s)) t = fderiv ℝ f (δ z) (deriv (L i) t) := hit' ▸
      ((hf' _).comp_hasDerivAt t ((L.contDiff i).differentiable (by simp) t).hasDerivAt).deriv
    rintro ⟨w, hw⟩
    rw [hδ] at hw
    exact h.transverse i t z hz hit' ⟨w, hd _ (hw.trans h1)⟩

end Published2.CrossingDiscSanity
