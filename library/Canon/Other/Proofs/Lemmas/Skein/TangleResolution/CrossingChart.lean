import Canon.Other.Proofs.Lemmas.Skein.Homotopy.ChartBox
import Canon.Other.Proofs.Lemmas.Skein.StatedClosed.Columns
import Canon.Other.Proofs.Lemmas.Skein.Torus.Squash
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Plane charts along two crossing curves

Two curves of an oriented surface that cross transversally at an interior point become, in a
suitable positive plane chart around that point, the two axes, each run through at one constant
speed.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- Bringing the plane into a small square, keeping the square of half side three up to scale. -/
def squashPlane (δ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[δ * (3 * Torus.squash (w 0 / 3)), δ * (3 * Torus.squash (w 1 / 3))]

lemma squashPlane_apply (δ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    squashPlane δ w i = δ * (3 * Torus.squash (w i / 3)) := by
  fin_cases i <;> rfl

/-- The squash keeps small vectors up to scale. -/
lemma squashPlane_eq {δ : ℝ} {w : EuclideanSpace ℝ (Fin 2)} (h : ∀ i, |w i| ≤ 3) :
    squashPlane δ w = δ • w := by
  ext i
  rw [squashPlane_apply, Torus.squash_eq_self (by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith [h i])]
  simp only [PiLp.smul_apply, smul_eq_mul]; ring

/-- Squashed vectors are short. -/
lemma norm_squashPlane_le {δ : ℝ} (hδ : 0 < δ) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖squashPlane δ w‖ ≤ 18 * δ := by
  have h : ∀ i, |squashPlane δ w i| ≤ 9 * δ := fun i => by
    rw [squashPlane_apply, abs_mul, abs_of_pos hδ, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    nlinarith [Torus.squash_abs_lt (w i / 3)]
  have h2 : ‖squashPlane δ w‖ ^ 2 ≤ (18 * δ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [h 0, h 1, abs_nonneg (squashPlane δ w 0), abs_nonneg (squashPlane δ w 1)]
  exact (sq_le_sq₀ (norm_nonneg _) (by linarith)).1 h2

/-- The squash is smooth. -/
lemma contDiff_squashPlane (δ : ℝ) : ContDiff ℝ ∞ (squashPlane δ) := by
  refine contDiff_euclidean.2 fun i => ?_
  simp only [squashPlane_apply]
  exact contDiff_const.mul (contDiff_const.mul (Torus.contDiff_squash.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.div_const 3)))

/-- The squash is injective. -/
lemma squashPlane_injective {δ : ℝ} (hδ : δ ≠ 0) : Injective (squashPlane δ) := fun v w h => by
  ext i
  have e := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u i) h
  simp only [squashPlane_apply] at e
  have := Torus.squash_injective (mul_left_cancel₀ three_ne_zero (mul_left_cancel₀ hδ e))
  linarith

/-- The squash has bijective derivative. -/
lemma bijective_fderiv_squashPlane {δ : ℝ} (hδ : δ ≠ 0) (w : EuclideanSpace ℝ (Fin 2)) :
    Bijective (fderiv ℝ (squashPlane δ) w) := by
  have hd : ∀ i, HasFDerivAt (fun v => squashPlane δ v i)
      ((δ * deriv Torus.squash (w i / 3)) • EuclideanSpace.proj (𝕜 := ℝ) i) w := fun i => by
    simp only [squashPlane_apply]
    have h1 : HasDerivAt (fun x : ℝ => δ * (3 * Torus.squash (x / 3)))
        (δ * deriv Torus.squash (w i / 3)) (w i) := by
      have := (((Torus.contDiff_squash.differentiable (by simp) (w i / 3)).hasDerivAt.comp (w i)
        ((hasDerivAt_id (w i)).div_const 3)).const_mul 3).const_mul δ
      exact this.congr_deriv (by ring)
    exact h1.comp_hasFDerivAt (f := fun v : EuclideanSpace ℝ (Fin 2) => v i) w
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hi : Injective (fderiv ℝ (squashPlane δ) w) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    ext i
    have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp w
      ((contDiff_squashPlane δ).differentiable (by simp) w).hasFDerivAt).unique (hd i)
    have := DFunLike.congr_fun h2 v
    simp [hv, hδ, (Torus.deriv_squash_pos (w i / 3)).ne'] at this
    simpa using this
  exact ⟨hi, LinearMap.surjective_of_injective
    (f := (fderiv ℝ (squashPlane δ) w).toLinearMap) hi⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F} {x : F} {γ₁ γ₂ : ℝ → F}

/-- Two curves crossing transversally at an interior point are the axes of a positive plane chart
in any neighbourhood of it: the first is run at speed `δ`, the second at `δ` or `-δ`. For short
times the curves meet the middle square of the chart on its axes only. -/
theorem exists_crossingChart (hx : (𝓡∂ 2).IsInteriorPoint x) (h₁ : γ₁ 0 = x) (h₂ : γ₂ 0 = x)
    (hs₁ : ∀ᶠ t in 𝓝 0, ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ γ₁ t)
    (hs₂ : ∀ᶠ t in 𝓝 0, ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ γ₂ t)
    (hind : LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2))
      ![curveVelocity (𝓡∂ 2) γ₁ 0, curveVelocity (𝓡∂ 2) γ₂ 0]) :
    ∃ η > (0 : ℝ), ∀ N ∈ 𝓝 x, ∀ η' > (0 : ℝ),
      ∃ (ψ : EuclideanSpace ℝ (Fin 2) → F) (δ σ : ℝ), IsPositivePlaneChart o ψ ∧ range ψ ⊆ N ∧
        0 < δ ∧ δ < η' ∧ (σ = 1 ∨ σ = -1) ∧
        (∀ a : ℝ, |a| ≤ 3 → ψ !₂[a, 0] = γ₁ (δ * a) ∧ ψ !₂[0, a] = γ₂ (σ * δ * a)) ∧
        ∀ w : EuclideanSpace ℝ (Fin 2), (∀ i, |w i| ≤ 3) → ∀ t : ℝ, |t| < η →
          (ψ w = γ₁ t → w 1 = 0 ∧ t = δ * w 0) ∧
            (ψ w = γ₂ t → w 0 = 0 ∧ t = σ * δ * w 1) := by
  set e := extChartAt (𝓡∂ 2) x with he
  have hsrc : x ∈ e.source := mem_extChartAt_source x
  set z := e x
  set P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w => e (γ₁ (w 0)) + e (γ₂ (w 1)) - z with hP
  have hP0 : P 0 = z := by simp [P, z, h₁, h₂]
  have hX : ∀ γ : ℝ → F, γ 0 = x → (∀ᶠ t in 𝓝 0, ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ γ t) →
      ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ (e ∘ γ) t := fun γ hγ hs => by
    filter_upwards [hs, (hs.self_of_nhds.continuousAt.tendsto.eventually
      ((isOpen_extChartAt_source x).mem_nhds (by rw [hγ]; exact hsrc)))] with t ht ht'
    exact contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_extChartAt' (by rwa [← extChartAt_source (𝓡∂ 2)])).comp t ht)
  have hc : ∀ i : Fin 2, Tendsto (fun w : EuclideanSpace ℝ (Fin 2) => w i) (𝓝 0) (𝓝 0) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto' 0 0 (map_zero _)
  have hsm : ∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ P w := by
    filter_upwards [(hc 0).eventually (hX γ₁ h₁ hs₁), (hc 1).eventually (hX γ₂ h₂ hs₂)] with w a b
    exact ((a.comp w (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt).add
      (b.comp w (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt)).sub
      contDiffAt_const
  have hbij : Bijective (fderiv ℝ P 0) := by
    have hd : ∀ γ : ℝ → F, γ 0 = x → (∀ᶠ t in 𝓝 0, ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ γ t) →
        HasDerivAt (e ∘ γ) (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e x
          (curveVelocity (𝓡∂ 2) γ 0) : EuclideanSpace ℝ (Fin 2)) 0 := fun γ hγ hs => by
      have h := mfderiv_extChartAt_curveVelocity (x := x) (γ := γ) (t := 0)
        (hs.self_of_nhds.mdifferentiableAt (by simp)) (by rw [hγ]; exact hsrc)
      rw [hγ] at h
      rw [h]
      exact ((hX γ hγ hs).self_of_nhds.differentiableAt (by simp)).hasDerivAt
    have hli := (linearIndependent_extChartAt_pair_iff (x := x) hsrc
      (curveVelocity (𝓡∂ 2) γ₁ 0 : TangentSpace (𝓡∂ 2) x)
      (curveVelocity (𝓡∂ 2) γ₂ 0 : TangentSpace (𝓡∂ 2) x)).2 hind
    set v₁ : EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e x
      (curveVelocity (𝓡∂ 2) γ₁ 0)
    set v₂ : EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e x
      (curveVelocity (𝓡∂ 2) γ₂ 0)
    have hder : HasFDerivAt P
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight v₁ +
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight v₂) 0 := by
      have a := HasFDerivAt.comp (g := e ∘ γ₁) (0 : EuclideanSpace ℝ (Fin 2))
        (f := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
        (by rw [map_zero]; exact (hd γ₁ h₁ hs₁).hasFDerivAt)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
      have b := HasFDerivAt.comp (g := e ∘ γ₂) (0 : EuclideanSpace ℝ (Fin 2))
        (f := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
        (by rw [map_zero]; exact (hd γ₂ h₂ hs₂).hasFDerivAt)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
      refine ((a.add b).sub_const z).congr_fderiv ?_
      ext v
      simp [v₁, v₂]
      rfl
    have hi : Injective (fderiv ℝ P 0) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      rw [hder.fderiv] at hv
      obtain ⟨a, b⟩ := LinearIndependent.pair_iff.1 hli (v 0) (v 1) (by simpa using hv)
      ext i; fin_cases i <;> simp_all
    exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ P 0).toLinearMap) hi⟩
  obtain ⟨U, hU, hUinj⟩ := exists_injOn_of_bijective_fderiv hsm.self_of_nhds hbij
  have hbij' : ∀ᶠ w in 𝓝 0, Bijective (fderiv ℝ P w) := by
    have hcont : ContinuousAt (fderiv ℝ P) 0 :=
      (hsm.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt
    let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (LinearEquiv.ofBijective (fderiv ℝ P 0).toLinearMap hbij).toContinuousLinearEquiv
    have hopen := ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))
      (F := EuclideanSpace ℝ (Fin 2))
    filter_upwards [hcont.eventually_mem (hopen.mem_nhds ⟨L, by ext v; rfl⟩)] with w ⟨L', hL'⟩
    rw [← hL']; exact L'.bijective
  have hnear : ∀ (i : Fin 2) (γ : ℝ → F), γ 0 = x →
      (∀ᶠ t in 𝓝 0, ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ γ t) →
      ∀ᶠ w : EuclideanSpace ℝ (Fin 2) in 𝓝 0, γ (w i) ∈ e.source := fun i γ hγ hs =>
    (hc i).eventually (hs.self_of_nhds.continuousAt.tendsto.eventually
      ((isOpen_extChartAt_source x).mem_nhds (by rw [hγ]; exact hsrc)))
  obtain ⟨η, hη, hshort⟩ := Metric.eventually_nhds_iff.1
    ((show ∀ᶠ w in 𝓝 0, w ∈ U from hU).and ((hnear 0 γ₁ h₁ hs₁).and (hnear 1 γ₂ h₂ hs₂)) :
      ∀ᶠ w in 𝓝 0, w ∈ U ∧ γ₁ (w 0) ∈ e.source ∧ γ₂ (w 1) ∈ e.source)
  refine ⟨η, hη, fun N hN η' hη' => ?_⟩
  have hgood : ∀ᶠ w in 𝓝 0, w ∈ U ∧ ContDiffAt ℝ ∞ P w ∧ Bijective (fderiv ℝ P w) ∧
      P w ∈ interior e.target ∧ e.symm (P w) ∈ N := by
    have hint : interior e.target ∈ 𝓝 z := by
      refine interior_mem_nhds.2 ?_
      rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hx)]
      exact extChartAt_target_mem_nhdsWithin x
    have hN' : e.symm ⁻¹' N ∩ interior e.target ∈ 𝓝 z := inter_mem
      (((contMDiffOn_extChartAt_symm (n := ∞) x).continuousOn.continuousAt
        (mem_of_superset hint interior_subset)).preimage_mem_nhds
        (by rw [extChartAt_to_inv]; exact hN)) hint
    filter_upwards [hU, hsm, hbij', hsm.self_of_nhds.continuousAt.preimage_mem_nhds
      (by rw [hP0]; exact hN')] with w a b c d using ⟨a, b, c, d.2, d.1⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hgood.and ((hnear 0 γ₁ h₁ hs₁).and (hnear 1 γ₂ h₂ hs₂)))
  obtain ⟨δ, hδ, hδη, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < η' ∧ 18 * δ < ε :=
    ⟨min η' (ε / 18) / 2, by positivity, by linarith [min_le_left η' (ε / 18)],
      by linarith [min_le_right η' (ε / 18)]⟩
  have hin : ∀ w, dist (squashPlane δ w) 0 < ε := fun w => by
    rw [dist_zero_right]; linarith [norm_squashPlane_le hδ w]
  set f := P ∘ squashPlane δ with hf
  have hfs : ∀ w, ContDiffAt ℝ ∞ f w := fun w =>
    (hball (hin w)).1.2.1.comp w (contDiff_squashPlane δ).contDiffAt
  have hft : ∀ w, f w ∈ interior e.target := fun w => (hball (hin w)).1.2.2.2.1
  set ψ := e.symm ∘ f with hψ
  have hs : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ ψ := fun w => contMDiffAt_symm_comp (hfs w) (hft w)
  have hinj : Injective ψ := fun v w h => by
    refine squashPlane_injective hδ.ne' (hUinj (hball (hin v)).1.1 (hball (hin w)).1.1 ?_)
    have := congrArg e h
    rwa [hψ, comp_apply, comp_apply, e.right_inv (interior_subset (hft v)),
      e.right_inv (interior_subset (hft w))] at this
  have hb : ∀ w, Bijective (differential (𝓡 2) (𝓡∂ 2) ψ w) := fun w => by
    refine bijective_mfderiv_symm_comp (hfs w) (hft w) ?_
    rw [hf, fderiv_comp w ((hball (hin w)).1.2.1.differentiableAt (by simp))
      ((contDiff_squashPlane δ).differentiable (by simp) w)]
    exact (hball (hin w)).1.2.2.1.comp (bijective_fderiv_squashPlane hδ.ne' w)
  have haxes : ∀ a : ℝ, |a| ≤ 3 → ψ !₂[a, 0] = γ₁ (δ * a) ∧ ψ !₂[0, a] = γ₂ (δ * a) := by
    intro a ha
    have e1 : squashPlane δ !₂[a, 0] = !₂[δ * a, 0] := by
      rw [squashPlane_eq (fun i => by fin_cases i <;> simp [ha])]
      ext i; fin_cases i <;> simp
    have e2 : squashPlane δ !₂[0, a] = !₂[0, δ * a] := by
      rw [squashPlane_eq (fun i => by fin_cases i <;> simp [ha])]
      ext i; fin_cases i <;> simp
    have m1 := (hball (e1 ▸ hin !₂[a, 0])).2.1
    have m2 := (hball (e2 ▸ hin !₂[0, a])).2.2
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at m1 m2
    constructor
    · show e.symm (P (squashPlane δ !₂[a, 0])) = _
      rw [e1]
      simp [P, h₂, z]
      exact e.left_inv m1
    · show e.symm (P (squashPlane δ !₂[0, a])) = _
      rw [e2]
      simp [P, h₁, z]
      exact e.left_inv m2
  have honly : ∀ w : EuclideanSpace ℝ (Fin 2), (∀ i, |w i| ≤ 3) → ∀ t : ℝ, |t| < η →
      (ψ w = γ₁ t → w 1 = 0 ∧ t = δ * w 0) ∧ (ψ w = γ₂ t → w 0 = 0 ∧ t = δ * w 1) := by
    intro w hw t ht
    have key : ∀ v, dist v 0 < η → e (ψ w) = P v → squashPlane δ w = v := fun v hv h => by
      rw [hψ, comp_apply, e.right_inv (interior_subset (hft w))] at h
      exact hUinj (hball (hin w)).1.1 (hshort hv).1 h
    have d : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := fun v => by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    constructor <;> intro h
    · have hv : dist !₂[t, 0] (0 : EuclideanSpace ℝ (Fin 2)) < η := by
        rw [dist_zero_right]
        refine lt_of_le_of_lt (le_of_eq ?_) ht
        rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg t), d]; simp
      have := key _ hv (by rw [h]; simp [P, h₂, z])
      rw [squashPlane_eq hw] at this
      have e0 := congrArg (· 0) this
      have e1 := congrArg (· 1) this
      simp [hδ.ne'] at e0 e1
      exact ⟨e1, e0.symm⟩
    · have hv : dist !₂[0, t] (0 : EuclideanSpace ℝ (Fin 2)) < η := by
        rw [dist_zero_right]
        refine lt_of_le_of_lt (le_of_eq ?_) ht
        rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg t), d]; simp
      have := key _ hv (by rw [h]; simp [P, h₁, z])
      rw [squashPlane_eq hw] at this
      have e0 := congrArg (· 0) this
      have e1 := congrArg (· 1) this
      simp [hδ.ne'] at e0 e1
      exact ⟨e0, e1.symm⟩
  have hrange : range ψ ⊆ N := range_subset_iff.2 fun w => (hball (hin w)).1.2.2.2.2
  have hconn : ∀ o', PreservesOrientationAt (standardOrientation 2) o' ψ 0 →
      IsOrientationPreserving (standardOrientation 2) o' ψ := fun o' h v =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => (hs y).of_le (by simp)) (fun y _ => hb y) (mem_univ 0) h (mem_univ v)
  rcases preservesOrientationAt_or_neg (o := standardOrientation 2) (o' := o) (hb 0) with h | h
  · exact ⟨ψ, δ, 1, StatedClosed.isPositivePlaneChart_of_isOrientationPreserving hs hinj
      (hconn o h), hrange, hδ, hδη, .inl rfl, fun a ha => by simpa using haxes a ha,
      fun w hw t ht => by simpa using honly w hw t ht⟩
  · refine ⟨ψ ∘ StatedClosed.reflection, δ, -1,
      StatedClosed.isPositivePlaneChart_of_isOrientationPreserving
        (hs.comp StatedClosed.reflection.contDiff.contMDiff)
        (hinj.comp StatedClosed.reflection.injective) fun v => ?_,
      (range_comp_subset_range _ _).trans hrange, hδ, hδη, .inr rfl, fun a ha => ?_,
      fun w hw t ht => ?_⟩
    · exact PreservesOrientationAt.comp (preservesOrientationAt_neg_left_iff.2 (hconn _ h _))
        (StatedClosed.preservesOrientationAt_reflection v) (hs.mdifferentiableAt (by simp))
        (StatedClosed.reflection.contDiff.contMDiff.mdifferentiable
          (by simp : (∞ : ℕ∞ω) ≠ 0) v)
    · have r1 : StatedClosed.reflection !₂[a, 0] = !₂[a, 0] := by
        ext i; fin_cases i <;> simp [StatedClosed.reflection]
      have r2 : StatedClosed.reflection !₂[0, a] = !₂[0, -a] := by
        ext i; fin_cases i <;> simp [StatedClosed.reflection]
      refine ⟨(congrArg ψ r1).trans (haxes a ha).1,
        (congrArg ψ r2).trans ((haxes (-a) (by rwa [abs_neg])).2.trans ?_)⟩
      congr 1; ring
    · have hr : StatedClosed.reflection w 0 = w 0 ∧ StatedClosed.reflection w 1 = -w 1 := by
        simp [StatedClosed.reflection]
      have := honly (StatedClosed.reflection w)
        (fun i => by fin_cases i <;> simp [hr.1, hr.2, hw]) t ht
      rw [hr.1, hr.2, neg_eq_zero] at this
      exact ⟨this.1, fun h => ⟨(this.2 h).1, (this.2 h).2.trans (by ring)⟩⟩

end Canon.Skein

end
