import Canon.Other.Proofs.Lemmas.Topology.Plane.SlitPush.Shear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# A zero set across the real axis as a graph

A smooth function of the plane that vanishes at `1` and grows there along the real axis has, in a
box about `1`, the graph of a smooth function of the imaginary part as zero set.

## Main results

* `Canon.SlitPush.exists_graph`
-/

noncomputable section

open Set Filter Topology Metric Function
open scoped ContDiff

namespace Canon.SlitPush

/-- In a box about `1` the function is positive exactly to the right of a graph. -/
theorem exists_graph {H : ℂ → ℝ} {V : Set ℂ} (hV : V ∈ 𝓝 (1 : ℂ)) (hH : ContDiffOn ℝ ∞ H V)
    (h1 : H 1 = 0) (hd : 0 < fderiv ℝ H 1 1) :
    ∃ (g : ℝ → ℝ) (a δ Λ : ℝ), 0 < a ∧ a < 1 ∧ 0 < δ ∧ 0 ≤ Λ ∧ g 0 = 1 ∧
      ContDiffOn ℝ ∞ g (Ioo (-δ) δ) ∧
      (∀ v ∈ Ioo (-δ) δ, |g v - 1| ≤ Λ * |v|) ∧
      ∀ u v : ℝ, |u - 1| < a → |v| < δ → (⟨u, v⟩ : ℂ) ∈ V ∧ 0 < fderiv ℝ H ⟨u, v⟩ 1 ∧
        (0 < H ⟨u, v⟩ ↔ g v < u) ∧ (H ⟨u, v⟩ = 0 ↔ u = g v) := by
  have hH1 : ContDiffAt ℝ ∞ H 1 := hH.contDiffAt hV
  set Ψ : ℂ → ℂ := fun ζ => (H ζ : ℂ) + (ζ.im : ℂ) * Complex.I with hΨ_def
  have hΨs : ∀ ζ, ContDiffAt ℝ ∞ H ζ → ContDiffAt ℝ ∞ Ψ ζ := fun ζ h =>
    (Complex.ofRealCLM.contDiff.contDiffAt.comp ζ h).add
      ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).contDiffAt.mul contDiffAt_const)
  have hΨd : ∀ ζ, ContDiffAt ℝ ∞ H ζ → 0 < fderiv ℝ H ζ 1 →
      ∃ Le : ℂ ≃L[ℝ] ℂ, HasFDerivAt Ψ (Le : ℂ →L[ℝ] ℂ) ζ := by
    intro ζ hζ hpos
    set L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp (fderiv ℝ H ζ) +
      (Complex.I • Complex.ofRealCLM.comp Complex.imCLM)
    have hL : HasFDerivAt Ψ L ζ :=
      (Complex.ofRealCLM.hasFDerivAt.comp ζ (hζ.differentiableAt (by simp)).hasFDerivAt).add
        ((Complex.ofRealCLM.hasFDerivAt.comp ζ Complex.imCLM.hasFDerivAt).mul_const Complex.I)
    have hLi : Injective L := by
      refine (injective_iff_map_eq_zero L).2 fun z hz => ?_
      have him : z.im = 0 := by simpa [L] using congrArg Complex.im hz
      have hre : fderiv ℝ H ζ z = 0 := by simpa [L] using congrArg Complex.re hz
      have hz' : z = z.re • (1 : ℂ) := by apply Complex.ext <;> simp [him]
      rw [hz', map_smul, smul_eq_mul] at hre
      exact Complex.ext ((mul_eq_zero.1 hre).resolve_right hpos.ne') him
    exact ⟨(LinearEquiv.ofBijective L.toLinearMap
      ⟨hLi, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1
        hLi⟩).toContinuousLinearEquiv,
      hL⟩
  have hΨ := hΨs 1 hH1
  obtain ⟨Le, hΨe⟩ := hΨd 1 hH1 hd
  set e := hΨ.toOpenPartialHomeomorph Ψ hΨe (by simp)
  have he : ⇑e = Ψ := hΨ.toOpenPartialHomeomorph_coe hΨe (by simp)
  have he1 : (1 : ℂ) ∈ e.source := hΨ.mem_toOpenPartialHomeomorph_source hΨe (by simp)
  have hΨ1 : Ψ 1 = 0 := by simp [Ψ, h1]
  have h0t : (0 : ℂ) ∈ e.target := by
    rw [← hΨ1, ← he]; exact e.map_source he1
  have hsymm : ContDiffAt ℝ ∞ e.symm 0 := by
    have := hΨ.to_localInverse hΨe (by simp)
    rwa [hΨ1] at this
  have hesymm : e.symm 0 = 1 := by rw [← hΨ1, ← he, e.left_inv he1]
  set g : ℝ → ℝ := fun v => (e.symm ((v : ℂ) * Complex.I)).re
  have hline : ContDiff ℝ ∞ fun v : ℝ => (v : ℂ) * Complex.I :=
    Complex.ofRealCLM.contDiff.mul contDiff_const
  have hg : ContDiffAt ℝ ∞ g 0 :=
    Complex.reCLM.contDiff.contDiffAt.comp (0 : ℝ)
      ((show ContDiffAt ℝ ∞ e.symm ((((0 : ℝ) : ℂ)) * Complex.I) by simpa using hsymm).comp
        (0 : ℝ) hline.contDiffAt)
  have hg0 : g 0 = 1 := by simp [g, hesymm]
  obtain ⟨W, hWV, hWo, h1W⟩ := _root_.mem_nhds_iff.1 hV
  have hfd : ∀ᶠ ζ in 𝓝 (1 : ℂ), ζ ∈ V ∧ ζ ∈ W ∧ 0 < fderiv ℝ H ζ 1 := by
    refine (Filter.eventually_mem_set.2 hV).and ((hWo.eventually_mem h1W).and ?_)
    have hc : ContinuousAt (fderiv ℝ H) 1 :=
      ((hH.mono hWV).continuousOn_fderiv_of_isOpen hWo (by simp)).continuousAt (hWo.mem_nhds h1W)
    exact (hc.clm_apply continuousAt_const).eventually (lt_mem_nhds hd)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hfd
  obtain ⟨Λ, s, hs, hΛ⟩ := (hg.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).exists_lipschitzOnWith
  obtain ⟨δ₁, hδ₁, hsball⟩ := Metric.mem_nhds_iff.1 hs
  have h0t' : (((0 : ℝ) : ℂ)) * Complex.I ∈ e.target := by simpa using h0t
  have hec : ContinuousAt (fun v : ℝ => e.symm ((v : ℂ) * Complex.I)) 0 :=
    ContinuousAt.comp (g := e.symm) (e.continuousAt_symm h0t') hline.continuous.continuousAt
  obtain ⟨δ₂, hδ₂, hgs⟩ := Metric.eventually_nhds_iff.1
    ((hec.eventually (show ∀ᶠ ζ in 𝓝 (e.symm ((((0 : ℝ) : ℂ)) * Complex.I)),
        ζ ∈ V ∧ ζ ∈ W ∧ 0 < fderiv ℝ H ζ 1 by simpa [hesymm] using hfd)).and
      ((hg.continuousAt.eventually (Ioo_mem_nhds
        (show g 0 - r / 4 < g 0 by linarith) (show g 0 < g 0 + r / 4 by linarith))).and
      (hline.continuous.continuousAt.eventually (e.open_target.eventually_mem h0t'))))
  set a := min (r / 2) (1 / 2)
  set δ := min (min δ₁ δ₂) (r / 4)
  have ha : 0 < a := lt_min (by linarith) (by norm_num)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by linarith)
  have hin : ∀ {u v : ℝ}, |u - 1| < r / 2 → |v| < r / 4 → dist (⟨u, v⟩ : ℂ) 1 < r := by
    intro u v hu hv
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    linarith
  refine ⟨g, a, δ, Λ, ha, (min_le_right _ _).trans_lt (by norm_num), hδ, Λ.2, hg0, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨⟨-, hW', hp⟩, -, hvt⟩ := hgs (y := v) (by
      rw [Real.dist_eq, sub_zero]
      exact (abs_lt.2 hv).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have hHp := (hH.mono hWV).contDiffAt (hWo.mem_nhds hW')
    obtain ⟨Le', hLe'⟩ := hΨd _ hHp hp
    exact (Complex.reCLM.contDiff.contDiffAt.comp v ((e.contDiffAt_symm (f₀' := Le') hvt
      (he.symm ▸ hLe') (he.symm ▸ hΨs _ hHp)).comp v hline.contDiffAt)).contDiffWithinAt
  · intro v hv
    have hv' : v ∈ s := hsball (by
      rw [mem_ball, Real.dist_eq, sub_zero]
      exact (abs_lt.2 hv).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have := hΛ.dist_le_mul v hv' 0 (hsball (mem_ball_self hδ₁))
    rwa [Real.dist_eq, Real.dist_eq, hg0, sub_zero] at this
  intro u v hu hv
  have hur : |u - 1| < r / 2 := hu.trans_le (min_le_left _ _)
  have hvr : |v| < r / 4 := hv.trans_le (min_le_right _ _)
  obtain ⟨hmemV, -, hpos⟩ := hball (hin hur hvr)
  refine ⟨hmemV, hpos, ?_⟩
  obtain ⟨-, hgIoo, hvt⟩ := hgs (y := v) (by
    rw [Real.dist_eq, sub_zero]; exact hv.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hgz : H ⟨g v, v⟩ = 0 := by
    have h := e.right_inv hvt
    rw [he] at h
    have hi : (e.symm ((v : ℂ) * Complex.I)).im = v := by simpa [Ψ] using congrArg Complex.im h
    have e' : (⟨g v, v⟩ : ℂ) = e.symm ((v : ℂ) * Complex.I) := Complex.ext rfl hi.symm
    rw [e']
    simpa [Ψ] using congrArg Complex.re h
  have hmono : StrictMonoOn (fun t => H ⟨t, v⟩) (Ioo (1 - r / 2) (1 + r / 2)) := by
    have hder : ∀ t ∈ Ioo (1 - r / 2) (1 + r / 2),
        HasDerivAt (fun t => H ⟨t, v⟩) (fderiv ℝ H ⟨t, v⟩ 1) t ∧
          0 < fderiv ℝ H (⟨t, v⟩ : ℂ) 1 := fun t ht => by
      obtain ⟨-, htW, hp⟩ :=
        hball (hin (u := t) (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) hvr)
      exact ⟨hasDerivAt_line (((hH.mono hWV).contDiffAt (hWo.mem_nhds htW)).differentiableAt
        (by simp)), hp⟩
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t ht => (hder t ht).1.continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ioo] at ht
    rw [(hder t ht).1.deriv]
    exact (hder t ht).2
  rw [hg0] at hgIoo
  have hgv : g v ∈ Ioo (1 - r / 2) (1 + r / 2) :=
    ⟨by linarith [hgIoo.1], by linarith [hgIoo.2]⟩
  have huI : u ∈ Ioo (1 - r / 2) (1 + r / 2) :=
    ⟨by linarith [(abs_lt.1 hur).1], by linarith [(abs_lt.1 hur).2]⟩
  refine ⟨?_, ?_⟩
  · have h := hmono.lt_iff_lt hgv huI
    simp only [hgz] at h
    exact h
  · have h := hmono.injOn.eq_iff huI hgv
    simp only [hgz] at h
    exact h

end Canon.SlitPush

end
