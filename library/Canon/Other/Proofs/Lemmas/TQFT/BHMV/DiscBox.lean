import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ScaledCube
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DiscEigen

/-!
# Boxes across a meridian disc

Inside a band round the curve of a meridian disc, high in the collar, there are positive charts of
space that carry the plane `y = 0` of the cube into the disc, in the round coordinates of the disc,
and the rest of the cube off the disc.

## Main results

* `Canon.DiscPlane.exists_boxChart`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Real

namespace Canon

open Skein (boxMap)
open Skein.LineKink (Space)
open Skein.Torus (squash)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {genera : List ℕ} {oP : ManifoldOrientation (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
  {c : F × openUnitInterval → standardHandlebodyUnion genera}
  {hc : IsBoundaryCollar oP (standardHandlebodyOrientation genera) c}
  {γ : SimpleClosedCurve I F} {d : openUnitDisc → standardHandlebodyUnion genera}

/-- The quarter turn about the first axis that carries the third axis to the second. -/
def tiltAxes : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[p 0, p 2, -(p 1)]
      map_add' := fun a b => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun a b => by ext i; fin_cases i <;> simp }

lemma injective_tiltAxes : Injective tiltAxes := fun p q h => by
  have e : ∀ i, (!₂[p 0, p 2, -(p 1)] : Space) i = (!₂[q 0, q 2, -(q 1)] : Space) i :=
    fun i => congrArg (fun v : Space => v i) h
  ext i
  fin_cases i
  · simpa using e 0
  · simpa using e 2
  · simpa using e 1

lemma isOrientationPreserving_tiltAxes :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) tiltAxes := fun p => by
  show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
  rw [preservesOrientation_self_iff_det_pos, Skein.Closure.differential_eq_fderiv,
    tiltAxes.fderiv]
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, b, tiltAxes]

/-- High in the collar there are boxes across a meridian disc: positive charts that carry the
plane `y = 0` of the cube into the disc and the rest of the cube off it. -/
theorem DiscPlane.exists_boxChart (D : DiscPlane hc γ d) {e : ℝ × ℝ → F}
    (he : IsAnnularBand I e) (hcore : ∀ t, e (t, 0) = γ t) {k : ℝ} (hk : 0 < k) (s₀ : ℝ)
    {σ₀ δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16) (hσ₀ : 3 * δ ≤ 2 * π * σ₀) :
    ∃ φ : Space → standardHandlebodyUnion genera,
      Skein.IsPositiveEmbedding (standardHandlebodyOrientation genera) φ ∧
      (∀ x z : ℝ, |x| < 1 → |z| < 1 → φ !₂[x, 0, z] =
        c (γ (s₀ + δ / (2 * π) * x), D.height (σ₀ + δ / (2 * π) * z))) ∧
      (∀ p ∈ Skein.modelBox, φ p ∈ range d → p 1 = 0) ∧
      ∃ κ : ℝ, |κ| = k ∧ ∀ p ∈ Skein.modelBox, φ p =
        c (e (s₀ + δ / (2 * π) * p 0, κ * p 1), D.height (σ₀ + δ / (2 * π) * p 2)) := by
  have hπ := Real.pi_pos
  set a := δ / (2 * π)
  have ha : 0 < a := by positivity
  have ha2 : 3 * a ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hh := D.contMDiff_height
  have hmono : StrictMono fun u => (D.height u : ℝ) := strictMono_of_deriv_pos D.deriv_height_pos
  set f : Space → F × openUnitInterval :=
    fun u => (e (s₀ + u 0, k / a * u 2), D.height (σ₀ + u 1))
  set F₀ : Space → standardHandlebodyUnion genera := c ∘ f
  have hlin : ∀ i : Fin 3, ContDiff ℝ ∞ fun u : Space => u i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have harg : ContDiff ℝ ∞ fun u : Space => (s₀ + u 0, k / a * u 2) :=
    (contDiff_const.add (hlin 0)).prodMk (contDiff_const.mul (hlin 2))
  have hh1 : ContDiff ℝ ∞ fun u : Space => σ₀ + u 1 := contDiff_const.add (hlin 1)
  have hf : ContMDiff (𝓡 3) (I.prod 𝓘(ℝ)) ∞ f :=
    (he.contMDiff.comp harg.contMDiff).prodMk (hh.comp hh1.contMDiff)
  have hinj : InjOn F₀ {p | ∀ i, |p i| < 1 / 2} := fun p hp q hq h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective h)
    obtain ⟨h3, m, h4⟩ := he.injective_mod _ _ h1
    have hm : m = 0 := by
      have e1 : q 0 - p 0 = m := by linarith [h4]
      have : |(m : ℝ)| < 1 := by
        rw [← e1]
        linarith [abs_sub (q 0) (p 0), hp 0, hq 0]
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    subst hm
    ext i
    fin_cases i
    · simpa using h4.symm
    · exact add_left_cancel (hmono.injective (congrArg Subtype.val h2))
    · exact mul_left_cancel₀ (div_pos hk ha).ne' h3
  have hbij : ∀ p ∈ {p : Space | ∀ i, |p i| < 1 / 2}, Bijective (mfderiv (𝓡 3) (𝓡 3) F₀ p) := by
    intro p _
    set q : ℝ × ℝ := (s₀ + p 0, k / a * p 2)
    set L₁ : Space →L[ℝ] ℝ × ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
        ((k / a) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))
    set L₂ : Space →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
    have h1 : HasFDerivAt (fun u : Space => (s₀ + u 0, k / a * u 2)) L₁ p :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_add s₀).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.const_mul (k / a))
    have h2 : HasFDerivAt (fun u : Space => σ₀ + u 1) L₂ p := L₂.hasFDerivAt.const_add σ₀
    have hd := ((he.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      h1.hasMFDerivAt).prodMk ((hh.mdifferentiableAt (by simp)).hasMFDerivAt.comp p h2.hasMFDerivAt)
    have hF := ((hc.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp p hd).mfderiv
    refine (congrArg (fun L : Space →L[ℝ] Space => Bijective L) hF).mpr
      ((hc.bijective_mfderiv _).comp ?_)
    have hm : Bijective (mfderiv 𝓘(ℝ) 𝓘(ℝ) D.height (σ₀ + p 1)) := by
      rw [show (mfderiv 𝓘(ℝ) 𝓘(ℝ) D.height (σ₀ + p 1) : ℝ → ℝ) =
        fun x => deriv (fun u => (D.height u : ℝ)) (σ₀ + p 1) * x from
          funext (D.mfderiv_height _)]
      exact mulLeft_bijective₀ _ (D.deriv_height_pos _).ne'
    have hL : Bijective fun u : Space => (L₁ u, L₂ u) := by
      refine ⟨fun u v h => ?_, fun w => ⟨!₂[w.1.1, w.2, a / k * w.1.2], ?_⟩⟩
      · simp [L₁, L₂, Prod.ext_iff, hk.ne', ha.ne'] at h
        ext i; fin_cases i
        exacts [h.1.1, h.2, h.1.2]
      · refine Prod.ext (Prod.ext (by simp [L₁]) ?_) (by simp [L₂])
        simp [L₁]
        field_simp
    exact ((he.bijective_mfderiv q).prodMap hm).comp hL
  obtain ⟨ν, hν, hpos⟩ := Skein.exists_sign_isPositiveEmbedding
    (standardHandlebodyOrientation genera) (F := F₀) (ρ := 1 / 2) (by norm_num)
    (hc.contMDiff.comp hf).contMDiffOn hinj hbij
  have hφ := hpos a a ha ha ha2 ha2
  set φ := F₀ ∘ boxMap a (ν * a) ∘ tiltAxes
  have hν0 : ν ≠ 0 := by rcases hν with rfl | rfl <;> norm_num
  have hφ' : Skein.IsPositiveEmbedding (standardHandlebodyOrientation genera) φ :=
    Skein.isPositiveEmbedding_of_isOrientationPreserving
      (hφ.2.1.comp tiltAxes.contDiff.contMDiff) (hφ.1.injective.comp injective_tiltAxes)
      (hφ.isOrientationPreserving.comp isOrientationPreserving_tiltAxes
        (hφ.2.1.mdifferentiable (by simp))
        (tiltAxes.contDiff.contMDiff.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)))
  have hbox : ∀ p ∈ Skein.modelBox, φ p =
      c (e (s₀ + a * p 0, -(ν * k) * p 1), D.height (σ₀ + a * p 2)) := fun p hp => by
    have ht : tiltAxes p ∈ Skein.modelBox := fun i => by
      show |(!₂[p 0, p 2, -(p 1)] : Space) i| < 1
      fin_cases i <;> simp <;> exact hp _
    show F₀ (boxMap a (ν * a) (tiltAxes p)) = _
    rw [Skein.boxMap_of_mem ht]
    simp only [F₀, f, comp_apply]
    simp only [tiltAxes, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    simp
    field_simp
  refine ⟨φ, hφ', fun x z hx hz => ?_, fun p hp hpd => ?_, -(ν * k), ?_, hbox⟩
  · rw [hbox _ (fun i => by fin_cases i <;> simp [hx, hz])]
    simp [hcore]
  · rw [hbox p hp] at hpd
    have h0 : D.height 0 < D.height (σ₀ + a * p 2) := hmono (by
      have h1 : -1 < p 2 := (abs_lt.1 (hp 2)).1
      have h2 : a ≤ σ₀ := by
        rw [div_le_iff₀ (by positivity)]; linarith
      nlinarith)
    obtain ⟨t, ht⟩ := D.mem_range_of_lt _ h0 hpd
    have h := ((he.injective_mod (t, 0) (s₀ + a * p 0, -(ν * k) * p 1) (by rw [hcore]; exact ht))).1
    simpa [hν0, hk.ne'] using h.symm
  · rcases hν with rfl | rfl <;> simp [abs_of_pos hk]

end Canon
