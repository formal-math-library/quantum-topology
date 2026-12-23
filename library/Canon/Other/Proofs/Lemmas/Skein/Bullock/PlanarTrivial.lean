import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Canon.Other.Proofs.Lemmas.Analysis.MonotoneExtension
import Canon.Other.Proofs.Lemmas.Skein.BandModel.LayoutLink
import Canon.Other.Proofs.Lemmas.Skein.BandModel.PatchImage
import Canon.Other.Proofs.Lemmas.Skein.Bullock.PlanarKnot

/-!
# A curve in a star-shaped patch

A simple closed curve in a positive patch over an open set of the plane that is star-shaped about
the origin is isotopic to one in a small square. There the plane is sheared and stretched so that
the curve runs along the first axis near a lowest point. So its flat lift is, up to framing, the
scalar `-(A² + A⁻²)`.
-/

noncomputable section

open Set Filter Function Module Real
open scoped Manifold ContDiff Topology

namespace Canon.Skein.BandModel

open SimpleClosedCurve (IsParameterChange)

section Graph

/-- The coordinates that stretch the first axis by `S` and shear the second by `G`. -/
def graphMap (S G : ℝ → ℝ) (q : Plane) : Plane := !₂[S (q 0), G (q 0) + q 1]

variable {S G : ℝ → ℝ}

/-- These coordinates are smooth. -/
lemma contDiff_graphMap (hS : ContDiff ℝ ∞ S) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (graphMap S G) := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact hS.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  · exact (hG.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).add
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

/-- They are injective when `S` is. -/
lemma graphMap_injective (hS : Injective S) : Injective (graphMap S G) := fun p q h => by
  have h0 : p 0 = q 0 := hS (by simpa [graphMap] using congrArg (fun r : Plane => r 0) h)
  have h1 : G (p 0) + p 1 = G (q 0) + q 1 := by
    simpa [graphMap] using congrArg (fun r : Plane => r 1) h
  rw [h0] at h1
  ext i
  fin_cases i
  · exact h0
  · exact add_left_cancel h1

/-- They preserve the orientation when `S` increases. -/
lemma det_graphMap_pos (hS : ContDiff ℝ ∞ S) (hG : ContDiff ℝ ∞ G) (hS' : ∀ t, 0 < deriv S t)
    (q : Plane) : 0 < LinearMap.det (fderiv ℝ (graphMap S G) q).toLinearMap := by
  have hd : ∀ i, HasFDerivAt (fun r => graphMap S G r i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (graphMap S G) q)) q := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q
      ((contDiff_graphMap hS hG).differentiable (by simp) q).hasFDerivAt
  have hp := fun i : Fin 2 => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := q)
  have e0 : ∀ v, fderiv ℝ (graphMap S G) q v 0 = deriv S (q 0) * v 0 := fun v => by
    have hv : HasFDerivAt (fun r : Plane => S (r 0)) _ q :=
      (hS.differentiable (by simp) (q 0)).hasDerivAt.comp_hasFDerivAt q (hp 0)
    rw [show (fun r : Plane => S (r 0)) = fun r => graphMap S G r 0 from
      funext fun r => by simp [graphMap]] at hv
    simpa using DFunLike.congr_fun ((hd 0).unique hv) v
  have e1 : ∀ v, fderiv ℝ (graphMap S G) q v 1 = deriv G (q 0) * v 0 + v 1 := fun v => by
    have hv : HasFDerivAt (fun r : Plane => G (r 0) + r 1) _ q :=
      ((hG.differentiable (by simp) (q 0)).hasDerivAt.comp_hasFDerivAt q (hp 0)).add (hp 1)
    rw [show (fun r : Plane => G (r 0) + r 1) = fun r => graphMap S G r 1 from
      funext fun r => by simp [graphMap]] at hv
    simpa using DFunLike.congr_fun ((hd 1).unique hv) v
  rw [det_eq_area]
  simp [area, e0, e1, hS']

end Graph

/-- A function of period one takes every value at a parameter in `[0, 1)`. -/
lemma apply_fract {X : Type*} {c : ℝ → X} (hc : Periodic c 1) (t : ℝ) : c (Int.fract t) = c t := by
  simpa using hc.sub_int_mul_eq (x := t) ⌊t⌋

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {f : Plane → F} {D : Set Plane}

/-- A simple closed curve in the image of a positive patch comes from a closed curve of its
domain, smooth and immersed. -/
theorem IsPositivePatch.exists_lift (hE : finrank ℝ E = 2) (hf : IsPositivePatch o D f)
    (hD : IsOpen D) (γ : SimpleClosedCurve I F) (hγ : γ.range ⊆ f '' D) :
    ∃ c : ℝ → Plane, ContDiff ℝ ∞ c ∧ Periodic c 1 ∧ (∀ t, c t ∈ D) ∧ (∀ t, f (c t) = γ t) ∧
      ∀ t, deriv c t ≠ 0 := by
  have hmem : ∀ t, γ t ∈ f '' D := fun t => hγ ⟨t, rfl⟩
  set c : ℝ → Plane := fun t => invFunOn f D (γ t)
  have hcD : ∀ t, c t ∈ D := fun t => invFunOn_mem (hmem t)
  have hcf : ∀ t, f (c t) = γ t := fun t => invFunOn_eq (hmem t)
  have hper : Periodic c 1 := fun t => congrArg (invFunOn f D) (γ.periodic t)
  have hcont : Continuous c := continuous_def.2 fun V hV => by
    rw [show c ⁻¹' V = γ.toFun ⁻¹' (f '' (D ∩ V)) from Set.ext fun t => ⟨fun h =>
      ⟨c t, ⟨hcD t, h⟩, hcf t⟩, fun ⟨p, hp, he⟩ => by
        rw [mem_preimage, hf.injOn (hcD t) hp.1 ((hcf t).trans he.symm)]
        exact hp.2⟩]
    exact (hf.isOpen_image hE hD (hD.inter hV) inter_subset_left).preimage
      γ.contMDiff_toFun.continuous
  have hsm : ContDiff ℝ ∞ c := contDiff_iff_contDiffAt.2 fun t => by
    obtain ⟨W, φ, -, hxW, -, -, hφ, -, -, hWφ⟩ := exists_cell o hE (f (c t)) univ_mem
    have hpt : f (c t) ∈ φ.target := hWφ ⟨hxW, hf.mapsTo (hcD t)⟩
    have hN : IsOpen (D ∩ f ⁻¹' φ.target) :=
      hf.smooth.continuousOn.isOpen_inter_preimage hD φ.open_target
    obtain ⟨ψ, hψ, hψN, hψe, -, hψs⟩ := exists_smoothChart hN (hφ.contDiffOn_symm_comp hf)
      (show c t ∈ D ∩ f ⁻¹' φ.target from ⟨hcD t, hpt⟩)
      ((LinearMap.equivOfDetNeZero _ (hφ.det_symm_comp_pos hf hD (hcD t) hpt).ne').bijective)
    have hγd : ContDiffAt ℝ ∞ (φ.symm ∘ γ.toFun) t := by
      refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp t ?_ (γ.contMDiff_toFun t))
      rw [← hcf t]
      exact hφ.smooth_symm.contMDiffAt (φ.open_target.mem_nhds hpt)
    have hval : ψ (c t) = φ.symm (γ t) := by rw [hψe hψ, comp_apply, hcf]
    have htgt : φ.symm (γ t) ∈ ψ.target := hval ▸ ψ.map_source hψ
    refine ((hψs.contDiffAt (ψ.open_target.mem_nhds htgt)).comp t
      hγd).congr_of_eventuallyEq ?_
    filter_upwards [(ψ.open_source.preimage hcont).mem_nhds hψ] with s hs
    show c s = ψ.symm (φ.symm (γ s))
    rw [← hcf s, ← show ψ (c s) = φ.symm (f (c s)) from hψe hs, ψ.left_inv hs]
  refine ⟨c, hsm, hper, hcD, hcf, fun t h0 => γ.immersion t ?_⟩
  have hfd := (hf.smooth.contMDiffAt (hD.mem_nhds (hcD t))).mdifferentiableAt (by simp)
  rw [show γ.toFun = f ∘ c from funext fun s => (hcf s).symm,
    mfderiv_comp t hfd (hsm.differentiable (by simp) t).mdifferentiableAt]
  show mfderiv (𝓡 2) I f (c t) (curveVelocity (𝓡 2) c t) = 0
  rw [show curveVelocity (𝓡 2) c t = 0 from (curveVelocity_eq_deriv c t).trans h0]
  exact map_zero _

/-- The curve over a closed embedded curve of the domain of a positive patch. -/
def patchCurve (hf : IsPositivePatch o D f) (hD : IsOpen D) (c : ℝ → Plane) (hc : ContDiff ℝ ∞ c)
    (hper : Periodic c 1) (hcD : ∀ t, c t ∈ D) (hinj : ∀ s t, c s = c t → ∃ n : ℤ, t = s + n)
    (hne : ∀ t, deriv c t ≠ 0) : SimpleClosedCurve I F where
  toFun := f ∘ c
  contMDiff_toFun := hf.smooth.comp_contMDiff hc.contMDiff hcD
  periodic t := congrArg f (hper t)
  injective_mod s t h := hinj s t (hf.injOn (hcD s) (hcD t) h)
  immersion t := (hf.velocity_comp hD (hc.differentiable (by simp) t) (hcD t) (hne t)).2

variable [T2Space F] {R : Type*} [CommRing R] {A : Rˣ}

/-- A curve in a patch over a small square is up to framing the scalar `-(A² + A⁻²)`, if the patch
reaches three times as far. -/
theorem mk_flatLift_isFramingMultiple_of_square (hE : finrank ℝ E = 2)
    (hf : IsPositivePatch o D f) (hD : IsOpen D) {ρ : ℝ}
    (hρD : ∀ p : Plane, (∀ i, |p i| < 3 * ρ) → p ∈ D) (γ : SimpleClosedCurve I F)
    {c₀ : ℝ → Plane} (hc₀ : ContDiff ℝ ∞ c₀) (hcρ₀ : ∀ t i, |c₀ t i| < ρ)
    (hcf₀ : ∀ t, f (c₀ t) = γ t) (hne₀ : ∀ t, deriv c₀ t ≠ 0) :
    IsFramingMultiple (thickeningOrientation o) R A (SkeinAlgebra.mk o R A γ.flatLift)
      (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • (1 : SkeinAlgebra o R A)) := by
  have hmem : ∀ t, c₀ t ∈ D := fun t => hρD _ fun i => by
    linarith [hcρ₀ t i, abs_nonneg (c₀ t i)]
  have hper₀ : Periodic c₀ 1 := fun t => hf.injOn (hmem _) (hmem _)
    ((hcf₀ _).trans ((γ.periodic t).trans (hcf₀ t).symm))
  -- a lowest point
  have hy₀ : Continuous fun t => c₀ t 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hc₀.continuous
  obtain ⟨t₀, -, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.2 zero_le_one) hy₀.continuousOn
  have hlow : ∀ t, c₀ t₀ 1 ≤ c₀ t 1 := fun t => by
    rw [← apply_fract hper₀ t]
    exact hmin ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hcomp : ∀ i t, HasDerivAt (fun s => c₀ s i) (deriv c₀ t i) t := fun i t =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
      (hc₀.differentiable (by simp) t).hasDerivAt
  have hx₀ : deriv c₀ t₀ 0 ≠ 0 := fun h => hne₀ t₀ (by
    ext i
    fin_cases i
    · exact h
    · exact IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall hlow) (hcomp 1 t₀))
  -- the lowest point at parameter `0`, run to the right
  obtain ⟨σ, hσ, hσx⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * deriv c₀ t₀ 0 := by
    rcases hx₀.lt_or_gt with h | h
    · exact ⟨-1, .inr rfl, by linarith⟩
    · exact ⟨1, .inl rfl, by linarith⟩
  set u : ℝ → ℝ := fun t => σ * t + t₀ with hu_def
  have hud : ∀ t, HasDerivAt u σ t := fun t => by
    show HasDerivAt (fun t => σ * t + t₀) σ t
    simpa using ((hasDerivAt_id' t).const_mul σ).add_const t₀
  have hu : IsParameterChange u := by
    refine ⟨(contDiff_const.mul contDiff_id).add contDiff_const, fun t => ?_, ?_⟩
    · rw [(hud t).deriv]
      rcases hσ with rfl | rfl <;> norm_num
    · rcases hσ with rfl | rfl
      exacts [⟨1, .inl rfl, fun t => by simp [u]; ring⟩, ⟨-1, .inr rfl, fun t => by simp [u]; ring⟩]
  set γ' := γ.reparam u hu
  rw [SkeinAlgebra.mk_eq_of_isIsotopic o R A
    (SimpleClosedCurve.flatLift_isIsotopic_of_range_eq (γ := γ) (δ := γ')
      (SimpleClosedCurve.range_reparam γ hu).symm)]
  set c : ℝ → Plane := c₀ ∘ u
  have hc : ContDiff ℝ ∞ c := hc₀.comp hu.contDiff
  have hcγ : ∀ t, f (c t) = γ' t := fun t => hcf₀ (u t)
  have hper : Periodic c 1 := fun t => hf.injOn (hmem _) (hmem _)
    ((hcγ _).trans ((γ'.periodic t).trans (hcγ t).symm))
  set x : ℝ → ℝ := fun t => c t 0 with hx_def
  set G : ℝ → ℝ := fun t => c t 1 with hG_def
  have hxs : ContDiff ℝ ∞ x := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hc
  have hGs : ContDiff ℝ ∞ G := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hc
  -- stretch the axis so that near the lowest point the abscissa is the parameter
  have hx0 : 0 < deriv x 0 := by
    have hd : HasDerivAt x (deriv c₀ t₀ 0 * σ) 0 := by
      have h := hcomp 0 (u 0)
      rw [show u 0 = t₀ by simp [u]] at h
      exact HasDerivAt.comp (h₂ := fun s => c₀ s 0) 0 (by simpa [u] using h) (hud 0)
    rw [hd.deriv, mul_comm]
    exact hσx
  obtain ⟨r, hr, hrpos⟩ := Metric.eventually_nhds_iff.1
    ((hxs.continuous_deriv (by simp)).continuousAt.eventually (lt_mem_nhds hx0))
  set a := min (r / 2) (1 / 4)
  have ha : 0 < a := lt_min (half_pos hr) (by norm_num)
  obtain ⟨S, hS, hS', hSsurj, hSx⟩ := exists_extension_deriv_pos (v := x) isOpen_univ
    (neg_le_self ha.le) (subset_univ _) hxs.contDiffOn fun t ht => hrpos (by
      rw [Real.dist_eq, sub_zero]
      exact (abs_le.2 ⟨ht.1, ht.2⟩).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr)))
  have hSmono := strictMono_of_deriv_pos hS'
  set e : ℝ ≃o ℝ := hSmono.orderIsoOfSurjective S hSsurj
  have he : ∀ y, S (e.symm y) = y := e.apply_symm_apply
  have hΦi := graphMap_injective (G := G) hSmono.injective
  set ρ' := 2 * ρ
  set U := rectangle (e.symm (-ρ)) (e.symm ρ) (-ρ') ρ'
  have hxρ : ∀ t, x t ∈ Ioo (-ρ) ρ := fun t => abs_lt.1 (hcρ₀ _ _)
  have hGρ : ∀ t, G t ∈ Ioo (-ρ) ρ := fun t => abs_lt.1 (hcρ₀ _ _)
  have hUD : MapsTo (graphMap S G) U D := by
    rintro q ⟨⟨h1, h2⟩, h3, h4⟩
    have e1 : -ρ < S (q 0) := (he (-ρ)).symm.le.trans_lt (hSmono h1)
    have e2 : S (q 0) < ρ := (hSmono h2).trans_le (he ρ).le
    obtain ⟨g1, g2⟩ := hGρ (q 0)
    refine hρD _ fun i => abs_lt.2 ?_
    fin_cases i <;> simp [graphMap] <;> constructor <;> linarith
  have hf' : IsPositivePatch o U (f ∘ graphMap S G) :=
    hf.comp hD (isOpen_rectangle _ _ _ _) (contDiff_graphMap hS hGs).contDiffOn hUD hΦi.injOn
      fun q _ => det_graphMap_pos hS hGs hS' q
  set d : ℝ → Plane := fun t => !₂[e.symm (x t), G t - G (e.symm (x t))]
  have hd : ∀ t, graphMap S G (d t) = c t := fun t => by
    ext i
    fin_cases i <;> simp [graphMap, d, he, x, G]
  -- on the right of and below the lowest point there is nothing but the arc through it
  set K := c '' Icc a (1 - a)
  have hK : IsCompact K := isCompact_Icc.image hc.continuous
  set gap : Plane → ℝ := fun p => max |p 0 - x 0| (p 1 - G 0)
  have hgap : ∀ p ∈ K, 0 < gap p := by
    rintro _ ⟨t, ht, rfl⟩
    by_contra h
    simp only [gap, not_lt, max_le_iff, abs_nonpos_iff, sub_eq_zero, sub_nonpos] at h
    have heq : c t = c 0 := by
      ext i
      fin_cases i
      · exact h.1
      · refine le_antisymm h.2 ?_
        show c₀ (u 0) 1 ≤ c₀ (u t) 1
        rw [show u 0 = t₀ by simp [u]]
        exact hlow _
    obtain ⟨n, hn⟩ := γ'.injective_mod 0 t
        ((hcγ 0).symm.trans ((congrArg f heq.symm).trans (hcγ t)))
    have h1 : (0 : ℝ) < n := by linarith [ht.1]
    have h2 : (n : ℝ) < 1 := by linarith [ht.2]
    norm_cast at h1 h2
    omega
  obtain ⟨η, hη, hηK⟩ : ∃ η > 0, ∀ p ∈ K, η ≤ gap p := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun p hp => absurd hp (by simp [h])⟩
    · obtain ⟨p, hp, hpm⟩ := hK.exists_isMinOn h (f := gap)
        (Continuous.continuousOn (by fun_prop))
      exact ⟨gap p, hgap p hp, fun q hq => hpm hq⟩
  obtain ⟨r₁, hr₁, hclose⟩ := Metric.eventually_nhds_iff.1
    (((hS.continuous.tendsto 0).eventually (Metric.ball_mem_nhds (S 0) hη)).and
      ((hGs.continuous.tendsto 0).eventually (Metric.ball_mem_nhds (G 0) hη)))
  set a₀ := min a (r₁ / 2)
  have ha₀ : 0 < a₀ := lt_min ha (half_pos hr₁)
  have hcore : ∀ t, |t| ≤ a → d t = !₂[t, 0] := fun t ht => by
    have : e.symm (x t) = t := by
      rw [← hSx (abs_le.1 ht)]
      exact e.symm_apply_apply t
    simp [d, this]
  refine mk_flatLift_isFramingMultiple_of_rectangle hE hf' γ' ?_ (fun t => ?_) (fun t => ?_) ha₀
    (fun t ht => hcore t (ht.trans (min_le_left _ _))) fun t ht hle => ?_
  · have hes : Continuous fun t => e.symm (x t) := e.symm.continuous.comp hxs.continuous
    have := hGs.continuous
    show Continuous fun t => (!₂[e.symm (x t), G t - G (e.symm (x t))] : Plane)
    fun_prop
  · obtain ⟨h1, h2⟩ := hxρ t
    obtain ⟨g1, g2⟩ := hGρ t
    obtain ⟨g3, g4⟩ := hGρ (e.symm (x t))
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact e.symm.lt_iff_lt.2 h1
    · exact e.symm.lt_iff_lt.2 h2
    all_goals simp only [d, Matrix.cons_val_one, Matrix.cons_val_zero, ρ']; linarith
  · show γ' t = f (graphMap S G (d t))
    rw [hd, hcγ]
  · -- a point over the piece and not above it is near the lowest one
    simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one] at ht hle
    set τ := e.symm (x t)
    obtain ⟨hSτ, hGτ⟩ := hclose (y := τ) (by
      rw [Real.dist_eq, sub_zero]
      exact ht.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₁)))
    rw [Real.dist_eq, he,
      hSx ⟨neg_nonpos.2 ha.le, ha.le⟩] at hSτ
    rw [Real.dist_eq] at hGτ
    obtain ⟨n, hn⟩ : ∃ n : ℤ, |t - n| < a := by
      by_contra! hfar
      have hs : c t ∈ K := ⟨Int.fract t, ⟨?_, ?_⟩, apply_fract hper t⟩
      · refine (hηK _ hs).not_gt (max_lt hSτ ?_)
        show G t - G 0 < η
        linarith [(abs_lt.1 hGτ).2]
      · have := hfar ⌊t⌋
        rwa [show t - ⌊t⌋ = Int.fract t from rfl, abs_of_nonneg (Int.fract_nonneg t)] at this
      · have := hfar (⌊t⌋ + 1)
        rw [Int.cast_add, Int.cast_one, abs_of_nonpos
            (by linarith [Int.lt_floor_add_one t])] at this
        simp only [Int.fract]
        linarith
    refine ⟨n, ?_⟩
    have hτ : τ = t - n := by
      have h1 : x t = x (t - n) := congrArg (fun p : Plane => p 0)
        (by simpa using (hper.sub_int_mul_eq (x := t) n).symm)
      show e.symm (x t) = t - n
      rw [h1, ← hSx (abs_le.1 hn.le)]
      exact e.symm_apply_apply _
    rwa [← hτ]

/-- A simple closed curve in a positive patch over an open set that is star-shaped about the
origin is up to framing the scalar `-(A² + A⁻²)`. -/
theorem mk_flatLift_isFramingMultiple_of_starConvex (hE : finrank ℝ E = 2) (hD : IsOpen D)
    (hstar : StarConvex ℝ 0 D) (hf : IsPositivePatch o D f) (γ : SimpleClosedCurve I F)
    (hγ : γ.range ⊆ f '' D) :
    IsFramingMultiple (thickeningOrientation o) R A (SkeinAlgebra.mk o R A γ.flatLift)
      (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • (1 : SkeinAlgebra o R A)) := by
  obtain ⟨c, hc, hper, hcD, hcf, hne⟩ := hf.exists_lift hE hD γ hγ
  have h0 : (0 : Plane) ∈ D := hstar.mem ⟨c 0, hcD 0⟩
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hD 0 h0
  set ρ := r / 6
  have hρD : ∀ p : Plane, (∀ i, |p i| < 3 * ρ) → p ∈ D := fun p hp => hrD (by
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' hr, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, ρ] at hp ⊢
    nlinarith [hp 0, hp 1, abs_nonneg (p 0), abs_nonneg (p 1)])
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuous.continuousOn
  set ε := min 1 (ρ / (|M| + 1))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  let l : ℝ → ℝ := fun s => 1 - (1 - ε) * smoothTransition s
  have hl : ∀ s, l s ∈ Ioc (0 : ℝ) 1 := fun s => by
    have h1 := mul_le_mul_of_nonneg_left (smoothTransition.le_one s)
      (sub_nonneg.2 (min_le_left 1 (ρ / (|M| + 1))))
    have h2 := mul_nonneg (sub_nonneg.2 (min_le_left 1 (ρ / (|M| + 1))))
      (smoothTransition.nonneg s)
    simp only [l, mem_Ioc]
    constructor <;> linarith
  have hls : ContDiff ℝ ∞ l :=
    contDiff_const.sub (contDiff_const.mul smoothTransition.contDiff)
  let Φ : ℝ → SimpleClosedCurve I F := fun s => patchCurve hf hD (fun t => l s • c t)
    (hc.const_smul (l s)) (fun t => congrArg (l s • ·) (hper t))
    (fun t => hstar.smul_mem (hcD t) (hl s).1.le (hl s).2)
    (fun a b h => γ.injective_mod a b (by
      rw [← hcf, ← hcf, smul_right_injective Plane (hl s).1.ne' h]))
    fun t => by
      rw [show deriv (fun t => l s • c t) t = l s • deriv c t from
        deriv_fun_const_smul (l s) (hc.differentiable (by simp) t)]
      exact smul_ne_zero (hl s).1.ne' (hne t)
  have hiso : γ.IsIsotopic (Φ 1) :=
    ⟨Φ, hf.smooth.comp_contMDiff
      (((hls.comp contDiff_fst).smul (hc.comp contDiff_snd)).contMDiff.comp
        (contMDiff_fst.prodMk_space contMDiff_snd))
      (fun p => hstar.smul_mem (hcD p.2) (hl p.1).1.le (hl p.1).2),
      funext fun t => by
        show f (l 0 • c t) = γ t
        simp [l, smoothTransition.zero, hcf],
      rfl⟩
  rw [SkeinAlgebra.mk_eq_of_isIsotopic o R A hiso.flatLift]
  refine mk_flatLift_isFramingMultiple_of_square hE hf hD hρD (Φ 1) (c₀ := fun t => l 1 • c t)
    (hc.const_smul _) (fun t i => ?_) (fun t => rfl) fun t => ?_
  · have hb : ‖c t‖ ≤ M := by
      rw [← apply_fract hper t]
      exact hM _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have he : l 1 = ε := by simp [l, smoothTransition.one]
    calc |(l 1 • c t) i| = ε * |c t i| := by simp [he, abs_mul, abs_of_pos hε]
      _ ≤ ρ / (|M| + 1) * |M| := mul_le_mul (min_le_right _ _)
          (((PiLp.norm_apply_le (p := 2) (c t) i).trans hb).trans (le_abs_self M))
          (abs_nonneg _) (by positivity)
      _ < ρ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          have : 0 < ρ := by positivity
          nlinarith
  · rw [deriv_fun_const_smul (l 1) (hc.differentiable (by simp) t)]
    exact smul_ne_zero (hl 1).1.ne' (hne t)

end Canon.Skein.BandModel
