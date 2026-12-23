/-
Tests for the charts adapted to a level of a function and for the charts of the level set.
-/
import Canon.Lemmas.Manifold.IntervalBundle
import Canon.Published2.LevelChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Tests for `Published2.LevelChart`

* A point lies in a chart adapted to a level of a smooth function exactly when the differential of
  the function does not vanish there; every point of the unit sphere does, and the minimum of the
  square does not.
* The level set of a smooth function at a regular value is a smooth manifold, with the charts that
  the adapted charts induce.  For the last coordinate of a product these are the projections.
-/

namespace Published2.LevelChartSanity

open LevelChart Set Filter Module
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : M → ℝ} {c : ℝ}

/-- On an open subset of a vector space a point where the derivative of a smooth function does not
vanish lies in an adapted chart. -/
theorem exists_isLevelChart_vectorSpace [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hF : finrank ℝ F + 1 = finrank ℝ E) {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {x : E} (hx : x ∈ U) (hd : fderiv ℝ f x ≠ 0) (c : ℝ) :
    ∃ e : OpenPartialHomeomorph E (F × ℝ),
      IsLevelChart 𝓘(ℝ, E) f c e ∧ x ∈ e.source ∧ e.source ⊆ U := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set f' := fderiv ℝ f x
  have hker : finrank ℝ (LinearMap.ker (f' : E →ₗ[ℝ] ℝ)) = finrank ℝ F := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (f' : E →ₗ[ℝ] ℝ)
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective fun h => hd (by ext v; exact congr($h v))),
      finrank_top, finrank_self] at h1
    omega
  obtain ⟨Q, hQ⟩ := (LinearMap.ker (f' : E →ₗ[ℝ] ℝ)).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  let L := LinearEquiv.ofFinrankEq _ _ hker
  let P : E →L[ℝ] F := (L.toLinearMap.comp Q).toContinuousLinearMap
  let Φ : E → F × ℝ := fun v => (P v, f v - c)
  have hinj : Function.Injective (P.prod f').toLinearMap :=
    (injective_iff_map_eq_zero _).2 fun v hv => by
      obtain ⟨hv₁, hv₂⟩ := Prod.ext_iff.1 hv
      have h1 := congrArg Subtype.val (L.map_eq_zero_iff.1 hv₁)
      rwa [show Q v = ⟨v, hv₂⟩ from LinearMap.congr_fun hQ ⟨v, hv₂⟩] at h1
  let A : E ≃L[ℝ] F × ℝ :=
    (LinearEquiv.ofInjectiveOfFinrankEq _ hinj (by simp [hF])).toContinuousLinearEquiv
  have hΦ : ContDiffOn ℝ ∞ Φ U := P.contDiff.contDiffOn.prodMk (hf.sub contDiffOn_const)
  have hUx := hU.mem_nhds hx
  have hA : HasFDerivAt Φ (A : E →L[ℝ] F × ℝ) x :=
    P.hasFDerivAt.prodMk (((hf.contDiffAt hUx).differentiableAt (by simp)).hasFDerivAt.sub_const c)
  let Ψ := (hΦ.contDiffAt hUx).toOpenPartialHomeomorph Φ hA (by simp)
  let W := U ∩ fderiv ℝ Φ ⁻¹' range ((↑) : (E ≃L[ℝ] F × ℝ) → E →L[ℝ] F × ℝ)
  have hW : IsOpen W := (hΦ.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU
    ContinuousLinearEquiv.isOpen
  refine ⟨Ψ.restrOpen W hW, ⟨?_, ?_, ?_⟩, ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ hA
    (by simp), hx, A, hA.fderiv.symm⟩, fun y hy => hy.2.1⟩
  · exact contMDiffOn_iff_contDiffOn.2 (hΦ.mono fun y hy => hy.2.1)
  · refine contMDiffOn_iff_contDiffOn.2 fun y hy => ?_
    obtain ⟨hy1, hyU, B, hB⟩ := (Ψ.restrOpen W hW).map_target hy
    refine (Ψ.contDiffAt_symm (f₀' := B) hy.1 ?_
      (hΦ.contDiffAt (hU.mem_nhds hyU))).contDiffWithinAt
    exact hB ▸ ((hΦ.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)).hasFDerivAt
  · exact fun y _ => (add_sub_cancel c (f y)).symm


/-- Property. The function is smooth in an adapted chart. -/
theorem contMDiffOn_function {e : OpenPartialHomeomorph M (F × ℝ)} (h : IsLevelChart I φ c e) :
    ContMDiffOn I 𝓘(ℝ) ∞ φ e.source :=
  (contMDiffOn_const.add (contDiff_snd.contMDiff.comp_contMDiffOn h.contMDiffOn)).congr h.apply_eq

/-- Property. The differential of the function vanishes nowhere in an adapted chart. -/
theorem mfderiv_ne_zero [IsManifold I ∞ M] {e : OpenPartialHomeomorph M (F × ℝ)}
    (h : IsLevelChart I φ c e) {x : M} (hx : x ∈ e.source) : mfderiv I 𝓘(ℝ) φ x ≠ 0 := by
  have hφ := contMDiffOn_function h
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ e.target, e.symm y = x := ⟨e x, e.map_source hx, e.left_inv hx⟩
  have h1 := mfderiv_comp y ((hφ.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
    ((h.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp))
  intro h0
  rw [h0, ContinuousLinearMap.zero_comp, mfderiv_eq_fderiv] at h1
  have h2 : φ ∘ e.symm =ᶠ[𝓝 y] fun z => c + z.2 := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    rw [Function.comp_apply, h.apply_eq _ (e.map_target hz), e.right_inv hz]
  rw [h2.fderiv_eq, (hasFDerivAt_snd.const_add c).fderiv] at h1
  exact one_ne_zero (α := ℝ) congr($h1 (0, 1))

/-- Property. Where the differential of a smooth function does not vanish there is a chart adapted
to any given level. -/
theorem exists_isLevelChart [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless]
    [IsManifold I ∞ M] (hF : finrank ℝ F + 1 = finrank ℝ E) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) {x : M}
    (hx : mfderiv I 𝓘(ℝ) φ x ≠ 0) (c : ℝ) :
    ∃ e : OpenPartialHomeomorph M (F × ℝ), IsLevelChart I φ c e ∧ x ∈ e.source := by
  let κ := (chartAt H x).trans I.toHomeomorph.toOpenPartialHomeomorph
  have hκ : κ.source = (chartAt H x).source := by simp [κ]
  have hκt : κ.target = (extChartAt I x).target := by
    simp [κ, I.range_eq_univ]
    rfl
  have hs : ContMDiffOn I 𝓘(ℝ, E) ∞ κ κ.source := hκ ▸ contMDiffOn_extChartAt
  have ht : ContMDiffOn 𝓘(ℝ, E) I ∞ κ.symm κ.target := hκt ▸ contMDiffOn_extChartAt_symm x
  have hxκ : x ∈ κ.source := hκ ▸ mem_chart_source H x
  have hf : ContDiffOn ℝ ∞ (φ ∘ κ.symm) κ.target :=
    contMDiffOn_iff_contDiffOn.1 (hφ.comp_contMDiffOn ht)
  have hd : fderiv ℝ (φ ∘ κ.symm) (κ x) ≠ 0 := fun h0 => hx <| by
    have h1 : φ =ᶠ[𝓝 x] (φ ∘ κ.symm) ∘ κ := by
      filter_upwards [κ.open_source.mem_nhds hxκ] with y hy
      rw [Function.comp_apply, Function.comp_apply, κ.left_inv hy]
    rw [h1.mfderiv_eq, mfderiv_comp x (((hf.contDiffAt (κ.open_target.mem_nhds
      (κ.map_source hxκ))).differentiableAt (by simp)).mdifferentiableAt)
      ((hs.contMDiffAt (κ.open_source.mem_nhds hxκ)).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, h0]
    exact ContinuousLinearMap.zero_comp _
  obtain ⟨e, he, hxe, -⟩ := exists_isLevelChart_vectorSpace hF κ.open_target hf
    (κ.map_source hxκ) hd c
  refine ⟨κ.trans e, ⟨?_, ?_, fun y hy => ?_⟩, hxκ, hxe⟩
  · exact he.contMDiffOn.comp (hs.mono fun y hy => hy.1) fun y hy => hy.2
  · exact ht.comp (he.contMDiffOn_symm.mono fun y hy => hy.1) fun y hy => hy.2
  · exact (congrArg φ (κ.left_inv hy.1)).symm.trans (he.apply_eq _ hy.2)


/-- **Regular level set theorem.** The level set of a smooth function at a regular value is a smooth
manifold with the charts that the adapted charts induce. -/
theorem exists_levelSet_isManifold [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless]
    [IsManifold I ∞ M] (hF : finrank ℝ F + 1 = finrank ℝ E) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hc : ∀ x, φ x = c → mfderiv I 𝓘(ℝ) φ x ≠ 0) :
    ∃ cs : ChartedSpace F (φ ⁻¹' {c}), IsManifold 𝓘(ℝ, F) ∞ (φ ⁻¹' {c}) ∧
      ∀ (e : OpenPartialHomeomorph M (F × ℝ)) (h : IsLevelChart I φ c e) (p : φ ⁻¹' {c}),
        levelSetChart h p ∈ cs.atlas := by
  choose e he hxe using fun x : φ ⁻¹' {c} => exists_isLevelChart hF hφ (hc x x.2) c
  let cs : ChartedSpace F (φ ⁻¹' {c}) := {
    atlas := {ψ | ∃ (e : OpenPartialHomeomorph M (F × ℝ)) (h : IsLevelChart I φ c e)
      (p : φ ⁻¹' {c}), levelSetChart h p = ψ}
    chartAt := fun x => levelSetChart (he x) x
    mem_chart_source := hxe
    chart_mem_atlas := fun x => ⟨e x, he x, x, rfl⟩ }
  refine ⟨cs, isManifold_of_contDiffOn _ _ _ ?_, fun e h p => ⟨e, h, p, rfl⟩⟩
  rintro _ _ ⟨e, h, p, rfl⟩ ⟨e', h', p', rfl⟩
  have h1 : ContDiffOn ℝ ∞ (e' ∘ e.symm) (e.target ∩ e.symm ⁻¹' e'.source) :=
    contMDiffOn_iff_contDiffOn.1 (h'.contMDiffOn.comp (h.contMDiffOn_symm.mono inter_subset_left)
      inter_subset_right)
  have h2 : ∀ y : F, (y, (0 : ℝ)) ∈ e.target →
      ((levelSetChart h p).symm y : M) = e.symm (y, 0) := fun y hy =>
    congrArg Subtype.val (dif_pos hy)
  refine (contDiff_fst.comp_contDiffOn (h1.comp (f := fun y : F => (y, (0 : ℝ)))
    (contDiff_prodMk_left 0).contDiffOn fun y hy => ?_)).congr fun y hy => ?_
  · exact ⟨hy.1.1, (congrArg (· ∈ e'.source) (h2 y hy.1.1)).mp hy.1.2⟩
  · exact congrArg (fun x => (e' x).1) (h2 y hy.1.1)

/-- Example. In a product with the line the translation by `-c` is a chart adapted to the level `c`
of the last coordinate. -/
theorem translation (c : ℝ) : IsLevelChart 𝓘(ℝ, F × ℝ) (Prod.snd : F × ℝ → ℝ) c
    (Homeomorph.addRight ((0 : F), -c)).toOpenPartialHomeomorph where
  contMDiffOn := (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
  contMDiffOn_symm := (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
  apply_eq x _ := (add_neg_cancel_comm_assoc c x.2).symm.trans (by simp)

/-- Value. The chart that it induces on the level set `F × {c}` is the projection to `F`. -/
theorem levelSetChart_translation {c : ℝ} (h : IsLevelChart 𝓘(ℝ, F × ℝ) (Prod.snd : F × ℝ → ℝ) c
    (Homeomorph.addRight ((0 : F), -c)).toOpenPartialHomeomorph)
    (p x : (Prod.snd : F × ℝ → ℝ) ⁻¹' {c}) : levelSetChart h p x = (x : F × ℝ).1 :=
  add_zero _

/-- Example. Every point of the unit sphere of a Euclidean space lies in a chart adapted to the
level `1` of the square of the norm. -/
theorem sphere {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : ‖x‖ ^ 2 = 1) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin n) × ℝ),
      IsLevelChart (𝓡 (n + 1)) (fun v => ‖v‖ ^ 2) 1 e ∧ x ∈ e.source := by
  refine exists_isLevelChart (by simp) (contDiff_norm_sq ℝ).contMDiff (fun h0 => ?_) 1
  have h1 : fderiv ℝ (fun v : EuclideanSpace ℝ (Fin (n + 1)) => ‖v‖ ^ 2) x x = 0 := by
    rw [← mfderiv_eq_fderiv, h0]
    rfl
  rw [fderiv_norm_sq_apply] at h1
  simp [hx] at h1

/-- Non-example. No chart at the origin of the line is adapted to the level `0` of the square. -/
theorem not_isLevelChart_square (e : OpenPartialHomeomorph ℝ (F × ℝ))
    (h : IsLevelChart 𝓘(ℝ) (fun t : ℝ => t ^ 2) 0 e) : (0 : ℝ) ∉ e.source := fun h0 => by
  refine mfderiv_ne_zero h h0 ?_
  rw [mfderiv_eq_fderiv]
  have h1 := (hasDerivAt_pow 2 (0 : ℝ)).hasFDerivAt.fderiv
  simp at h1
  exact h1


/-- Non-example. The cube of the line, as a homeomorphism, is no chart adapted to itself: its
inverse is not smooth at the origin. -/
theorem not_isLevelChart_cube : ¬ IsLevelChart 𝓘(ℝ) (fun t : ℝ => t ^ 3) 0
    (Real.cubeHomeomorph.trans (Homeomorph.punitProd ℝ).symm).toOpenPartialHomeomorph := fun h => by
  refine mfderiv_ne_zero h (mem_univ 0) ?_
  rw [mfderiv_eq_fderiv]
  have h1 := (hasDerivAt_pow 3 (0 : ℝ)).hasFDerivAt.fderiv
  simp at h1
  exact h1

end Published2.LevelChartSanity
