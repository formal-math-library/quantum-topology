/-
Tests for framed immersed Whitney discs.
-/
import Canon.TopologicalFour.Immersion.WhitneyDisc
import Canon.Lemmas.TopologicalFour.Immersion.WhitneyDiscExamples
import Canon.Lemmas.TopologicalFour.Immersion.Signs

/-!
# Tests for framed immersed Whitney discs

* In the model the plane and the bent plane have a Whitney disc, whose core is the bigon of
  `TopologicalFour.Whitney.bigon`, and their two meetings have opposite signs.
* The paired points are meetings, distinct in both surfaces and with distinct images.
* There is no disc pairing non-meetings, meetings with one image, or meetings at a point where the
  second map is singular.
-/

namespace TopologicalFour.WhitneyDiscTests

open scoped Manifold ContDiff
open Set Function Whitney Module

section General

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type*}
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} {A : Type*} [TopologicalSpace A]
  [ChartedSpace HA A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B]
  [ChartedSpace HB B]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {f : A → M} {k : B → M} {p p' : A × B}

/-- The two paired points are meetings. -/
theorem meeting (W : WhitneyDisc IA IB I f k p p') : f p.1 = k p.2 ∧ f p'.1 = k p'.2 := by
  have h : ∀ σ : ℝ, σ ∈ Icc (-1 : ℝ) 1 → σ ^ 2 = 1 →
      f (W.stripA (σ, 0)) = k (W.stripB (σ, 0)) := fun σ hσ h2 => by
    rw [(W.eq_plane _ (W.arcA_subset σ hσ)).2, (W.eq_bentPlane _ (W.arcB_subset σ hσ)).2]
    simp [h2]
  exact ⟨by simpa [W.cornerA.1, W.cornerB.1] using h 1 ⟨by norm_num, le_rfl⟩ (one_pow 2),
    by simpa [W.cornerA.2, W.cornerB.2] using h (-1) ⟨le_rfl, by norm_num⟩ (by norm_num)⟩

/-- The paired meetings have different points in both surfaces. -/
theorem ne (W : WhitneyDisc IA IB I f k p p') : p.1 ≠ p'.1 ∧ p.2 ≠ p'.2 := by
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have h2 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := W.stripA.injOn (W.arcA_subset 1 h1) (W.arcA_subset (-1) h2)
      (W.cornerA.1.trans (h.trans W.cornerA.2.symm))
    simp at this
    norm_num at this
  · have := W.stripB.injOn (W.arcB_subset 1 h1) (W.arcB_subset (-1) h2)
      (W.cornerB.1.trans (h.trans W.cornerB.2.symm))
    simp at this
    norm_num at this

/-- The paired meetings have different images: the disc is embedded near its boundary. -/
theorem image_ne (W : WhitneyDisc IA IB I f k p p') : f p.1 ≠ f p'.1 := by
  obtain ⟨V, -, hV, hinj⟩ := W.exists_injOn
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have h2 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  intro h
  rw [← W.cornerA.1, ← W.cornerA.2, (W.eq_plane _ (W.arcA_subset 1 h1)).2,
    (W.eq_plane _ (W.arcA_subset (-1) h2)).2] at h
  have h' := congrArg (fun z : (ℝ × ℝ × ℝ) × ℝ => z.1.1) (hinj (hV 1 h1).1 (hV (-1) h2).1 h)
  norm_num at h'

end General

/-- The Whitney disc of the plane and the bent plane in the model. -/
noncomputable def modelDisc :
    WhitneyDisc 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Space) sheet (bowl (-1))
      ((1, 0), (1, 0)) ((-1, 0), (-1, 0)) where
  toFun := id
  domain := univ
  stripA := OpenPartialHomeomorph.refl _
  stripB := OpenPartialHomeomorph.refl _
  isOpen_domain := isOpen_univ
  bigon_subset _ _ _ _ := mem_univ _
  isLocalDiffeomorphAt z _ := (Diffeomorph.refl 𝓘(ℝ, Space) Space ∞).isLocalDiffeomorph z
  exists_injOn := ⟨univ, isOpen_univ, fun _ _ => ⟨mem_univ _, mem_univ _⟩, injective_id.injOn⟩
  contMDiffOn_stripA := contMDiffOn_id
  contMDiffOn_stripA_symm := contMDiffOn_id
  contMDiffOn_stripB := contMDiffOn_id
  contMDiffOn_stripB_symm := contMDiffOn_id
  arcA_subset _ _ := mem_univ _
  arcB_subset _ _ := mem_univ _
  cornerA := ⟨rfl, rfl⟩
  cornerB := ⟨rfl, rfl⟩
  eq_plane _ _ := ⟨mem_univ _, rfl⟩
  eq_bentPlane _ _ := ⟨mem_univ _, by simp [bowl, sub_eq_add_neg]⟩

/-- Value: the plane and the bent plane of the model have a Whitney disc. -/
theorem nonempty_model : Nonempty (WhitneyDisc 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Space) sheet
    (bowl (-1)) ((1, 0), (1, 0)) ((-1, 0), (-1, 0))) :=
  ⟨modelDisc⟩

/-- Value: its core is the bigon of the Whitney model. -/
theorem core_modelDisc : modelDisc.core = bigon :=
  image_id _

/-- Value: the meetings paired in the model have opposite signs, whatever the orientations. -/
theorem intersectionSign_model (o₁ o₂ : _root_.Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ))))
    (o₃ : _root_.Orientation ℝ Space (Fin (finrank ℝ Space))) :
    Manifold.intersectionSign (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) o₁)
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) o₂)
          (Manifold.Orientation.ofModel 𝓘(ℝ, Space) o₃) sheet (bowl (-1)) (1, 0) (1, 0) ≠ 0 ∧
      Manifold.intersectionSign (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) o₁)
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) o₂)
          (Manifold.Orientation.ofModel 𝓘(ℝ, Space) o₃) sheet (bowl (-1)) (1, 0) (1, 0) +
        Manifold.intersectionSign (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) o₁)
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) o₂)
          (Manifold.Orientation.ofModel 𝓘(ℝ, Space) o₃) sheet (bowl (-1)) (-1, 0) (-1, 0) = 0 := by
  have hsheet : ∀ a, DifferentiableAt ℝ sheet a := fun a => by
    unfold sheet
    fun_prop
  have hbowl : ∀ b, DifferentiableAt ℝ (bowl (-1)) b := fun b => by
    unfold bowl
    fun_prop
  let e : Space ≃ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_prod])
  exact intersectionSign_add_eq_zero_of_det o₁ o₂ o₃ (by simp [sheet, bowl])
    (by simp [sheet, bowl]) (hsheet _) (hsheet _) (hbowl _) (hbowl _) e (det_sheet_bowl_mul_neg e)

/-- Points that do not meet are not paired: the corners must correspond. -/
theorem isEmpty_swapped : IsEmpty (WhitneyDisc 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Space) sheet
    (bowl (-1)) ((1, 0), (-1, 0)) ((-1, 0), (1, 0))) := by
  refine ⟨fun W => ?_⟩
  have h := congrArg (fun z : Space => z.1.1) (meeting W).1
  norm_num [sheet, bowl] at h

/-- Two meetings with one image have no Whitney disc. -/
theorem isEmpty_wrap : IsEmpty (WhitneyDisc 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Space) (wrap ∘ sheet)
    (wrap ∘ bowl (-1)) ((1, 0), (1, 0)) ((-1, 0), (-1, 0))) :=
  ⟨fun W => image_ne W wrap_corner⟩

/-- At a meeting where the second map is singular there is no Whitney disc. -/
theorem isEmpty_cubeNormal : IsEmpty (WhitneyDisc 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Space) sheet
    (cubeNormal ∘ bowl (-1)) ((1, 0), (1, 0)) ((-1, 0), (-1, 0))) := by
  refine ⟨fun W => ?_⟩
  set b : ℝ × ℝ := (1, 0)
  have hbW : b ∈ W.stripB.source := W.arcB_subset 1 ⟨by norm_num, le_rfl⟩
  obtain ⟨hzO, -⟩ := W.eq_bentPlane b hbW
  have hT := (W.isLocalDiffeomorphAt _ hzO).mfderivToContinuousLinearEquiv
    (by simp : (∞ : WithTop ℕ∞) ≠ 0) |>.injective
  rw [← ContinuousLinearEquiv.coe_coe,
    IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe] at hT
  simp only [mfderiv_eq_fderiv] at hT
  have hb : HasFDerivAt (fun b : ℝ × ℝ => (((b.1, 0, b.2), b.1 ^ 2 - 1) : Space))
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((0 : ℝ × ℝ →L[ℝ] ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ))).prod
          ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)) b := by
    refine (hasFDerivAt_fst.prodMk ((hasFDerivAt_const (0 : ℝ) b).prodMk
      hasFDerivAt_snd)).prodMk ?_
    exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := b)).pow 2).sub_const 1 |>.congr_fderiv
      (by ext <;> simp [b])
  have hΦ : DifferentiableAt ℝ W.toFun ((b.1, 0, b.2), b.1 ^ 2 - 1) :=
    ((W.isLocalDiffeomorphAt _ hzO).mdifferentiableAt (by simp)).differentiableAt
  have hσ : DifferentiableAt ℝ W.stripB b :=
    (((W.contMDiffOn_stripB b hbW).contMDiffAt
      (W.stripB.open_source.mem_nhds hbW)).mdifferentiableAt (by simp)).differentiableAt
  have hk : DifferentiableAt ℝ (cubeNormal ∘ bowl (-1)) (W.stripB b) := by
    refine (contDiff_cubeNormal.differentiable (by simp) _).comp _ ?_
    unfold bowl
    fun_prop
  have hd : fderiv ℝ ((cubeNormal ∘ bowl (-1)) ∘ W.stripB) b =
      fderiv ℝ (W.toFun ∘ fun b : ℝ × ℝ => (((b.1, 0, b.2), b.1 ^ 2 - 1) : Space)) b := by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [W.stripB.open_source.mem_nhds hbW] with c hc using (W.eq_bentPlane c hc).2
  rw [fderiv_comp b hk hσ, (hΦ.hasFDerivAt.comp b hb).fderiv] at hd
  -- the strip is parametrised with invertible differential, and the right side is injective
  have hL : Injective ((fderiv ℝ (cubeNormal ∘ bowl (-1)) (W.stripB b)).comp
      (fderiv ℝ W.stripB b)) := by
    rw [hd, ContinuousLinearMap.coe_comp]
    refine hT.comp fun u v huv => ?_
    exact Prod.ext (congrArg (fun z : Space => z.1.1) huv)
      (congrArg (fun z : Space => z.1.2.2) huv)
  have hsurj : Surjective (fderiv ℝ W.stripB b) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ W.stripB b).toLinearMap)).1
      (Injective.of_comp hL)
  obtain ⟨w, hw⟩ := hsurj ((0 : ℝ), (1 : ℝ))
  have h0 : fderiv ℝ (cubeNormal ∘ bowl (-1)) (W.stripB b) ((0 : ℝ), (1 : ℝ)) = 0 := by
    have hval : W.stripB b = (1, 0) := W.cornerB.1
    have hc : HasFDerivAt (cubeNormal ∘ bowl (-1))
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((0 : ℝ × ℝ →L[ℝ] ℝ).prod
          (0 : ℝ × ℝ →L[ℝ] ℝ))).prod ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)) (1, 0) := by
      refine (hasFDerivAt_fst.prodMk ((hasFDerivAt_const (0 : ℝ) _).prodMk ?_)).prodMk ?_
      · exact ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((1 : ℝ), (0 : ℝ)))).pow 3).congr_fderiv
          (by ext <;> simp)
      · exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((1 : ℝ), (0 : ℝ)))).pow 2).add_const _
          |>.congr_fderiv (by ext <;> simp)
    rw [hval, hc.fderiv]
    simp [Prod.ext_iff]
  have hw0 : w = 0 := hL (by
    rw [map_zero, ContinuousLinearMap.comp_apply, hw, h0])
  rw [hw0, map_zero] at hw
  simpa using congrArg Prod.snd hw

end TopologicalFour.WhitneyDiscTests
