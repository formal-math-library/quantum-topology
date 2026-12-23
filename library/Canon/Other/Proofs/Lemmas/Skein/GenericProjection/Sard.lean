import Canon.Other.Proofs.Lemmas.Skein.Homotopy.NullSets
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.Bases

/-!
# Parametric transversality

Let `Φ` be a map of a product of a space of parameters `P` and a space `X` into `Y`, whose
derivative along `P` is onto at its zeros. Then the parameters at which some zero has a derivative
along `X` that is not onto form a null set: near a zero the zeros are parametrised by the kernel
of the derivative, and these parameters are critical values of the projection to `P`.
-/

noncomputable section

open MeasureTheory Module Set Filter Function
open scoped Topology ContDiff

namespace Canon.Skein

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Near one zero at which the derivative along the parameters is onto, the parameters of zeros
with a derivative along `X` that is not onto form a null set. -/
theorem exists_nhds_null_fst_image (hdim : finrank ℝ X ≤ finrank ℝ Y) {Φ : P × X → Y}
    {z : P × X} (hf : ContDiffAt ℝ 1 Φ z)
    (hP : Surjective ((fderiv ℝ Φ z).comp (ContinuousLinearMap.inl ℝ P X))) :
    ∃ V ∈ 𝓝 z, μ (Prod.fst '' {w ∈ V | Φ w = 0 ∧
      Surjective ((fderiv ℝ Φ w).comp (ContinuousLinearMap.inl ℝ P X)) ∧
      ¬Surjective ((fderiv ℝ Φ w).comp (ContinuousLinearMap.inr ℝ P X))}) = 0 := by
  set D := fderiv ℝ Φ z with hD
  have hDs : Surjective D := fun y => let ⟨a, ha⟩ := hP y; ⟨(a, 0), ha⟩
  set K := LinearMap.ker D.toLinearMap
  obtain ⟨π, hπ⟩ : K.ClosedComplemented := D.ker_closedComplemented_of_finiteDimensional_range
  have hdimK : finrank ℝ K + finrank ℝ Y = finrank ℝ P + finrank ℝ X := by
    rw [← finrank_prod (M := P) (M' := X) (R := ℝ),
      ← D.toLinearMap.finrank_range_add_finrank_ker,
      LinearMap.range_eq_top.2 hDs, finrank_top, add_comm]
  let H : P × X → Y × K := fun w => (Φ w, π w)
  have hinj : Injective (D.prod π) := (injective_iff_map_eq_zero _).2 fun w hw => by
    have h1 : D w = 0 := congrArg Prod.fst hw
    have h2 : π w = 0 := congrArg Prod.snd hw
    have := hπ ⟨w, h1⟩
    rw [h2] at this
    exact (congrArg Subtype.val this).symm
  let e : (P × X) ≃L[ℝ] Y × K := ((D.prod π).toLinearMap.linearEquivOfInjective hinj
    (by simp only [finrank_prod]; omega)).toContinuousLinearEquiv
  have he : (e : P × X →L[ℝ] Y × K) = D.prod π := ContinuousLinearMap.ext fun w => rfl
  have hH : ContDiffAt ℝ 1 H z := hf.prodMk π.contDiff.contDiffAt
  have hH' : ∀ w, DifferentiableAt ℝ Φ w → HasFDerivAt H ((fderiv ℝ Φ w).prod π) w := fun w hw =>
    hw.hasFDerivAt.prodMk π.hasFDerivAt
  have hHz : HasFDerivAt H (e : P × X →L[ℝ] Y × K) z := by
    rw [he]; exact hH' z (hf.differentiableAt (by simp))
  let h := hH.toOpenPartialHomeomorph H hHz (by simp)
  have hev : ∀ᶠ w in 𝓝 z, w ∈ h.source ∧ ContDiffAt ℝ 1 Φ w ∧
      (fderiv ℝ Φ w).prod π ∈
        range ((↑) : ((P × X) ≃L[ℝ] Y × K) → P × X →L[ℝ] Y × K) := by
    refine Eventually.and (h.open_source.mem_nhds
      (hH.mem_toOpenPartialHomeomorph_source hHz (by simp))) ((hf.eventually (by simp)).and ?_)
    have hc : ContinuousAt (fun w => (fderiv ℝ Φ w).prod π) z :=
      ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt).comp
        (f := fun w => (fderiv ℝ Φ w, π))
        ((hf.fderiv_right (m := 0) (by simp)).continuousAt.prodMk continuousAt_const)
    exact hc.eventually_mem (ContinuousLinearEquiv.isOpen.mem_nhds ⟨e, he⟩)
  refine ⟨_, hev, measure_mono_null (t := (fun k : K => (h.symm (0, k)).1) ''
    {k | ∃ w, (w ∈ h.source ∧ ContDiffAt ℝ 1 Φ w ∧
      (fderiv ℝ Φ w).prod π ∈
        range ((↑) : ((P × X) ≃L[ℝ] Y × K) → P × X →L[ℝ] Y × K)) ∧
      Φ w = 0 ∧ k = π w ∧ Surjective ((fderiv ℝ Φ w).comp (ContinuousLinearMap.inl ℝ P X)) ∧
      ¬Surjective ((fderiv ℝ Φ w).comp (ContinuousLinearMap.inr ℝ P X))}) ?_ ?_⟩
  · rintro _ ⟨w, ⟨hw, h0, hs, hns⟩, rfl⟩
    refine ⟨π w, ⟨w, hw, h0, rfl, hs, hns⟩, ?_⟩
    show (h.symm (0, π w)).1 = w.1
    rw [show ((0 : Y), π w) = h w from Prod.ext h0.symm rfl, h.left_inv hw.1]
  · have key : ∀ k, ∀ w : P × X, w ∈ h.source → ContDiffAt ℝ 1 Φ w →
        ∀ g : (P × X) ≃L[ℝ] Y × K, (g : P × X →L[ℝ] Y × K) = (fderiv ℝ Φ w).prod π →
        Φ w = 0 → k = π w →
        HasFDerivAt (fun k : K => (h.symm (0, k)).1)
          ((ContinuousLinearMap.fst ℝ P X).comp ((g.symm : Y × K →L[ℝ] P × X).comp
            (ContinuousLinearMap.inr ℝ Y K))) k := by
      rintro _ w hws hwd g hg h0 rfl
      have e0 : ((0 : Y), π w) = h w := Prod.ext h0.symm rfl
      have hs : h.symm ((0 : Y), π w) = w := by rw [e0, h.left_inv hws]
      have hsym : HasFDerivAt h.symm (g.symm : Y × K →L[ℝ] P × X) ((0 : Y), π w) := by
        refine h.hasFDerivAt_symm (e0 ▸ h.map_source hws) ?_
        rw [hs, hg]
        exact hH' w (hwd.differentiableAt (by simp))
      exact hasFDerivAt_fst.comp (π w) (hsym.comp (π w) (hasFDerivAt_prodMk_right (0 : Y) (π w)))
    refine null_image_of_not_surjective μ (by omega) _ (fun k hk => ?_) fun k hk => ?_
    · obtain ⟨w, ⟨hws, hwd, g, hg⟩, h0, hkw, -, -⟩ := hk
      exact (key k w hws hwd g hg h0 hkw).differentiableAt
    · obtain ⟨w, ⟨hws, hwd, g, hg⟩, h0, hkw, hs, hns⟩ := hk
      rw [(key k w hws hwd g hg h0 hkw).fderiv]
      intro hsurj
      refine hns fun y => ?_
      obtain ⟨a, ha⟩ := hs y
      obtain ⟨c, hc⟩ := hsurj a
      set v := g.symm ((0 : Y), c) with hv
      have hv1 : v.1 = a := hc
      have hv0 : fderiv ℝ Φ w v = 0 := by
        have e1 : (g : P × X →L[ℝ] Y × K) v = (0, c) := g.apply_symm_apply _
        rw [hg] at e1
        exact congrArg Prod.fst e1
      have hsplit : v = ((a, 0) : P × X) + (0, v.2) := Prod.ext (by simp [hv1]) (by simp)
      rw [hsplit, map_add] at hv0
      refine ⟨-v.2, ?_⟩
      change fderiv ℝ Φ w (0, -v.2) = y
      rw [← ha, show ((0, -v.2) : P × X) = -(0, v.2) by simp, map_neg]
      exact neg_eq_of_add_eq_zero_left hv0

/-- Parametric transversality: if the derivative along the parameters is onto at every zero in
`s`, the parameters that have a zero in `s` with a derivative along `X` that is not onto form a
null set. -/
theorem null_setOf_exists_not_surjective (hdim : finrank ℝ X ≤ finrank ℝ Y) {Φ : P × X → Y}
    {s : Set (P × X)} (hf : ∀ w ∈ s, Φ w = 0 → ContDiffAt ℝ 1 Φ w)
    (hP : ∀ w ∈ s, Φ w = 0 → Surjective ((fderiv ℝ Φ w).comp (ContinuousLinearMap.inl ℝ P X))) :
    μ {θ | ∃ x, (θ, x) ∈ s ∧ Φ (θ, x) = 0 ∧
      ¬Surjective ((fderiv ℝ Φ (θ, x)).comp (ContinuousLinearMap.inr ℝ P X))} = 0 := by
  classical
  set S := {w ∈ s | Φ w = 0}
  choose V hV hVnull using fun w : S => exists_nhds_null_fst_image μ hdim (hf w w.2.1 w.2.2)
    (hP w w.2.1 w.2.2)
  let f : P × X → Set (P × X) := fun w => if hw : w ∈ S then V ⟨w, hw⟩ else univ
  obtain ⟨T, hTS, hT, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := f) (s := S)
    fun w hw => by simp only [f, dif_pos hw]; exact mem_nhdsWithin_of_mem_nhds (hV ⟨w, hw⟩)
  have : Countable T := hT.to_subtype
  refine measure_mono_null (fun θ ⟨x, hs, h0, hns⟩ => ?_)
    (measure_iUnion_null fun w : T => hVnull ⟨w, hTS w.2⟩)
  obtain ⟨w, hwT, hw⟩ := mem_iUnion₂.1 (hcover (show (θ, x) ∈ S from ⟨hs, h0⟩))
  refine mem_iUnion.2 ⟨⟨w, hwT⟩, (θ, x), ⟨?_, h0, hP _ hs h0, hns⟩, rfl⟩
  simpa only [f, dif_pos (hTS hwT)] using hw

end Canon.Skein

end
