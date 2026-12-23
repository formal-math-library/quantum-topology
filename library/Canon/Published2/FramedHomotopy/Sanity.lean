/-
Tests for the homotopy of framed links relative to some components.
-/
import Canon.Published2.FramedHomotopy
import Canon.Skein.FramedLink
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Tests for the homotopy of framed links

* Isotopic framed links are homotopic.
* A component of a framed link in a vector space can be translated, whatever it passes through.
* The components relative to which the homotopy is taken are the same at both ends.
* The centre lines of homotopic framed links are homotopic closed curves.
* Immersion matters: in the plane an annulus is not homotopic to the same annulus with its two edges
  exchanged.
-/

namespace Published2.FramedHomotopy.Sanity

open Set
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An isotopy of framed links is a homotopy. -/
theorem framedHomotopic_of_isotopy {n : ℕ} {F : ℝ → Fin n → ℝ × ℝ → M}
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun x : ℝ × ℝ × ℝ => F x.1 i x.2)
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, Skein.IsBandFamily I (F u)) : FramedHomotopic I ∅ (F 0) (F 1) :=
  .rel _ _ ⟨F, hF, fun u hu => (hb u hu).2.1, fun u hu i s t ht =>
    ⟨(hb u hu).2.2.2.2 i s t ht, (hb u hu).2.2.1 i s t ht⟩, by simp, rfl, rfl⟩

/-- The components relative to which the homotopy is taken are the same at both ends. -/
theorem eq_of_mem {ι : Type*} {S : Set ι} {b b' : ι → ℝ × ℝ → M} (h : FramedHomotopic I S b b')
    {i : ι} (hi : i ∈ S) : b i = b' i := by
  induction h with
  | rel b b' h =>
    obtain ⟨F, -, -, -, hS, -, rfl⟩ := h
    exact (hS 1 (right_mem_Icc.2 zero_le_one) i hi).symm
  | refl b => rfl
  | symm b b' _ ih => exact ih.symm
  | trans b b' b'' _ _ ih ih' => exact ih.trans ih'

/-- A component of a framed link in a vector space can be translated relative to the others,
whatever it passes through. -/
theorem framedHomotopic_translate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    {b : Fin n → ℝ × ℝ → V} (hb : Skein.IsBandFamily 𝓘(ℝ, V) b) (j : Fin n) (v : V) :
    FramedHomotopic 𝓘(ℝ, V) {i | i ≠ j} b (Function.update b j fun x => b j x + v) := by
  classical
  refine .rel _ _ ⟨fun u i x => b i x + u • (if i = j then v else 0), fun i => ?_,
    fun u _ i s t => ?_, fun u _ i s t ht => ⟨BoundarylessManifold.isInteriorPoint, ?_⟩,
    fun u _ i hi => ?_, ?_, ?_⟩
  · rw [contMDiff_iff_contDiff]
    exact ((contMDiff_iff_contDiff.1 (hb.1 i)).comp contDiff_snd).add
      (contDiff_fst.smul contDiff_const)
  · dsimp only
    rw [hb.2.1]
  · have h := hb.2.2.1 i s t ht
    rw [mfderiv_eq_fderiv] at h ⊢
    rwa [fderiv_add_const]
  · ext x
    simp [show i ≠ j from hi]
  · simp
  · ext i x
    rcases eq_or_ne i j with rfl | hi
    · simp
    · simp [hi]

/-- The centre lines of homotopic framed links are homotopic closed curves. -/
theorem homotopic_centreLine {ι : Type*} {S : Set ι} {b b' : ι → ℝ × ℝ → M}
    (h : FramedHomotopic I S b b') (i : ι) {c c' : C(AddCircle (1 : ℝ), M)}
    (hc : ∀ s : ℝ, c s = b i (s, 0)) (hc' : ∀ s : ℝ, c' s = b' i (s, 0)) : c.Homotopic c' := by
  have huniq : ∀ {b : ι → ℝ × ℝ → M} {c c' : C(AddCircle (1 : ℝ), M)},
      (∀ s : ℝ, c s = b i (s, 0)) → (∀ s : ℝ, c' s = b i (s, 0)) → c = c' := by
    intro b c c' h h'
    ext x
    induction x using QuotientAddGroup.induction_on with
    | H s => exact (h s).trans (h' s).symm
  have key : b = b' ∨ ∃ c c' : C(AddCircle (1 : ℝ), M), (∀ s : ℝ, c s = b i (s, 0)) ∧
      (∀ s : ℝ, c' s = b' i (s, 0)) ∧ c.Homotopic c' := by
    clear hc hc'
    induction h with
    | rel b b' h =>
      obtain ⟨F, hF, hper, -, -, rfl, rfl⟩ := h
      have hp : ∀ u : unitInterval, Function.Periodic (fun s => F u i (s, 0)) 1 := fun u s =>
        hper u u.2 i s 0
      have hq : IsOpenQuotientMap
          (Prod.map id ((↑) : ℝ → AddCircle (1 : ℝ)) : unitInterval × ℝ → _) :=
        .prodMap .id QuotientAddGroup.isOpenQuotientMap_mk
      have hH : Continuous fun x : unitInterval × AddCircle (1 : ℝ) => (hp x.1).lift x.2 := by
        rw [hq.isQuotientMap.continuous_iff]
        exact (hF i).continuous.comp (f := fun x : unitInterval × ℝ => ((x.1 : ℝ), x.2, (0 : ℝ)))
          (by fun_prop)
      exact Or.inr ⟨⟨fun x => (hp 0).lift x, hH.comp (.prodMk_right (0 : unitInterval))⟩,
        ⟨fun x => (hp 1).lift x, hH.comp (.prodMk_right (1 : unitInterval))⟩,
        fun s => rfl, fun s => rfl, ⟨⟨⟨_, hH⟩, fun x => rfl, fun x => rfl⟩⟩⟩
    | refl b => exact Or.inl rfl
    | symm b b' _ ih =>
      rcases ih with rfl | ⟨c, c', h, h', hcc⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨c', c, h', h, hcc.symm⟩
    | trans b b' b'' _ _ ih ih' =>
      rcases ih with rfl | ⟨c, c', h, h', hcc⟩
      · exact ih'
      · rcases ih' with rfl | ⟨d, d', k, k', hdd⟩
        · exact Or.inr ⟨c, c', h, h', hcc⟩
        · exact Or.inr ⟨c, d', h, k', hcc.trans (huniq h' k ▸ hdd)⟩
  rcases key with rfl | ⟨d, d', hd, hd', hdd⟩
  · rw [huniq hc hc']
  · rwa [huniq hc hd, huniq hc' hd']

/-- In the plane a homotopy preserves the sense in which an annulus is parametrised. -/
theorem sign_det_eq {ι : Type*} {S : Set ι} {b b' : ι → ℝ × ℝ → ℝ × ℝ}
    (h : FramedHomotopic 𝓘(ℝ, ℝ × ℝ) S b b') (i : ι) :
    SignType.sign (fderiv ℝ (b i) (0, 0)).det = SignType.sign (fderiv ℝ (b' i) (0, 0)).det := by
  induction h with
  | rel b b' h =>
    obtain ⟨F, hF, -, hinj, -, rfl, rfl⟩ := h
    have hf := contMDiff_iff_contDiff.1 (hF i)
    have hd : ∀ u, fderiv ℝ (F u i) (0, 0) =
        (fderiv ℝ (fun x : ℝ × ℝ × ℝ => F x.1 i x.2) (u, 0, 0)).comp
          (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) := fun u => by
      have h1 := ((hf.differentiable (by simp)) (u, 0, 0)).hasFDerivAt.comp (0, 0)
        (hasFDerivAt_prodMk_right u ((0, 0) : ℝ × ℝ))
      exact h1.fderiv
    have hcont : Continuous fun u => (fderiv ℝ (F u i) (0, 0)).det := by
      simp only [hd]
      exact ContinuousLinearMap.continuous_det.comp
        (((hf.continuous_fderiv (by simp)).comp (by fun_prop)).clm_comp continuous_const)
    have hne : ∀ u ∈ Icc (0 : ℝ) 1, (fderiv ℝ (F u i) (0, 0)).det ≠ 0 := fun u hu h0 => by
      have h1 := (hinj u hu i 0 0 (by simp)).2
      rw [mfderiv_eq_fderiv] at h1
      exact (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne' (LinearMap.ker_eq_bot.2 h1)
    have hiv : (0 : ℝ) ∉ (fun u => (fderiv ℝ (F u i) (0, 0)).det) '' Icc 0 1 := by
      rintro ⟨u, hu, h0⟩
      exact hne u hu h0
    rcases lt_or_gt_of_ne (hne 0 (left_mem_Icc.2 zero_le_one)) with h0 | h0 <;>
      rcases lt_or_gt_of_ne (hne 1 (right_mem_Icc.2 zero_le_one)) with h1 | h1
    · rw [sign_neg h0, sign_neg h1]
    · exact (hiv (intermediate_value_Icc zero_le_one hcont.continuousOn ⟨h0.le, h1.le⟩)).elim
    · exact (hiv (intermediate_value_Icc' zero_le_one hcont.continuousOn ⟨h1.le, h0.le⟩)).elim
    · rw [sign_pos h0, sign_pos h1]
  | refl b => rfl
  | symm b b' _ ih => exact ih.symm
  | trans b b' b'' _ _ ih ih' => exact ih.trans ih'

/-- In the plane an annulus is not homotopic to the same annulus with its two edges exchanged. -/
theorem not_framedHomotopic_flip {ι : Type*} {S : Set ι} {b : ι → ℝ × ℝ → ℝ × ℝ} {i : ι}
    (hb : DifferentiableAt ℝ (b i) (0, 0)) (hi : Function.Injective (fderiv ℝ (b i) (0, 0))) :
    ¬ FramedHomotopic 𝓘(ℝ, ℝ × ℝ) S b fun i x => b i (x.1, -x.2) := by
  intro h
  let J : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.id ℝ ℝ).prodMap (-ContinuousLinearMap.id ℝ ℝ)
  have hJ : J.det = -1 := by
    simp only [J, ContinuousLinearMap.det, ContinuousLinearMap.coe_prodMap,
      ContinuousLinearMap.coe_id, ContinuousLinearMap.toLinearMap_neg]
    rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, ← neg_one_smul ℝ, LinearMap.det_smul]
    simp
  have hd : fderiv ℝ (fun x => b i (x.1, -x.2)) (0, 0) = (fderiv ℝ (b i) (0, 0)).comp J := by
    have h0 : HasFDerivAt (b i) (fderiv ℝ (b i) (0, 0)) (J (0, 0)) := by
      simpa [J] using hb.hasFDerivAt
    exact (h0.comp (0, 0) J.hasFDerivAt).fderiv
  have hs := sign_det_eq h i
  have hne : (fderiv ℝ (b i) (0, 0)).det ≠ 0 := fun h0 =>
    (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne' (LinearMap.ker_eq_bot.2 hi)
  have hcomp : ((fderiv ℝ (b i) (0, 0)).comp J).det = -(fderiv ℝ (b i) (0, 0)).det := by
    rw [← mul_neg_one, ← hJ]
    exact LinearMap.det_comp _ _
  rw [hd, hcomp, Left.sign_neg] at hs
  rcases lt_or_gt_of_ne hne with h0 | h0
  · simp [sign_neg h0] at hs
  · simp [sign_pos h0] at hs

end Published2.FramedHomotopy.Sanity
