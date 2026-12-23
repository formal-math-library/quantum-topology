/-
Tests for regular homotopies.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Published.Geometry.EmbeddingIsotopy.Sanity
import Canon.Published3.Knot.FramedRegularHomotopy
import Canon.Published3.Manifold.RegularHomotopy
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Tests for regular homotopies

* The constant family is a regular homotopy exactly for an immersion, and backwards a regular
  homotopy is one again.
* An isotopy of embeddings is a regular homotopy, and so are the curves of a regular homotopy of
  framed curves.
* The flat line in the plane is deformed to the line with a hump.
* No regular homotopy in the line leads from the identity of an interval to the reflection.
-/

namespace Published3.RegularHomotopySanity

open Set Function
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {s : Set X}

/-- The constant family is a regular homotopy exactly for a smooth immersion. -/
theorem isRegularHomotopyOn_const_iff (f : X → M) : IsRegularHomotopyOn J I s (fun _ => f) ↔
    ContMDiffOn J I ∞ f s ∧ ∀ x ∈ s, Injective (mfderivWithin J I f s x) :=
  ⟨fun h => ⟨h.contMDiffOn.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      fun _ hx => ⟨⟨zero_le_one, le_rfl⟩, hx⟩, h.injective_mfderivWithin 1 ⟨zero_le_one, le_rfl⟩⟩,
    fun h => ⟨h.1.comp contMDiffOn_snd fun _ hp => hp.2, fun _ _ => h.2⟩⟩

/-- Backwards a regular homotopy is a regular homotopy again. -/
theorem IsRegularHomotopyOn.symm {F : ℝ → X → M} (h : IsRegularHomotopyOn J I s F) :
    IsRegularHomotopyOn J I s fun t => F (1 - t) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  refine ⟨h.contMDiffOn.comp (f := fun p : ℝ × X => (1 - p.1, p.2)) ?_
    fun p hp => ⟨hmem _ hp.1, hp.2⟩, fun t ht => h.injective_mfderivWithin _ (hmem t ht)⟩
  exact (((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk
    contMDiff_snd).contMDiffOn

end General

/-- An isotopy of embeddings of manifolds without boundary is a regular homotopy. -/
theorem isRegularHomotopyOn_of_isEmbeddingIsotopy {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {X M : Type*}
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace M]
    [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M] {F : ℝ → X → M}
    (h : Published.Geometry.IsEmbeddingIsotopy 𝓘(ℝ, E) 𝓘(ℝ, E')
      fun p : X × unitInterval => F p.2 p.1) :
    IsRegularHomotopyOn 𝓘(ℝ, E) 𝓘(ℝ, E') univ F :=
  have h' := (Published.Geometry.EmbeddingIsotopySanity.isEmbeddingIsotopy_iff_family F).1 h
  ⟨h'.1, fun t ht x _ => by
    rw [mfderivWithin_univ]
    exact (h'.2 t ht).isImmersion.injective_mfderiv (by simp) x⟩

section Vector

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- In vector spaces a regular homotopy is a smooth family of maps with injective derivatives. -/
theorem isRegularHomotopyOn_iff (s : Set E) (F : ℝ → E → E') :
    IsRegularHomotopyOn 𝓘(ℝ, E) 𝓘(ℝ, E') s F ↔ ContDiffOn ℝ ∞ (uncurry F) (Icc 0 1 ×ˢ s) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ s, Injective (fderivWithin ℝ (F t) s x) := by
  have hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') ∞ (uncurry F) (Icc 0 1 ×ˢ s) ↔
      ContDiffOn ℝ ∞ (uncurry F) (Icc 0 1 ×ˢ s) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiffOn_iff_contDiffOn
  refine ⟨fun h => ⟨hsmooth.1 h.1, fun t ht x hx => ?_⟩,
    fun h => ⟨hsmooth.2 h.1, fun t ht x hx => ?_⟩⟩
  · rw [← mfderivWithin_eq_fderivWithin]
    exact h.2 t ht x hx
  · rw [mfderivWithin_eq_fderivWithin]
    exact h.2 t ht x hx

/-- The curves of a regular homotopy of framed closed curves form a regular homotopy. -/
theorem FramedCurve.isRegularHomotopyOn {Γ W : ℝ → ℝ → E} (h : FramedCurve.IsRegularHomotopy Γ W) :
    IsRegularHomotopyOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) univ Γ :=
  (isRegularHomotopyOn_iff _ _).2 ⟨h.contDiff_curve.contDiffOn, fun t _ x _ => by
    rw [fderivWithin_univ]
    intro v w hvw
    rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv] at hvw
    exact smul_left_injective ℝ ((h.linearIndependent t x).ne_zero 0) hvw⟩

end Vector

/-- Example: the flat line in the plane is deformed to the line with a hump, `x ↦ (x, φ x)`. -/
theorem isRegularHomotopyOn_hump {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    IsRegularHomotopyOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) univ fun t x => (x, t * φ x) := by
  refine (isRegularHomotopyOn_iff _ _).2 ⟨?_, fun t _ x _ => ?_⟩
  · exact (contDiff_snd.prodMk (contDiff_fst.mul (hφ.comp contDiff_snd))).contDiffOn
  · rw [fderivWithin_univ]
    have hd : HasFDerivAt (fun x => (x, t * φ x))
        ((ContinuousLinearMap.id ℝ ℝ).prod (t • fderiv ℝ φ x)) x :=
      (hasFDerivAt_id x).prodMk ((hφ.differentiable (by simp) x).hasFDerivAt.const_mul t)
    rw [hd.fderiv]
    exact fun v w h => congrArg Prod.fst h

/-- A regular homotopy of the unit interval in the line keeps its direction. -/
theorem derivWithin_pos_of_isRegularHomotopyOn {F : ℝ → ℝ → ℝ}
    (h : IsRegularHomotopyOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Icc 0 1) F) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (h0 : 0 < derivWithin (F 0) (Icc 0 1) x) : 0 < derivWithin (F 1) (Icc 0 1) x := by
  obtain ⟨hs, hi⟩ := (isRegularHomotopyOn_iff _ _).1 h
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc one_pos)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (F t) (Icc 0 1) x =
      fderivWithin ℝ (uncurry F) (Icc 0 1 ×ˢ Icc 0 1) (t, x) (0, 1) := fun t ht => by
    have h1 := (hs.differentiableOn (by simp) (t, x) ⟨ht, hx⟩).hasFDerivWithinAt.comp x
      (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt fun y hy => ⟨ht, hy⟩
    exact (h1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos x hx)).trans (by simp)
  have hc : ContinuousOn (fun t => derivWithin (F t) (Icc 0 1) x) (Icc 0 1) := by
    refine ContinuousOn.congr ?_ hd
    exact ((hs.continuousOn_fderivWithin hu (by simp)).comp (by fun_prop)
      fun t ht => ⟨ht, hx⟩).clm_apply continuousOn_const
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (F t) (Icc 0 1) x ≠ 0 := fun t ht h' => by
    refine one_ne_zero (hi t ht x hx (a₁ := (1 : ℝ)) (a₂ := 0) ?_)
    rw [map_zero]
    exact h'
  by_contra h1
  obtain ⟨t, ht, h2⟩ := intermediate_value_Icc' zero_le_one hc
    (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 h1, h0.le⟩)
  exact hne t ht h2

/-- No regular homotopy in the line leads from the identity of the unit interval to its
reflection. -/
theorem not_exists_reflection : ¬ ∃ F : ℝ → ℝ → ℝ,
    IsRegularHomotopyOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Icc 0 1) F ∧ EqOn (F 0) id (Icc 0 1) ∧
      EqOn (F 1) (fun x => 1 - x) (Icc 0 1) := by
  rintro ⟨F, hF, h0, h1⟩
  have hx : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hd := derivWithin_pos_of_isRegularHomotopyOn hF hx (by
    rw [derivWithin_congr h0 (h0 hx), derivWithin_id _ _ (uniqueDiffOn_Icc one_pos 0 hx)]
    exact one_pos)
  rw [derivWithin_congr h1 (h1 hx), ((hasDerivAt_id' (0 : ℝ)).const_sub 1).hasDerivWithinAt
    |>.derivWithin (uniqueDiffOn_Icc one_pos 0 hx)] at hd
  norm_num at hd

end Published3.RegularHomotopySanity
