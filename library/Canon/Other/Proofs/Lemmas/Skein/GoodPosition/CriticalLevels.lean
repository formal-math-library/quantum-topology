import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.CriticalLevels.Crossing
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.CriticalLevels.Induction
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.CriticalLevels.Morse
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.RegularLevels

/-!
# Invariance across critical levels

A value that is constant along admissible steps and takes the same on the elementary slices is
unchanged between any two levels of a band: the level is tilted to have non-degenerate critical
points only, and these are passed one at a time.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ι : Type*} [Finite ι] [DecidableEq ι] {b : ι → LevelBand F}
  {V : Type*} {hb : Pairwise (Disjoint on fun e => (b e).range)} {v : StatedTangle F → V}
  (hP : IsStepInvariant b v) (hS : IsSliceInvariant b v)
include hP hS

/-- **Invariance across levels**: a tangle admissible at two levels of a band has one value at
them. -/
theorem levelValue_eq_of_isAdmissible_update {e : ι} {α : StatedTangle F} {y y' : ℝ} (hyy : y < y')
    (h : IsAdmissible b (update (fun _ => 0) e y) α.strands)
    (h' : IsAdmissible b (update (fun _ => 0) e y') α.strands) :
    levelValue hb v (update (fun _ => 0) e y) α = levelValue hb v (update (fun _ => 0) e y') α := by
  obtain ⟨δ, hT, hA, hA', hM, e₁, e₂⟩ := exists_isMorseOn (hb := hb) (σ := α.state) hP
    α.isTangle_strands hyy h h'
  refine e₁.trans ((lineValue_eq_of_isMorseOn hP (fun γ hT z z' hz hz₁ hz₂ hreg => ?_)
    (fun γ hT z z' hz₁ hz₂ k₀ s₀ a κ ha hκ hst hcrit => ?_) hT hyy hA hA' hM).trans e₂.symm)
  · exact levelValue_eq_of_isTransverseAt hP hS hz
      (α := .ofStrands γ hT α.state) (by rw [StatedTangle.strands_ofStrands]; exact hz₁)
      (by rw [StatedTangle.strands_ofStrands]; exact hz₂)
      (by rw [StatedTangle.strands_ofStrands]; exact hreg)
  · exact lineValue_eq_of_standard hP hS hT hz₁ hz₂ ha hκ hst hcrit

/-- **Zero-level invariance**: constancy along steps and on the elementary slices suffices. -/
theorem isZeroLevelInvariant_of_isSliceInvariant : IsZeroLevelInvariant b hb v := by
  refine ⟨hP, fun e d σ α hd hσ h0 hd' => ?_⟩
  have hu : update (fun _ => (0 : ℝ)) e 0 = fun _ => 0 := update_eq_self e fun _ => (0 : ℝ)
  have hA : IsAdmissible b (update (fun _ => 0) e d) α.strands :=
    isAdmissible_lineLevels.2 ⟨fun i _ => h0 i, hd'⟩
  have hlev : ∀ i, (singleShift e σ i).toFun (update (fun _ => (0 : ℝ)) e d i) = 0 := fun i => by
    by_cases hi : i = e
    · subst hi; simp [singleShift, hσ]
    · simp [singleShift, hi, LevelShift.refl]
  have := levelValue_eq_of_isAdmissible_update (hb := hb) hP hS (e := e) (α := α) hd
    (by rwa [hu]) hA
  rw [hu, levelValue_zero hP h0, levelValue_eq hP hA _ hlev] at this
  exact this.symm

end Canon.Skein
