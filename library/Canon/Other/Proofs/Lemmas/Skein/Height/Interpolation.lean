import Canon.Other.Proofs.Lemmas.Skein.Height.Reparametrisation
import Canon.Other.Proofs.Lemmas.Skein.MapIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Skein.SkeinAlgebra

/-!
# Increasing changes of height act trivially

A thickening squeezed by an increasing change of height is isotopic to itself, by the convex
combinations with the identity, so an embedding of the thickening and its composite with the
squeeze induce one map of skein modules.

## Main results

* `Canon.Skein.map_comp_reparam`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {o : ManifoldOrientation I F} {o' : ManifoldOrientation J N} {R : Type*} [CommRing R] {A : Rˣ}
  {j : F × openUnitInterval → N}

/-- An embedding of the thickening and its composite with an increasing change of height induce
one map of skein modules. -/
theorem map_comp_reparam {G : ℝ → ℝ} (hs : ContDiff ℝ ∞ G) (hG : ∀ y, G y ∈ Ioo (0 : ℝ) 1)
    (hpos : ∀ y, 0 < deriv G y) (hj : ContMDiff (I.prod 𝓘(ℝ)) J ∞ j) (hji : Injective j)
    (hjo : IsOrientationPreserving (thickeningOrientation o) o' j)
    (hjd : ∀ p, Injective (mfderiv (I.prod 𝓘(ℝ)) J j p))
    (h₁ : ContMDiff (I.prod 𝓘(ℝ)) J ∞ (j ∘ reparam G hG)) (h₂ : Injective (j ∘ reparam G hG))
    (h₃ : IsOrientationPreserving (thickeningOrientation o) o' (j ∘ reparam G hG)) :
    SkeinModule.map R A h₁ h₂ h₃ = SkeinModule.map R A hj hji hjo := by
  let K : ℝ → ℝ → ℝ := fun s y =>
    Real.sigmoid y + Real.smoothTransition s * (G y - Real.sigmoid y)
  have hKmem : ∀ s y, K s y ∈ Ioo (0 : ℝ) 1 := fun s y => by
    have := convex_Ioo (0 : ℝ) 1 ⟨Real.sigmoid_pos y, Real.sigmoid_lt_one y⟩ (hG y)
      (sub_nonneg.2 (Real.smoothTransition.le_one s)) (Real.smoothTransition.nonneg s) (by ring)
    convert this using 1
    simp only [K, smul_eq_mul]
    ring
  have hKs : ContDiff ℝ ∞ fun q : ℝ × ℝ => K q.1 q.2 :=
    ((contDiff_sigmoid.of_le le_top).comp contDiff_snd).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        ((hs.comp contDiff_snd).sub ((contDiff_sigmoid.of_le le_top).comp contDiff_snd)))
  have hKs' : ∀ s, ContDiff ℝ ∞ (K s) := fun s => hKs.comp (contDiff_const.prodMk contDiff_id)
  have hKd : ∀ s y, 0 < deriv (K s) y := fun s y => by
    have hg := (Real.hasDerivAt_sigmoid y)
    have hd : HasDerivAt (K s) (Real.sigmoid y * (1 - Real.sigmoid y) +
        Real.smoothTransition s * (deriv G y - Real.sigmoid y * (1 - Real.sigmoid y))) y :=
      hg.add ((((hs.differentiable (by simp)) y).hasDerivAt.sub hg).const_mul _)
    rw [hd.deriv]
    have h0 : 0 < Real.sigmoid y * (1 - Real.sigmoid y) :=
      mul_pos (Real.sigmoid_pos y) (sub_pos.2 (Real.sigmoid_lt_one y))
    rcases (Real.smoothTransition.le_one s).lt_or_eq with h | h
    · nlinarith [hpos y, Real.smoothTransition.nonneg s]
    · rw [h]; linarith [hpos y]
  have hend : ∀ (s : ℝ) (p : F × openUnitInterval), K s (lineHeight p.2) = (p.2 : ℝ) +
      Real.smoothTransition s * (G (lineHeight p.2) - (p.2 : ℝ)) := fun s p => by
    have h : Real.sigmoid (lineHeight p.2) = (p.2 : ℝ) := by
      rw [← coe_lineHeight_symm, lineHeight.symm_apply_apply]
    simp only [K, h]
  have hG0 : (fun p => j (reparam (K 0) (hKmem 0) p)) = j := funext fun p =>
    congrArg j (Prod.ext rfl (Subtype.ext ((hend 0 p).trans
      (by rw [Real.smoothTransition.zero_of_nonpos le_rfl]; ring))))
  have hG1 : (fun p => j (reparam (K 1) (hKmem 1) p)) = j ∘ reparam G hG := funext fun p =>
    congrArg j (Prod.ext rfl (Subtype.ext ((hend 1 p).trans
      (by rw [Real.smoothTransition.one_of_one_le le_rfl]; simp [reparam]))))
  refine (SkeinModule.map_eq_of_family (R := R) (A := A)
    (hj.comp (contMDiff_reparam (I := I) (F := F) hKs hKmem))
    (fun s => hji.comp (injective_reparam (hKmem s) (strictMono_of_deriv_pos (hKd s)).injective))
    (fun s p => ?_) hG0 hG1 hj h₁ hji h₂ hjo h₃).symm
  show Injective (mfderiv _ _ (j ∘ reparam (K s) (hKmem s)) p)
  have hr : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞
      (reparam (K s) (hKmem s) : F × openUnitInterval → _) :=
    (contMDiff_reparam (I := I) (F := F) hKs hKmem).comp (contMDiff_const.prodMk contMDiff_id)
  rw [mfderiv_comp p (hj.mdifferentiableAt (by simp)) (hr.mdifferentiableAt (by simp))]
  exact (hjd _).comp
    (isOrientationPreserving_reparam o (hKs' s) (hKmem s) (hKd s) p).bijective.injective

end Canon.Skein

end
