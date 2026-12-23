import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Variation.Flux
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Variation.LocalFamily
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Complex
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.StripSign

/-!
# Families of deformed gauges along the segments of the strip

Along the segment from the complete structure to a parameter `v` the lifts of the holonomies on a
branch `a` of the meridian vary smoothly, and on an even branch `b` of the longitude the cusp
translations act on `(1, 0)` by the exponentials of the periods.  So near each point of the
segment there is a family of deformed gauges, and by the variation formula the derivative of its
integral is `U dW - W dU`.

## Main results

* `WRT.FigureEightAsymptotics.exists_branchLift`
* `WRT.FigureEightAsymptotics.hasGaugeFamilies`
-/

noncomputable section

open Complex Matrix Set
open scoped Real ContDiff MatrixGroups

namespace WRT.FigureEightAsymptotics

open Hyperbolic VolumeConjecture.Expansion
open Canon.UpperHalfSpace3.FigureEight (figureEightGroup toGroup cuspShift exists_abelianisation)
open Canon.UpperHalfSpace3.FigureEight.Surgery
open SpineCalculus.InfinitesimalRigidity (cuspTranslation IsCuspSystem)

/-- **The lift on a branch of the meridian**: the lift times the character that is `(-1) ^ a` on
the meridian and `1` on the longitude. -/
theorem exists_branchLift (a : ℤ) :
    ∃ L : ℂ → (complementGroup →* SL(2, ℂ)), ∀ v ∈ strip,
      (∀ x, moebius (L v x) = stripHolonomy v x) ∧
      (∀ x i j, DifferentiableOn ℂ (fun v => (L v x : Matrix (Fin 2) (Fin 2) ℂ) i j) strip) ∧
      ∀ n j : ℤ, L v (otherElement.symm (toGroup (cuspShift n j))) 1 0 = 0 ∧
        L v (otherElement.symm (toGroup (cuspShift n j))) 0 0 =
          exp (n * meridianPeriod a v) * (-exp v) ^ j := by
  obtain ⟨χ, hχ⟩ := exists_abelianisation
  set s : complementGroup →* SL(2, ℂ) :=
    ((zpowersHom SL(2, ℂ) ((-1) ^ a)).comp χ).comp otherElement.toMonoidHom with hs
  have hc : ∀ x A, Commute (s x) A := fun x A => by
    simp only [hs, MonoidHom.comp_apply, zpowersHom_apply, ← _root_.zpow_mul]
    exact (Commute.neg_one_left A).zpow_left _
  refine ⟨fun v => MonoidHom.mk' (fun x => s x * stripLift v (otherElement x)) fun x y => by
    rw [map_mul, map_mul, map_mul, (hc y _).mul_mul_mul_comm], fun v hv => ⟨fun x => ?_, ?_, ?_⟩⟩
  · rw [MonoidHom.mk'_apply, map_mul, moebius_stripLift hv]
    simp [hs, moebius_neg]
  · intro x i j
    simp only [MonoidHom.mk'_apply, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two]
    exact ((differentiableOn_stripLift _ 0 j).const_mul _).add
      ((differentiableOn_stripLift _ 1 j).const_mul _)
  · intro n j
    have hsv : s (otherElement.symm (toGroup (cuspShift n j))) = (-1) ^ (a * n) := by
      simp [hs, hχ, _root_.zpow_mul]
    obtain ⟨hl0, hl1⟩ := stripLift_cuspShift hv n j
    obtain ⟨hs0, hs1⟩ := zpow_apply_of_triangular (g := -1) (by simp) (a * n)
    simp only [MonoidHom.mk'_apply, MulEquiv.apply_symm_apply, hsv,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hs0, hl0, hl1, hs1,
      mul_zero, zero_mul, add_zero, true_and]
    rw [show ((-1 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = exp (π * I) by simp,
      ← exp_int_mul, ← mul_assoc, ← exp_add, meridianPeriod]
    push_cast
    ring_nf

/-- On an even branch of the longitude the peripheral eigenvalues are the exponentials of the
periods. -/
theorem exp_periods {a b : ℤ} (hb : Even b) (v : ℂ) (n j : ℤ) :
    exp (n * meridianPeriod a v) * (-exp v) ^ j =
      exp (n * meridianPeriod a v + j * -longitudePeriod b v) := by
  obtain ⟨k, rfl⟩ := hb
  rw [exp_add, exp_int_mul (-longitudePeriod _ v) j]
  congr 2
  rw [longitudePeriod, show -(π * I - v + ((k + k : ℤ) : ℂ) * π * I) =
      v - π * I + ((-k : ℤ) : ℂ) * (2 * π * I) by push_cast; ring, exp_add, exp_sub, exp_pi_mul_I,
    exp_int_mul_two_pi_mul_I, mul_one, div_neg, div_one]

/-- The linear exponent depends differentiably on the periods. -/
theorem hasDerivAt_periodExponent (w : Fin 2 → ℂ) {U : ℝ → Fin 2 → ℂ} {U' : Fin 2 → ℂ} {s : ℝ}
    (h₀ : HasDerivAt (fun r => U r 0) (U' 0) s) (h₁ : HasDerivAt (fun r => U r 1) (U' 1) s) :
    HasDerivAt (fun r => periodExponent w (U r)) (periodExponent w U') s :=
  ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ _).hasFDerivAt.comp_hasDerivAt s h₀).add
    ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ _).hasFDerivAt.comp_hasDerivAt s h₁)

/-- **The local families**: near every point of a segment from the complete structure there is a
family of deformed gauges whose integral has derivative `U dW - W dU`. -/
theorem hasGaugeFamilies {F : Set UpperHalfSpace}
    (hF : MeasureTheory.IsFundamentalDomain complementGroup F MeasureTheory.volume) :
    HasGaugeFamilies F := by
  intro a b hb v hv s₀ hs₀
  obtain ⟨S, hS, -⟩ := exists_completeStructure_complementGroup
  obtain ⟨L, hL⟩ := exists_branchLift a
  set J : Set ℝ := (fun s : ℝ => (s : ℂ) * v) ⁻¹' strip with hJ
  have hJo : IsOpen J := isOpen_strip.preimage (by fun_prop)
  have hmap : ContDiff ℝ ∞ fun s : ℝ => (s : ℂ) * v :=
    ofRealCLM.contDiff.mul contDiff_const
  have hs₀J : s₀ ∈ J := by
    rw [hJ, mem_preimage, ← real_smul]
    exact starConvex_strip.smul_mem hv hs₀.1 hs₀.2
  let e : S.Γ ≃* complementGroup := MulEquiv.subgroupCongr hS
  let Ls : ℝ → (S.Γ →* SL(2, ℂ)) := fun s => (L ((s : ℂ) * v)).comp e.toMonoidHom
  let U : Unit → ℝ → Fin 2 → ℂ := fun _ s =>
    ![meridianPeriod a ((s : ℂ) * v), -longitudePeriod b ((s : ℂ) * v)]
  let w : Unit → Fin 2 → ℂ := fun _ => cuspPeriods
  have hw : ∀ i, 0 < pairDet (w i) := fun _ => pairDet_cuspPeriods_pos
  have hlat : ∀ (i : Unit) l, cuspTranslation (1 : SL(2, ℂ)) l ∈ complementGroup ↔
      ∃ m n : ℤ, l = m * w i 0 + n * w i 1 := fun _ => cuspTranslation_mem_complementGroup_iff
  have hsys : IsCuspSystem S.Γ (fun _ : Unit => (1 : SL(2, ℂ))) fun _ => 1 :=
    hS ▸ isCuspSystem_complementGroup
  have hU : ∀ i, ContDiffOn ℝ ∞ (U i) J := fun i => by
    have hm : DifferentiableOn ℂ meridian strip := fun z hz =>
      (differentiableAt_meridian hz).differentiableWithinAt
    refine contDiffOn_pi.2 fun k => ?_
    fin_cases k <;> simp only [U, meridianPeriod, longitudePeriod, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact ((((hm.contDiffOn isOpen_strip).restrict_scalars ℝ).comp hmap.contDiffOn
        fun _ h => h).div_const 2).add contDiffOn_const
    · exact ((contDiffOn_const.sub hmap.contDiffOn).add contDiffOn_const).neg
  obtain ⟨J', G, T, hJ'o, hs₀', hJ'J, hT, hG, heq, htri⟩ :=
    exists_deformedFamily S hJo hs₀J Ls
      (fun γ i j => (((((hL 0 zero_mem_strip).2.1 (e γ) i j).contDiffOn
        isOpen_strip).restrict_scalars ℝ).comp hmap.contDiffOn fun _ h => h))
      hsys (fun i => (hw i).ne') (fun i l => by rw [hS]; exact hlat i l) (fun _ => 1) hU
      (fun s hs i γ m n he => by
        obtain ⟨h10, h00⟩ := (hL _ hs).2.2 m n
        have hγ : e γ = otherElement.symm (toGroup (cuspShift m n)) := Subtype.ext <|
          he.trans (by rw [coe_otherElement_symm_cuspShift]; simp [w, cuspPeriods])
        simp only [Ls, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hγ, U,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← exp_periods hb, ← h00]
        ext k
        fin_cases k <;>
          simp [cuspColumn, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10])
  have hT0 : ∀ i, 0 < T i := fun i => one_pos.trans_le (hT i)
  have hW : ∀ (r : ℝ) (m n : ℤ),
      periodExponent (w ()) (U () r) (m * w () 0 + n * w () 1) = m * U () r 0 + n * U () r 1 :=
    fun r m n => by simpa using periodExponent_add (hw ()).ne' (U () r) 0 m n
  have hg : ∀ r ∈ J', IsTriangularGauge complementGroup (fun _ : Unit => (1 : SL(2, ℂ))) T (G r)
      fun i => periodExponent (w i) (U i r) := fun r hr =>
    { smooth := (hG.comp (contDiff_prodMk_right r).contDiffOn fun y hy => ⟨hr, hy⟩).of_le
        (by exact WithTop.coe_le_coe.2 le_top)
      equivariant := fun x => ⟨_, fun p => heq r hr (e.symm x) p⟩
      triangular := fun i => ⟨1, fun q hq => by simpa using htri r hr i q hq⟩ }
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hJ'o s₀ hs₀'
  refine ⟨δ, hδ, G, fun s _ hd => ?_⟩
  have hs : s ∈ J' := hball (by simpa [Real.dist_eq] using hd)
  refine ⟨⟨hG.comp (contDiff_prodMk_right s).contDiffOn fun y hy => ⟨hs, hy⟩, fun x q => ?_,
    T (), fun y => periodExponent (w ()) (U () s) y.1, hT0 _,
    ((periodExponent _ _).contDiff.comp contDiff_fst).contDiffOn,
    fun q hq => by simpa using htri s hs () q hq, fun y _ => ⟨?_, ?_⟩⟩, ?_⟩
  · rw [← (hL _ (hJ'J hs)).1 x, ← map_mul]
    exact congrArg moebius (heq s hs (e.symm x) q)
  · have h := hW s 1 0
    simp [w, cuspPeriods, U] at h
    simp [w, cuspPeriods, U, map_add, h]
  · have h := hW s 0 1
    simp [w, cuspPeriods, U] at h
    simp [w, cuspPeriods, U, map_sub, h]
  · obtain ⟨V, hV⟩ := exists_isUnfolding_complementGroup
    have hd1 : HasDerivAt (fun r : ℝ => (r : ℂ) * v) v s := by
      simpa using (hasDerivAt_id s).ofReal_comp.mul_const v
    have hd0 := ((((differentiableAt_meridian (hJ'J hs)).hasDerivAt.comp s hd1).div_const
      2).add_const (a * π * I : ℂ))
    have hd2 := (((hd1.const_sub (π * I : ℂ)).add_const (b * π * I : ℂ))).neg
    refine (hasDerivAt_chernSimonsIntegral hJ'o (hG.of_le (WithTop.coe_le_coe.2 le_top)) hg hs hV
      (fun γ hγ => complementGroup_le_orientationPreserving hγ) hF isCuspSystem_complementGroup
      hT hlat hw (L' := fun i => periodExponent (w i) ![deriv meridian ((s : ℂ) * v) * v / 2, v])
      fun i => hasDerivAt_periodExponent _ hd0 ((hd2.congr_of_eventuallyEq <|
        Filter.Eventually.of_forall fun r => by simp [U, longitudePeriod]).congr_deriv
          (by simp))).congr_deriv ?_
    have e0 := hW s 1 0
    have e1 := hW s 0 1
    have f0 := periodExponent_add (hw ()).ne' ![deriv meridian ((s : ℂ) * v) * v / 2, v] 0 1 0
    have f1 := periodExponent_add (hw ()).ne' ![deriv meridian ((s : ℂ) * v) * v / 2, v] 0 0 1
    simp at e0 e1 f0 f1
    rw [Fintype.sum_unique, e0, e1, f0, f1]
    simp [U]
    ring

end WRT.FigureEightAsymptotics

end
