import Canon.Lemmas.Hyperbolic.LiftedHolonomy
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Covariance
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.StripCusp
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.StripLift

/-!
# The branch of the longitude of a deformed gauge

A deformed gauge moves by the lift `stripLift v` up to a sign, and this sign is a character.  A
character is trivial on the longitude, so the corner of the gauge is multiplied by `-exp (-v)`
along the longitude: the branch `b` of its period is even.

## Main definitions

* `WRT.FigureEightAsymptotics.otherElement`: an element of the group in the second model.

## Main results

* `WRT.FigureEightAsymptotics.moebius_stripLift`
* `WRT.FigureEightAsymptotics.IsStripGauge.even_longitude`
-/

noncomputable section

open Complex Matrix
open scoped Real ContDiff MatrixGroups

namespace WRT.FigureEightAsymptotics

open Hyperbolic
open Canon.UpperHalfSpace3.FigureEight (figureEightGroup Parameters toGroup cuspShift groupPairing
  cycleRelator longitudeWord)
open Canon.UpperHalfSpace3.FigureEight.Surgery (strip)

/-- An element of the group as an element of the group in the second model. -/
def otherElement : complementGroup ≃* figureEightGroup where
  toFun x := ⟨isometryGroupEquiv x.1, x.2⟩
  invFun γ := ⟨isometryGroupEquiv.symm γ.1, by
    show isometryGroupEquiv (isometryGroupEquiv.symm γ.1) ∈ figureEightGroup
    rw [MulEquiv.apply_symm_apply]
    exact γ.2⟩
  left_inv x := Subtype.ext (isometryGroupEquiv.symm_apply_apply x.1)
  right_inv γ := Subtype.ext (isometryGroupEquiv.apply_symm_apply γ.1)
  map_mul' x y := Subtype.ext (map_mul isometryGroupEquiv x.1 y.1)

/-- The lift lifts the holonomy of the shapes in the first model. -/
theorem moebius_stripLift {v : ℂ} (hv : v ∈ strip) (x : complementGroup) :
    moebius (stripLift v (otherElement x)) = stripHolonomy v x := by
  refine isometryGroupEquiv.injective ?_
  rw [isometryGroupEquiv_moebius, toIsometryEquiv_stripLift hv]
  exact (isometryGroupEquiv.apply_symm_apply _).symm

/-- The element of a lattice point is the translation. -/
theorem coe_otherElement_symm_cuspShift (n j : ℤ) :
    ((otherElement.symm (toGroup (cuspShift n j))).1 : UpperHalfSpace ≃ᵢ UpperHalfSpace) =
      SpineCalculus.InfinitesimalRigidity.cuspTranslation 1
        (n + j * (2 * Real.sqrt 3 * I)) :=
  isometryGroupEquiv.injective ((isometryGroupEquiv.apply_symm_apply _).trans
    (isometryGroupEquiv_cuspTranslation n j).symm)

/-- Signs that respect the relations are trivial on the longitude. -/
theorem longitudeWord_sign : ∀ P : Fin 4 → ℤˣ, P 2 = 1 → (∀ c, cycleRelator P c = 1) →
    longitudeWord P = 1 := by
  decide

/-- A character with signs as values is trivial on the longitude. -/
theorem sign_longitude (χ : figureEightGroup →* ℤˣ) : χ (toGroup (cuspShift 0 1)) = 1 := by
  rw [← Canon.UpperHalfSpace3.FigureEight.longitudeWord_groupPairing,
    Canon.UpperHalfSpace3.FigureEight.map_longitudeWord]
  refine longitudeWord_sign _ ?_ fun c => ?_
  · rw [Function.comp_apply, groupPairing,
      show Canon.UpperHalfSpace3.FigureEight.rileyPairing 2 = 1 from Subtype.ext rfl, map_one,
      map_one]
  · have h := congrArg χ (Canon.UpperHalfSpace3.FigureEight.cycleRelator_groupPairing c)
    rw [map_one] at h
    rw [← h]
    simp [cycleRelator, Canon.UpperHalfSpace3.FigureEight.map_cycleElt]

/-- **The branch of the longitude is even.** -/
theorem IsStripGauge.even_longitude {v U : ℂ} {b : ℤ} (hv : v ∈ strip)
    {g : UpperHalfSpace → SL(2, ℂ)} (hg : IsStripGauge v U (longitudePeriod b v) g) : Even b := by
  classical
  obtain ⟨hsm, heq, T, l, hT, -, htri, hper⟩ := hg
  have hc := VolumeConjecture.Expansion.continuous_of_gaugeEntries hsm.continuousOn
  set L : complementGroup →* SL(2, ℂ) := (stripLift v).comp otherElement.toMonoidHom with hL
  set p₀ : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos with hp₀
  have hdich : ∀ x : complementGroup,
      (∀ q, g (x • q) = L x * g q) ∨ ∀ q, g (x • q) = -(L x * g q) := by
    intro x
    have hm : ∀ q, moebius (g (x • q)) = moebius (L x * g q) := fun q => by
      rw [heq x q, map_mul]
      exact congrArg (· * _) (moebius_stripLift hv x).symm
    have hf : Continuous fun q => g (x • q) := hc.comp x.1.continuous
    rcases eq_or_eq_neg_of_moebius_eq (hm p₀) with h | h
    · exact Or.inl fun q => congrFun
        (eq_of_moebius_eq_of_apply_eq hf (continuous_const.mul hc) hm h) q
    · exact Or.inr fun q => congrFun (eq_of_moebius_eq_of_apply_eq hf
        (continuous_specialLinearGroup_neg.comp (continuous_const.mul hc))
        (fun t => (hm t).trans (moebius_neg _).symm) h) q
  let A : complementGroup → Prop := fun x => ∀ q, g (x • q) = L x * g q
  have hA : ∀ x, ¬A x → ∀ q, g (x • q) = -(L x * g q) := fun x h => (hdich x).resolve_left h
  have hmul : ∀ x y, A (x * y) ↔ (A x ↔ A y) := by
    intro x y
    have key : ∀ q, g ((x * y) • q) = g (x • (y • q)) := fun q => by rw [mul_smul]
    by_cases hx : A x <;> by_cases hy : A y
    · refine iff_of_true (fun q => ?_) (iff_of_true hx hy)
      rw [key, hx, hy, map_mul, mul_assoc]
    · refine iff_of_false (fun h => ?_) fun h => hy (h.1 hx)
      refine ne_neg_self (L (x * y) * g p₀) ((h p₀).symm.trans ?_)
      rw [key, hx, hA y hy, mul_neg, map_mul, mul_assoc]
    · refine iff_of_false (fun h => ?_) fun h => hx (h.2 hy)
      refine ne_neg_self (L (x * y) * g p₀) ((h p₀).symm.trans ?_)
      rw [key, hA x hx, hy, map_mul, mul_assoc]
    · refine iff_of_true (fun q => ?_) (iff_of_false hx hy)
      rw [key, hA x hx, hA y hy, mul_neg, neg_neg, map_mul, mul_assoc]
  let ε : complementGroup →* ℤˣ :=
    MonoidHom.mk' (fun x => if A x then 1 else -1) fun x y => by
      by_cases hx : A x <;> by_cases hy : A y <;> simp [hmul, hx, hy]
  set x₀ := otherElement.symm (toGroup (cuspShift 0 (-1))) with hx₀
  have hx : A x₀ := by
    have h : ε x₀ = 1 := by
      show (ε.comp otherElement.symm.toMonoidHom) (toGroup (cuspShift 0 (-1))) = 1
      rw [Canon.UpperHalfSpace3.FigureEight.toGroup_cuspShift_eq, map_mul, map_zpow, map_zpow,
        sign_longitude, _root_.one_zpow, zpow_zero, mul_one]
    by_contra hne
    simp [ε, hne] at h
  set q : UpperHalfSpace := UpperHalfSpace.mk 0 (T + 1) (by linarith) with hq
  have hqT : T < q.t := lt_add_one T
  have hmove : (x₀ • q).z = q.z - 2 * Real.sqrt 3 * I ∧ (x₀ • q).t = q.t := by
    show (x₀.1 q).z = _ ∧ (x₀.1 q).t = _
    rw [hx₀, coe_otherElement_symm_cuspShift, cuspTranslation_one, translation_apply_z,
      translation_apply_t]
    refine ⟨?_, rfl⟩
    push_cast
    ring
  obtain ⟨h10, h00⟩ := htri q hqT
  obtain ⟨-, h00'⟩ := htri (x₀ • q) (hmove.2 ▸ hqT)
  obtain ⟨hl10, hl00⟩ := stripLift_cuspShift hv 0 (-1)
  rw [hmove.1, hmove.2, (hper (q.z, q.t) hqT).2, hx q, hL, MonoidHom.comp_apply, hx₀,
    MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply, Fin.sum_univ_two, h10, h00, hl00, mul_zero, add_zero, exp_add,
    mul_comm] at h00'
  have hW := mul_left_cancel₀ (exp_ne_zero _) h00'
  have hπ : exp ((b : ℂ) * π * I) = 1 := by
    rw [longitudePeriod, exp_add, exp_sub, exp_pi_mul_I] at hW
    simp [div_eq_mul_inv, exp_ne_zero] at hW
    exact hW
  obtain ⟨k, hk⟩ := exp_eq_one_iff.1 hπ
  refine ⟨k, ?_⟩
  have h2 : (b : ℂ) = k + k := mul_right_cancel₀ (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
    I_ne_zero) (by linear_combination hk)
  exact_mod_cast h2

end WRT.FigureEightAsymptotics

end
