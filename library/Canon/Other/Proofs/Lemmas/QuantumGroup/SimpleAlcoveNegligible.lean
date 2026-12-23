import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.Bounds
import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.Walls
import Canon.Other.Proofs.Lemmas.QuantumGroup.E8.CriticalLevel
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Monodromy
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Criterion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Negligible
import Canon.Other.Proofs.Lemmas.QuantumGroup.TopWallWeight

/-!
# Negligibility outside the fundamental alcove of a simple datum

At a level that puts zero in the fundamental alcove of a simple datum, a regular dominant weight
outside the alcove is next to a lower wall if the upper wall of the alcove carries a strictly
dominant weight, which is so except for `E₈` at its Coxeter number, where negligibility is a
separate computation. So the indecomposable tilting modules with such highest weights are
negligible.

## Main statements

* `Canon.CartanDatum.IsFiniteType.exists_isWallPair_of_lowerWall`
* `Canon.CartanDatum.IsSimple.exists_isWallPair`
* `Canon.LusztigSpecialisation.isNegligibleModule_of_notMem_fundamentalAlcove`
-/

noncomputable section

open Finsupp

namespace Canon

namespace CartanDatum

variable {I : Type*} [Fintype I] {D : CartanDatum I}

/-- Zero is in the fundamental alcove at every admissible level. -/
lemma IsSimple.zero_mem_fundamentalAlcove_of_le (h : D.IsSimple) {ℓ : ℕ}
    (hcox : ¬ D.lacingNumber ∣ ℓ → D.coxeterNumber ≤ ℓ)
    (hdual : D.lacingNumber ∣ ℓ → D.lacingNumber * D.dualCoxeterNumber ≤ ℓ) :
    (0 : I → ℤ) ∈ D.fundamentalAlcove ℓ := by
  by_cases hd : D.lacingNumber ∣ ℓ
  · exact h.zero_mem_fundamentalAlcove hd (hdual hd)
  · exact h.zero_mem_fundamentalAlcove_of_not_dvd hd (hcox hd)

/-- A lower wall of a weight, in the form of `IsFiniteType.exists_lowerWall`, gives a wall
pair. -/
theorem IsFiniteType.exists_isWallPair_of_lowerWall (h : D.IsFiniteType) {l : ℕ} {x : I → ℤ}
    (hwall : ∃ p : I → ℤ, (∀ i, 0 < p i) ∧
      (∃ w ∈ D.weightLattice.weylGroup, ∃ i, (D.translationMultiple l i : ℤ) ∣ w p i) ∧
      ∃ r ∈ D.affineWeylGroup l, r p = p ∧
        (LinearEquiv.det r.linear : ℤ) = -1 ∧
        (∃ (m : ℤ) (β : I →₀ ℤ), 0 < m ∧ β ∈ D.positiveRoots ∧
          x - r x = m • D.weightLattice.rootHom β) ∧
        ∀ b ∈ D.affineWeylGroup l,
          D.weightExponent (x - p) (x - p) ≤ D.weightExponent (b x - p) (b x - p) ∧
          (D.weightExponent (b x - p) (b x - p) = D.weightExponent (x - p) (x - p) →
            b = 1 ∨ b = r)) :
    ∃ p r, D.IsWallPair l x p r := by
  obtain ⟨p, hp, -, r, hr, hrp, hdet, hroot, hdist⟩ := hwall
  have hL : (D.weightDenominator : ℚ) ≠ 0 := Nat.cast_ne_zero.2 D.weightDenominator_pos.ne'
  have hcast : ∀ y z : I → ℤ, D.weightForm y y ≤ D.weightForm z z ↔
      D.weightExponent y y ≤ D.weightExponent z z := fun y z => by
    rw [← Int.cast_le (R := ℚ), weightExponent_cast, weightExponent_cast,
      mul_le_mul_iff_right₀ (Nat.cast_pos.2 D.weightDenominator_pos)]
  have heq : ∀ y z : I → ℤ, D.weightForm y y = D.weightForm z z →
      D.weightExponent y y = D.weightExponent z z := fun y z e => by
    rw [← Int.cast_inj (α := ℚ), weightExponent_cast, weightExponent_cast, e]
  refine ⟨p, r, hr, hdet, hrp, hp, hroot, fun b hb => (hcast _ _).2 (hdist b hb).1,
    fun b hb e => ?_, fun b hb e => ?_⟩
  · rcases (hdist b hb).2 (heq _ _ e) with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  · have hd : D.weightExponent (b x - p) (b x - p) = D.weightExponent (x - p) (x - p) := by
      rcases e with e | e <;> rw [e]
      conv_lhs => rw [← hrp, h.weightExponent_sub_affineWeylGroup hr]
    rcases (hdist b hb).2 hd with rfl | rfl
    exacts [rfl, hrp]

/-- A regular dominant weight outside the fundamental alcove of a simple datum makes a wall pair
with a weight on a lower wall, if the upper wall carries a strictly dominant weight. -/
theorem IsSimple.exists_isWallPair (h : D.IsSimple) {l : ℕ}
    (h0 : (0 : I → ℤ) ∈ D.fundamentalAlcove (reducedOrder l))
    (htop : ∃ p : I → ℤ, (∀ i, 0 < p i) ∧ ∀ φ θ, D.IsHighestShortRoot φ →
      D.IsAlcoveWallRoot (reducedOrder l) θ →
        2 * D.weightPairing p θ = reducedOrder l * D.form φ φ)
    {x : I → ℤ} (hx : ∀ i, 0 < x i)
    (hreg : ∀ w ∈ D.weightLattice.weylGroup, ∀ i, ¬ (D.translationMultiple l i : ℤ) ∣ w x i)
    (hout : x - D.weylVector ∉ D.fundamentalAlcove (reducedOrder l)) :
    ∃ p r, D.IsWallPair l x p r :=
  h.1.exists_isWallPair_of_lowerWall (h.exists_lowerWall h0 htop hx hreg hout)

end CartanDatum

namespace LusztigSpecialisation

universe u

/-- The indecomposable tilting modules with highest weight outside the fundamental alcove of a
normalised simple datum are negligible. -/
theorem isNegligibleModule_of_notMem_fundamentalAlcove {I : Type} [Fintype I] {D : CartanDatum I}
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {ζ : kˣ} (hD : D.IsNormalisedSimple)
    {ℓ : ℕ} (hℓ : orderOf (ζ ^ 2) = ℓ)
    (hcox : ¬ D.lacingNumber ∣ ℓ → D.coxeterNumber ≤ ℓ)
    (hdual : D.lacingNumber ∣ ℓ → D.lacingNumber * D.dualCoxeterNumber ≤ ℓ)
    {n : I → ℕ} (hn : (fun i => (n i : ℤ)) ∉ D.fundamentalAlcove ℓ) {T : Type u} [AddCommGroup T]
    [Module k T] [Module (LusztigSpecialisation D ζ) T]
    [IsScalarTower k (LusztigSpecialisation D ζ) T] [FiniteDimensional k T]
    (hT : IsTypeOne D ζ T) (hTn : IsHighestWeightTilting D ζ T n) :
    IsNegligibleModule (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD.1.1) T := by
  have hg := hD.symmetriserGcd_eq_one
  obtain ⟨word, hword⟩ := hD.1.1.exists_isLongestWord
  obtain ⟨s, hs⟩ : ∃ s : kˣ, s ^ D.weightDenominator = ζ := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (ζ : k) D.weightDenominator_pos
    exact ⟨Units.mk0 z fun e => ζ.ne_zero (by
      rw [← hz, e, zero_pow D.weightDenominator_pos.ne']), Units.ext (by simpa using hz)⟩
  have hmono : ∀ V : FinDimModule k (LusztigSpecialisation D ζ), IsTypeOne D ζ V →
      HasCommutingMonodromy D ζ s V word := fun V hV ν =>
    have := finiteDimensional_weylModule (k := k) (ζ := ζ) (n := ν) hD.1.1
    exists_isRMatrixAction_commute_monodromy hD.1.1 hword hs hV (isTypeOne_weylModule D ζ ν)
  have h0 := hD.1.zero_mem_fundamentalAlcove_of_le hcox hdual
  have hr : CartanDatum.reducedOrder (orderOf ζ) = ℓ := (orderOf_pow' ζ two_ne_zero).symm.trans hℓ
  have hρ : D.weylProduct ζ D.weylVector ≠ 0 := by
    have := hD.1.weylProduct_ne_zero_of_mem_fundamentalAlcove (k := k) (ζ := ζ) hg (μ := 0)
      (hℓ ▸ h0)
    rwa [zero_add] at this
  refine isNegligibleModule_of_not_mem hD.1.1 hg hρ hs hmono
    {m | (fun i => (m i : ℤ)) ∈ D.fundamentalAlcove ℓ} (fun m hm => ?_) hn hT hTn
  rcases hD.1.exists_alcoveWallWeight_or_E8 hcox hdual with htop | ⟨h30, he⟩
  · refine or_iff_not_imp_left.2 fun hreg => Or.inr (Or.inl ?_)
    rw [← hr] at h0 htop
    refine hD.1.exists_isWallPair h0 htop (fun i => ?_) (fun w hw i hdvd => hreg ?_) ?_
    · simp [CartanDatum.weylVector]
    · exact hD.1.1.weylProduct_eq_zero_of_dvd_apply hg hw hdvd
    · rw [add_sub_cancel_right, hr]
      exact hm
  · subst h30
    exact Or.inr (Or.inr (Or.inr fun _ hT hTn =>
      isNegligibleModule_e8_of_notMem_fundamentalAlcove hD he hℓ hm hT hTn))

end LusztigSpecialisation

end Canon

end
