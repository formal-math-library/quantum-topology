import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.AlcoveReduction
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.BoxCharacter

/-!
# Coloured numbers at the root of a level expanded over the alcove

At the root of a level the value of a closed braid in any colours is a sum over colourings by
the weights of the fundamental alcove, and the colour `Ω_g` has at each of them a non-zero constant
times its quantum dimension as coefficient.

## Main results

* `Canon.CartanDatum.IsNormalisedSimple.exists_alcoveExpansion`
-/

noncomputable section

namespace Canon.CartanDatum

open LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {ℓ : ℕ}

/-- The level character at the weight zero is the weighted character sum at `ρ`. -/
theorem levelCharacter_zero (w : I → ℕ) :
    D.levelCharacter ℓ w 0 = weightedCharacterSum D (D.quantumParameter (D.kirbyLevelRoot ℓ))
      (WeylModule D (D.quantumParameter (D.kirbyLevelRoot ℓ)) w)
      (D.rMatrixRoot (D.kirbyLevelRoot ℓ)) D.weylVector := by
  rw [levelCharacter, show ((fun i => ((0 : I → ℕ) i : ℤ)) + D.weylVector) = D.weylVector by
    ext; simp]

/-- **The value of colours at the root of a level.** A matrix `a` turns the colours of a closed
braid into combinations of the weights of the alcove, and `Ω_g` into a non-zero multiple of the
quantum dimensions. -/
theorem IsNormalisedSimple.exists_alcoveExpansion
    (hD : D.IsNormalisedSimple) (hℓd : D.lacingNumber ∣ ℓ)
    (hℓ : D.lacingNumber * D.dualCoxeterNumber ≤ ℓ)
    [Fintype {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}] :
    ∃ (a : (I → ℕ) → {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} → ℂ) (c : ℂ),
      c ≠ 0 ∧
      (∀ n, (D.kirbyCandidate (D.kirbyLevelRoot ℓ)).sum (fun w r => r * a w n) =
        c * D.levelCharacter ℓ n.1 0) ∧
      ∀ (m : ℕ) (J : Type) [Fintype J] [DecidableEq J] (β : BraidGroup m) (f : Fin m → J)
        (C : J → Colour I ℂ) (x : ℂ)
        (value : (J → {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}) → ℂ),
        D.IsColourValue (D.kirbyLevelRoot ℓ) β f C x →
        (∀ h, IsColouredInvariant D (D.quantumParameter (D.kirbyLevelRoot ℓ))
          (D.rMatrixRoot (D.kirbyLevelRoot ℓ))
          (fun j => WeylModule D (D.quantumParameter (D.kirbyLevelRoot ℓ)) (h j).1) β f (value h)) →
        x = ∑ h, (∏ j, (C j).sum fun w r => r * a w (h j)) * value h := by
  classical
  obtain ⟨a, ha, hexp⟩ := hD.exists_alcoveReduction hℓd hℓ
  obtain ⟨c, hc, hS⟩ := hD.exists_kirbyCandidate_levelCharacter hℓd hℓ
  refine ⟨a, c, hc, fun n => ?_, fun m J _ _ β f C x value hx hvalue => ?_⟩
  · obtain ⟨φ, hφ⟩ := hD.1.exists_isHighestShortRoot
    obtain ⟨i₀, hi₀'⟩ := exists_form_eq_two_mul_d hφ.mem_positiveRoots
    have hi₀ : D.d i₀ = 1 := by
      have := hD.2 φ hφ.1
      rw [hi₀'] at this
      omega
    have hℓ0 : 0 < ℓ :=
      lt_of_lt_of_le (Nat.mul_pos hD.1.1.lacingNumber_mem.1 (Nat.succ_pos _)) hℓ
    let A : Set (I → ℕ) := {n | (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}
    let _ : Fintype A := ‹Fintype {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}›
    have hM := hD.isUnit_weightedCharacterSum_alcove
      (ζ := D.quantumParameter (D.kirbyLevelRoot ℓ)) (s := D.rMatrixRoot (D.kirbyLevelRoot ℓ))
      hi₀ hℓd hℓ0
      (by rw [hD.1.1.rMatrixRoot_kirbyLevelRoot]; exact D.isPrimitiveRoot_levelRoot hℓ0)
      (A := A) (fun n => Iff.rfl) (hD.1.zero_mem_fundamentalAlcove hℓd hℓ)
    let v : A → ℂ := fun n =>
      (D.kirbyCandidate (D.kirbyLevelRoot ℓ)).sum (fun w r => r * a w n) -
        c * D.levelCharacter ℓ n.1 0
    suffices h : v = 0 from sub_eq_zero.1 (congrFun h n)
    refine Matrix.mulVec_injective_iff_isUnit.2 hM ?_
    funext b
    rw [Matrix.mulVec_zero, Pi.zero_apply]
    show ∑ n : A, D.levelCharacter ℓ n.1 b.1 * _ * v n = 0
    have hb : ∑ n : A, D.levelCharacter ℓ n.1 b.1 * v n = 0 := by
      simp only [v, mul_sub, Finset.sum_sub_distrib, sub_eq_zero, Finsupp.sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Eq.trans ?_ ((hS b).trans ?_)
      · rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [ha w b, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    rw [← mul_zero (weightedCharacterSum D (D.quantumParameter (D.kirbyLevelRoot ℓ))
      (WeylModule D (D.quantumParameter (D.kirbyLevelRoot ℓ)) b.1)
      (D.rMatrixRoot (D.kirbyLevelRoot ℓ)) D.weylVector), ← hb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · obtain ⟨⟨hs, hf⟩, v, hv, rfl⟩ := hx
    refine Eq.trans (Finset.sum_congr (s₂ := Fintype.piFinset fun j => (C j).support)
      (Finset.ext fun g => by simp) fun g hg => congrArg ((∏ j, C j (g j)) * ·)
        (hexp m J β f g value (v g) hs hf (hv g (by simpa using hg)) hvalue)) ?_
    simp only [Finset.mul_sum, Finsupp.sum, Finset.prod_univ_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.prod_mul_distrib]
    ring

end Canon.CartanDatum

end
