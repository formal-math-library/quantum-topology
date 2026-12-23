/-
The statement from the estimates at large levels.
-/
import Canon.VolumeConjecture.Modularity.Proofs.FiniteCheck.TwistFiveTwo
import Canon.VolumeConjecture.Modularity.Proofs.FiniteCheck.TwistSevenFive
import Canon.VolumeConjecture.Modularity.Proofs.FiniteCheck.TwistSevenFour
import Canon.VolumeConjecture.Modularity.Proofs.FiniteCheck.TwistSevenSeven
import Canon.VolumeConjecture.Modularity.Proofs.FiniteCheck.TwistSevenSix
import Canon.VolumeConjecture.Modularity.Proofs.FiniteCheck.TwistSevenThree
import Canon.VolumeConjecture.Modularity.Proofs.FiniteCheck.TwistSixOne
import Canon.VolumeConjecture.Modularity.Proofs.FiniteCheck.TwistSixThree
import Canon.VolumeConjecture.Modularity.Proofs.FiniteCheck.TwistSixTwo
import Canon.VolumeConjecture.Modularity.Proofs.KnotCases
import Canon.VolumeConjecture.Modularity.Proofs.SumCases
import Canon.VolumeConjecture.Modularity.Proofs.TableValues

/-!
# The statement from the estimates at large levels

The checks modulo primes cover the sums and the twists below a level of each knot.  So the knots
of the table need nothing but the estimates at `exp (2πi/N)` and at the saddle from that level on.

## Main definitions

* `VolumeConjecture.ModularityAux.NonvanishingFrom`: the sum and the twist from a level on.

## Main results

* `VolumeConjecture.ModularityAux.hasNonvanishingExpansion_sixTwo` and the like.
-/

noncomputable section

open Complex VolumeConjecture.Expansion
open scoped Real

namespace VolumeConjecture.ModularityAux

/-- From the level `N₀` on neither the sum at `exp (2πi/N)` nor the twist at the saddle there
vanishes. -/
def NonvanishingFrom {n : ℕ} (D : DilogData n) (z : Fin n → ℂ) (N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N → sumAt D N (Canon.QuantumDilog.root N) ≠ 0 ∧
    cuspTwist D N (exp (2 * π * I / N)) (fun i => exp (2 * π * I * z i / N)) ≠ 0

/-- `5₂`. -/
theorem hasNonvanishingExpansion_fiveTwo {u : ℂ} (hu : FiveTwo.saddleData.root.IsRoot u)
    (h : NonvanishingFrom fiveTwoData (FiveTwo.saddleData.point u) 256) :
    HasNonvanishingExpansion fiveTwoData :=
  FiveTwo.hasNonvanishingExpansion hu (c₀ := 255) (fun N hN => (h N hN.le).1)
    (fun _ _ hc hc' hcop => FiveTwo.cuspTwist_ne_zero hu hc hc' hcop) fun c hc => (h c hc).2

/-- `6₁`. -/
theorem hasNonvanishingExpansion_sixOne {u : ℂ} (hu : SixOne.saddleData.root.IsRoot u)
    (h : NonvanishingFrom sixOneData (SixOne.saddleData.point u) 256) :
    HasNonvanishingExpansion sixOneData :=
  SixOne.hasNonvanishingExpansion hu (c₀ := 255) (fun N hN => (h N hN.le).1)
    (fun _ _ hc hc' hcop => SixOne.cuspTwist_ne_zero hu hc hc' hcop) fun c hc => (h c hc).2

/-- `6₂`. -/
theorem hasNonvanishingExpansion_sixTwo {u : ℂ} (hu : Expansion.SixTwo.saddleData.root.IsRoot u)
    (h : NonvanishingFrom Expansion.SixTwo.sumData (Expansion.SixTwo.saddleData.point u) 420) :
    HasNonvanishingExpansion Expansion.SixTwo.sumData :=
  SixTwo.hasNonvanishingExpansion hu (c₀ := 419) (fun N hN => (h N hN.le).1)
    (fun _ _ hc hc' hcop => SixTwo.cuspTwist_ne_zero hu hc hc' hcop) fun c hc => (h c hc).2

/-- `6₃`. -/
theorem hasNonvanishingExpansion_sixThree {u : ℂ}
    (hu : Expansion.SixThree.saddleData.root.IsRoot u)
    (h : NonvanishingFrom Expansion.SixThree.sumData (Expansion.SixThree.saddleData.point u) 400) :
    HasNonvanishingExpansion Expansion.SixThree.sumData :=
  SixThree.hasNonvanishingExpansion hu (c₀ := 399) (fun N hN => (h N hN.le).1)
    (fun _ _ hc hc' hcop => SixThree.cuspTwist_ne_zero hu hc hc' hcop) fun c hc => (h c hc).2

/-- `7₃`. -/
theorem hasNonvanishingExpansion_sevenThree {u : ℂ}
    (hu : Expansion.SevenThree.saddleData.root.IsRoot u)
    (h : NonvanishingFrom Expansion.SevenThree.sumData (Expansion.SevenThree.saddleData.point u)
      352) :
    HasNonvanishingExpansion Expansion.SevenThree.sumData :=
  SevenThree.hasNonvanishingExpansion hu (c₀ := 351) (fun N hN => (h N hN.le).1)
    (fun _ _ hc hc' hcop => SevenThree.cuspTwist_ne_zero hu hc hc' hcop) fun c hc => (h c hc).2

/-- `7₄`. -/
theorem hasNonvanishingExpansion_sevenFour {u : ℂ}
    (hu : Expansion.SevenFour.saddleData.root.IsRoot u)
    (h : NonvanishingFrom Expansion.SevenFour.sumData (Expansion.SevenFour.saddleData.point u)
      256) :
    HasNonvanishingExpansion Expansion.SevenFour.sumData :=
  SevenFour.hasNonvanishingExpansion hu (c₀ := 255) (fun N hN => (h N hN.le).1)
    (fun _ _ hc hc' hcop => SevenFour.cuspTwist_ne_zero hu hc hc' hcop) fun c hc => (h c hc).2

/-- `7₅`. -/
theorem hasNonvanishingExpansion_sevenFive {u : ℂ}
    (hu : Expansion.SevenFive.saddleData.root.IsRoot u)
    (h : NonvanishingFrom Expansion.SevenFive.sumData (Expansion.SevenFive.saddleData.point u)
      256) :
    HasNonvanishingExpansion Expansion.SevenFive.sumData :=
  SevenFive.hasNonvanishingExpansion hu (c₀ := 255) (fun N hN => (h N hN.le).1)
    (fun _ _ hc hc' hcop => SevenFive.cuspTwist_ne_zero hu hc hc' hcop) fun c hc => (h c hc).2

/-- `7₆`. -/
theorem hasNonvanishingExpansion_sevenSix {u : ℂ}
    (hu : Expansion.SevenSix.saddleData.root.IsRoot u)
    (h : NonvanishingFrom Expansion.SevenSix.sumData (Expansion.SevenSix.saddleData.point u)
      256) :
    HasNonvanishingExpansion Expansion.SevenSix.sumData :=
  SevenSix.hasNonvanishingExpansion hu (c₀ := 255) (fun N hN => (h N hN.le).1)
    (fun _ _ hc hc' hcop => SevenSix.cuspTwist_ne_zero hu hc hc' hcop) fun c hc => (h c hc).2

/-- `7₇`. -/
theorem hasNonvanishingExpansion_sevenSeven {u : ℂ}
    (hu : Expansion.SevenSeven.saddleData.root.IsRoot u)
    (h : NonvanishingFrom Expansion.SevenSeven.sumData (Expansion.SevenSeven.saddleData.point u)
      320) :
    HasNonvanishingExpansion Expansion.SevenSeven.sumData :=
  SevenSeven.hasNonvanishingExpansion hu (c₀ := 319) (fun N hN => (h N hN.le).1)
    (fun _ _ hc hc' hcop => SevenSeven.cuspTwist_ne_zero hu hc hc' hcop) fun c hc => (h c hc).2

end VolumeConjecture.ModularityAux

end
