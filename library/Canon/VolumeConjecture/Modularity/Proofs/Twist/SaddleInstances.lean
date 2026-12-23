/-
The saddles of the small knots are algebraic.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Knots.FiveTwo
import Canon.VolumeConjecture.Modularity.Proofs.Knots.SevenFive
import Canon.VolumeConjecture.Modularity.Proofs.Knots.SevenFour
import Canon.VolumeConjecture.Modularity.Proofs.Knots.SevenSeven
import Canon.VolumeConjecture.Modularity.Proofs.Knots.SevenSix
import Canon.VolumeConjecture.Modularity.Proofs.Knots.SevenThree
import Canon.VolumeConjecture.Modularity.Proofs.Knots.SixOne
import Canon.VolumeConjecture.Modularity.Proofs.Knots.SixThree
import Canon.VolumeConjecture.Modularity.Proofs.Knots.SixTwo
import Canon.VolumeConjecture.Modularity.Proofs.Twist.SaddleSimpleRoots

/-!
# The algebraic saddles of the small knots

A saddle that passes the test of its certificate has as exponentials fractions in the root of an
integral polynomial and makes the gradient vanish.  With the irreducibility of that polynomial and
its simple roots modulo every prime it is an algebraic saddle, so the twist sums at all cusps of a
level vanish only together.

## Main results

* `VolumeConjecture.ModularityAux.isAlgebraicSaddle_of_check`: the criterion.
* `VolumeConjecture.ModularityAux.SixTwo.isAlgebraicSaddle` and the like for the other knots.
-/

noncomputable section

open Polynomial VolumeConjecture.Expansion
open scoped Real

namespace VolumeConjecture.ModularityAux

variable {n : ℕ} {D : DilogData n} {C : SaddleData n} {u : ℂ}

/-- The point of a saddle in its real and imaginary parts. -/
theorem complexPoint_point :
    complexPoint (fun k => (C.point u k).re) (fun k => (C.point u k).im) = C.point u :=
  funext fun k => by simp [complexPoint, Complex.re_add_im]

/-- A checked saddle is algebraic. -/
theorem isAlgebraicSaddle_of_check (hu : C.root.IsRoot u) (h : C.check D = true)
    (hD : IsSplittable D)
    (hirr : Irreducible ((relPolynomial C.root.rel).map (Int.castRingHom ℚ)))
    (hsimple : ∀ p : ℕ, ∀ _ : Fact p.Prime, ∃ r : AlgebraicClosure (ZMod p),
      aeval r (relPolynomial C.root.rel) = 0 ∧
        aeval r (derivative (relPolynomial C.root.rel)) ≠ 0) :
    IsAlgebraicSaddle D (relPolynomial C.root.rel) (fun i => listPolynomial (C.expFrac i).1)
      (fun i => listPolynomial (C.expFrac i).2) (C.point u) where
  rootPhase := hD.rootPhase
  lin_eq := hD.lin_eq
  critical := complexPoint_point (C := C) (u := u) ▸ SaddleData.gradient_eq_zero hu h
  symbol_ne_one j he := by
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 he
    have hmem := SaddleData.mem_domain hu h j
    have e : (D.term j).arg (C.point u) = (m : ℂ) :=
      mul_left_cancel₀ Complex.two_pi_I_ne_zero (hm.trans (mul_comm _ _))
    rw [e, Canon.FiveTwo.strip, Set.mem_ofPred_eq, Complex.intCast_re] at hmem
    have h1 : (0 : ℤ) < m := by exact_mod_cast hmem.1
    have h2 : m < 1 := by exact_mod_cast hmem.2
    omega
  monic := monic_relPolynomial _
  irreducible := irreducible_relPolynomial_int hirr
  simpleRoot := hsimple
  exists_root := by
    have h' := h
    simp only [SaddleData.check, Bool.and_eq_true, decide_eq_true_eq] at h'
    refine ⟨u, ?_, fun i => ?_, fun i => ?_⟩
    · rw [← aeval_map_algebraMap ℚ, algebraMap_int_eq]
      exact aeval_relPolynomial hu
    · rw [aeval_listPolynomial]
      exact (hu.contains_eltBall _).ne_zero (h'.1.1.2 i).2
    · rw [SaddleData.exp_point hu h, fracValue, aeval_listPolynomial, aeval_listPolynomial]

/-- The saddle of the sum of `5₂` is algebraic. -/
theorem FiveTwo.isAlgebraicSaddle {u : ℂ} (hu : FiveTwo.saddleData.root.IsRoot u) :
    IsAlgebraicSaddle fiveTwoData (relPolynomial FiveTwo.saddleData.root.rel)
      (fun i => listPolynomial (FiveTwo.saddleData.expFrac i).1)
      (fun i => listPolynomial (FiveTwo.saddleData.expFrac i).2)
      (FiveTwo.saddleData.point u) :=
  isAlgebraicSaddle_of_check hu FiveTwo.saddleData_check FiveTwo.isSplittable
    irreducible_saddle_fiveTwo exists_simpleRoot_saddle_fiveTwo

/-- An algebraic saddle need not be real: the simple roots of its polynomial modulo a prime may lie
in extensions of the prime field, as for `5₂`. -/
theorem FiveTwo.exists_isAlgebraicSaddle_im_pos :
    ∃ (f : ℤ[X]) (P Q : Fin 2 → ℤ[X]) (z : Fin 2 → ℂ), IsAlgebraicSaddle fiveTwoData f P Q z ∧
      0 < (Complex.exp (2 * π * Complex.I * z 0)).im := by
  obtain ⟨u, hu⟩ := FiveTwo.exists_isRoot
  refine ⟨_, _, _, _, FiveTwo.isAlgebraicSaddle hu, ?_⟩
  rw [SaddleData.exp_point hu FiveTwo.saddleData_check]
  exact (hu.im_fracValue _).1 (by decide +kernel)

/-- The saddle of the sum of `6₁` is algebraic. -/
theorem SixOne.isAlgebraicSaddle {u : ℂ} (hu : SixOne.saddleData.root.IsRoot u) :
    IsAlgebraicSaddle sixOneData (relPolynomial SixOne.saddleData.root.rel)
      (fun i => listPolynomial (SixOne.saddleData.expFrac i).1)
      (fun i => listPolynomial (SixOne.saddleData.expFrac i).2)
      (SixOne.saddleData.point u) :=
  isAlgebraicSaddle_of_check hu SixOne.saddleData_check SixOne.isSplittable
    irreducible_saddle_sixOne exists_simpleRoot_saddle_sixOne

/-- The saddle of the sum of `6₂` is algebraic. -/
theorem SixTwo.isAlgebraicSaddle {u : ℂ} (hu : Expansion.SixTwo.saddleData.root.IsRoot u) :
    IsAlgebraicSaddle Expansion.SixTwo.sumData (relPolynomial Expansion.SixTwo.saddleData.root.rel)
      (fun i => listPolynomial (Expansion.SixTwo.saddleData.expFrac i).1)
      (fun i => listPolynomial (Expansion.SixTwo.saddleData.expFrac i).2)
      (Expansion.SixTwo.saddleData.point u) :=
  isAlgebraicSaddle_of_check hu Expansion.SixTwo.saddleData_check SixTwo.isSplittable
    irreducible_saddle_sixTwo exists_simpleRoot_saddle_sixTwo

/-- The saddle of the sum of `6₃` is algebraic. -/
theorem SixThree.isAlgebraicSaddle {u : ℂ} (hu : Expansion.SixThree.saddleData.root.IsRoot u) :
    IsAlgebraicSaddle Expansion.SixThree.sumData (relPolynomial Expansion.SixThree.saddleData.root.rel)
      (fun i => listPolynomial (Expansion.SixThree.saddleData.expFrac i).1)
      (fun i => listPolynomial (Expansion.SixThree.saddleData.expFrac i).2)
      (Expansion.SixThree.saddleData.point u) :=
  isAlgebraicSaddle_of_check hu Expansion.SixThree.saddleData_check SixThree.isSplittable
    irreducible_saddle_sixThree exists_simpleRoot_saddle_sixThree

/-- The saddle of the sum of `7₃` is algebraic. -/
theorem SevenThree.isAlgebraicSaddle {u : ℂ} (hu : Expansion.SevenThree.saddleData.root.IsRoot u) :
    IsAlgebraicSaddle Expansion.SevenThree.sumData (relPolynomial Expansion.SevenThree.saddleData.root.rel)
      (fun i => listPolynomial (Expansion.SevenThree.saddleData.expFrac i).1)
      (fun i => listPolynomial (Expansion.SevenThree.saddleData.expFrac i).2)
      (Expansion.SevenThree.saddleData.point u) :=
  isAlgebraicSaddle_of_check hu Expansion.SevenThree.saddleData_check SevenThree.isSplittable
    irreducible_saddle_sevenThree exists_simpleRoot_saddle_sevenThree

/-- The saddle of the sum of `7₄` is algebraic. -/
theorem SevenFour.isAlgebraicSaddle {u : ℂ} (hu : Expansion.SevenFour.saddleData.root.IsRoot u) :
    IsAlgebraicSaddle Expansion.SevenFour.sumData (relPolynomial Expansion.SevenFour.saddleData.root.rel)
      (fun i => listPolynomial (Expansion.SevenFour.saddleData.expFrac i).1)
      (fun i => listPolynomial (Expansion.SevenFour.saddleData.expFrac i).2)
      (Expansion.SevenFour.saddleData.point u) :=
  isAlgebraicSaddle_of_check hu Expansion.SevenFour.saddleData_check SevenFour.isSplittable
    irreducible_saddle_sevenFour exists_simpleRoot_saddle_sevenFour

/-- The saddle of the sum of `7₅` is algebraic. -/
theorem SevenFive.isAlgebraicSaddle {u : ℂ} (hu : Expansion.SevenFive.saddleData.root.IsRoot u) :
    IsAlgebraicSaddle Expansion.SevenFive.sumData (relPolynomial Expansion.SevenFive.saddleData.root.rel)
      (fun i => listPolynomial (Expansion.SevenFive.saddleData.expFrac i).1)
      (fun i => listPolynomial (Expansion.SevenFive.saddleData.expFrac i).2)
      (Expansion.SevenFive.saddleData.point u) :=
  isAlgebraicSaddle_of_check hu Expansion.SevenFive.saddleData_check SevenFive.isSplittable
    irreducible_saddle_sevenFive exists_simpleRoot_saddle_sevenFive

/-- The saddle of the sum of `7₆` is algebraic. -/
theorem SevenSix.isAlgebraicSaddle {u : ℂ} (hu : Expansion.SevenSix.saddleData.root.IsRoot u) :
    IsAlgebraicSaddle Expansion.SevenSix.sumData (relPolynomial Expansion.SevenSix.saddleData.root.rel)
      (fun i => listPolynomial (Expansion.SevenSix.saddleData.expFrac i).1)
      (fun i => listPolynomial (Expansion.SevenSix.saddleData.expFrac i).2)
      (Expansion.SevenSix.saddleData.point u) :=
  isAlgebraicSaddle_of_check hu Expansion.SevenSix.saddleData_check SevenSix.isSplittable
    irreducible_saddle_sevenSix exists_simpleRoot_saddle_sevenSix

/-- The saddle of the sum of `7₇` is algebraic. -/
theorem SevenSeven.isAlgebraicSaddle {u : ℂ} (hu : Expansion.SevenSeven.saddleData.root.IsRoot u) :
    IsAlgebraicSaddle Expansion.SevenSeven.sumData (relPolynomial Expansion.SevenSeven.saddleData.root.rel)
      (fun i => listPolynomial (Expansion.SevenSeven.saddleData.expFrac i).1)
      (fun i => listPolynomial (Expansion.SevenSeven.saddleData.expFrac i).2)
      (Expansion.SevenSeven.saddleData.point u) :=
  isAlgebraicSaddle_of_check hu Expansion.SevenSeven.saddleData_check SevenSeven.isSplittable
    irreducible_saddle_sevenSeven exists_simpleRoot_saddle_sevenSeven

end VolumeConjecture.ModularityAux

end
