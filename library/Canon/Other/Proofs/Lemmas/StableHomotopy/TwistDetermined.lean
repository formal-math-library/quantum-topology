import Canon.Other.Proofs.Lemmas.StableHomotopy.ClassDifference
import Canon.Other.Proofs.Lemmas.StableHomotopy.PositiveStageConnectivity
import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistVanishing
import Canon.Other.Proofs.StableHomotopy.StableRestriction

/-!
# Classes on the twist of the stable bordism spectrum

A class from the twist of `MTH` to the twist of the target of theories in dimension `n` is
determined by its underlying class and its restriction to the positive part in dimension `n`: the
stabilisation of that part is onto below degree `n` and one to one below degree `n - 1`, and the
target has top degree `n + 1` with no element of order two there.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Spectrum

variable {J : Spectrum}

/-- The target of theories in dimension `n` has no stable homotopy above degree `n + 1`. -/
theorem IsAndersonDual.subsingleton_theoryTarget_above (hJ : IsAndersonDual J) {n : ℕ} {k : ℤ}
    (hk : (n : ℤ) + 1 < k) : Subsingleton ((theoryTarget J n).StableHomotopyGroup k) :=
  have := hJ.subsingleton_pos (k := k - ((n + 1 : ℕ) : ℤ)) (by push_cast; omega)
  @Equiv.subsingleton _ _ (J.shiftHomotopyEquiv (n + 1) k) this

/-- In degree `n + 1` that target has no class of order two. -/
theorem IsAndersonDual.eq_zero_of_add_self_theoryTarget (hJ : IsAndersonDual J) {n : ℕ}
    (d : (theoryTarget J n).StableHomotopyGroup ((n : ℤ) + 1)) (hd : d + d = 0) : d = 0 := by
  let f : (theoryTarget J n).StableHomotopyGroup ((n : ℤ) + 1) →+
      J.StableHomotopyGroup ((n : ℤ) + 1 - ((n + 1 : ℕ) : ℤ)) :=
    AddMonoidHom.mk' (J.ofShift (n + 1) _) fun a b => ofShift_add a b
  have hf : Function.Injective f := (J.shiftHomotopyEquiv (n + 1) _).injective
  have h₀ : IsAddTorsionFree (J.StableHomotopyGroup ((n : ℤ) + 1 - ((n + 1 : ℕ) : ℤ))) := by
    rw [show (n : ℤ) + 1 - ((n + 1 : ℕ) : ℤ) = 0 by push_cast; ring]
    exact hJ.isAddTorsionFree_zeroth
  have := hf.isAddTorsionFree
  exact (nsmul_eq_zero_iff_right (two_ne_zero : (2 : ℕ) ≠ 0)).1 ((two_nsmul d).trans hd)

namespace StableSymmetryType.Splitting

variable {P : StableSymmetryType} {n : ℕ} {hn : 0 < n}
  (σ : P.Splitting (n - 1) n (disjoint_last_auxiliary hn))

/-- Two classes on the twist of `MTH` with equal underlying class and equal restriction to the
positive part in dimension `n` are equal. -/
theorem eq_of_forget_of_restrict (h₁ : n = 1 → P.HasTimeReversal) (hJ : IsAndersonDual J)
    (G G' : BorelHomotopyClasses (gammaTwistFunctor.obj P.stableBordismSpectrum)
      (gammaTwistFunctor.obj (theoryTarget J n)))
    (hf : borelForgetClasses.map G = borelForgetClasses.map G')
    (hr : (borelEquivalences TwoGroup).Q.map
        (gammaTwistFunctor.map (σ.stabilisation hn).positive) ≫ G =
      (borelEquivalences TwoGroup).Q.map
        (gammaTwistFunctor.map (σ.stabilisation hn).positive) ≫ G') :
    G = G' := by
  refine eq_of_twistDifference_eq_trivial
    (eq_trivial_of_forget_of_restrict (σ.stabilisation hn).positive (m := n)
      (fun k hk => hJ.subsingleton_theoryTarget_above hk) hJ.eq_zero_of_add_self_theoryTarget
      (fun k hk => σ.surjective_toStable_stage h₁ hk)
      (fun k hk => (σ.bijective_toStable_stage h₁ hk).1)
      (forget_twistDifference_eq_trivial hf) ?_)
  exact (comp_twistDifference _ _ _).trans ((congrArg (twistDifference · _) hr).trans
    (twistDifference_self _))

end StableSymmetryType.Splitting

end StableHomotopy

end Canon

end
