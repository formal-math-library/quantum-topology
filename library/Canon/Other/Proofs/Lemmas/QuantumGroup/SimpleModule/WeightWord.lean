import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord.Weights
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightTrace

/-!
# Words of simple reflections and the pairing

The products of simple reflections of a word keep the pairing of weights with the root lattice,
and a word of the longest element sends non-negative elements to non-positive ones.
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} {D : CartanDatum I}

/-- Words keep the pairing. -/
lemma weightPairing_weightWord : ∀ (u : List I) (μ : I → ℤ) (x : I →₀ ℤ),
    D.weightPairing (D.weightWord u μ) (D.wordProd u x) = D.weightPairing μ x
  | [], μ, x => by simp
  | i :: u, μ, x => by
    rw [weightWord_cons, wordProd_cons, LinearEquiv.mul_apply,
      weightPairing_reflection_simpleReflection, weightPairing_weightWord u μ x]

/-- A word of the longest element sends non-negative elements to non-positive ones. -/
lemma IsLongestWord.wordProd_nonpos {w : List I} (hw : D.IsLongestWord w) {x : I →₀ ℤ}
    (hx : 0 ≤ x) : D.wordProd w x ≤ 0 := by
  conv_lhs => rw [← x.sum_single]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_nonpos fun l _ => ?_
  rw [show single l (x l) = x l • single l (1 : ℤ) by simp, map_smul]
  exact smul_nonpos_of_nonneg_of_nonpos (hx l) (hw.2 l)

/-- The reversed word of the longest element also turns `2ρ` into its negative. -/
lemma IsLongestWord.wordProd_reverse_twoRho {w : List I} (hw : D.IsLongestWord w)
    [Fintype I] (hD : D.IsFiniteType) : D.wordProd w.reverse D.twoRho = -D.twoRho := by
  have e := LinearEquiv.congr_fun (D.wordProd_reverse_mul w) D.twoRho
  rw [LinearEquiv.mul_apply, hw.wordProd_twoRho hD, map_neg] at e
  simpa using congrArg Neg.neg e

end Canon.CartanDatum

end
