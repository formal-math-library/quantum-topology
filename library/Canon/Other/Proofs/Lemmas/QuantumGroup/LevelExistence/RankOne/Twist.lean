import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelExistence.RankOne.Tilting
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Twist
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Existence

/-!
# Twists of quantum `sl₂` at a level

The twist of the simple object of weight `a` at level `k` is `exp (π i a (a + 2) / (2 (k + 2)))`.

## Main results

* `Canon.Sl2Level.twistValue`, `Canon.Sl2Level.twist_simpleObj`.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.Sl2Level

open LusztigSpecialisation
open CartanDatum (typeA)

/-- The twist of the simple object of weight `a` at level `k`. -/
def twistValue (k a : ℕ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (a * (a + 2)) / (2 * (k + 2)))

/-- The twist of the Weyl module of weight `a`. -/
theorem twist_weyl {k : ℕ} (a : ℕ) (ha : a < k + 2) :
    (RibbonCategory.twist (weyl k a ha)).hom = twistValue k a • 𝟙 (weyl k a ha) := by
  refine (twist_weylTilting qNat_param_ne_zero ha _ (isInverseRibbonAction_rMatrixRibbonOf
    (levelRoot_sq k) (isRankOneBraiding_rankOneBraided (levelRoot_sq k)) (weyl k a ha))).trans ?_
  congr 1
  rw [CartanDatum.levelRoot, Units.val_pow_eq_pow_val, Units.val_mk0,
    NaturalModule.weightDenominator_A1, ← Complex.exp_nat_mul, twistValue]
  congr 1
  push_cast
  ring

/-- The twist of the simple object of weight `a`. -/
theorem twist_simpleObj {k : ℕ} (a : Fin (k + 1)) :
    (RibbonCategory.twist (simpleObj k a)).hom = twistValue k a • 𝟙 (simpleObj k a) := by
  refine (congrArg (proj k).map (twist_weyl (k := k) a (Nat.lt_succ_of_lt a.2))).trans ?_
  rfl

end Canon.Sl2Level

end
