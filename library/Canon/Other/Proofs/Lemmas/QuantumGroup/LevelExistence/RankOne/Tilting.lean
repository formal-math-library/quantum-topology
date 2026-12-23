import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.LevelClasses
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.QuotientFusion
import Canon.Other.Proofs.Lemmas.Category.NegligibleQuotient.Spherical
import Canon.Other.Proofs.Lemmas.Category.Ribbon.Spherical

/-!
# The quotient of tilting modules of quantum `sl₂` at a level

At level `k`, so `ℓ = k + 2`, the tilting modules at `q = exp (π i / ℓ)` are a ribbon category by
the R-matrix, and their quotient by negligible morphisms is a fusion category split by the classes
of the Weyl modules of weight `0, …, k`.

## Main definitions and results

* `Canon.Sl2Level k`, with its abelian, rigid, braided and ribbon structures.
* `Canon.Sl2Level.simpleObj k a`, `Canon.Sl2Level.isSplittingFamily`.
* `Canon.Sl2Level.isFusionCategory`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon

open LusztigSpecialisation
open CartanDatum (typeA)

namespace Sl2Level

/-- The parameter `q = exp (π i / (k + 2))` at level `k`. -/
abbrev param (k : ℕ) : ℂˣ :=
  (typeA 1).levelRoot (k + 2) ^ (typeA 1).weightDenominator

/-- The root of the parameter squares to it. -/
theorem levelRoot_sq (k : ℕ) : (typeA 1).levelRoot (k + 2) ^ 2 = param k :=
  (congrArg ((typeA 1).levelRoot (k + 2) ^ ·) NaturalModule.weightDenominator_A1).symm

/-- The tilting modules of quantum `sl₂` at level `k`. -/
abbrev Tilting (k : ℕ) : Type 1 :=
  RankOneTilting (param k)

instance (k : ℕ) : RightRigidCategory (Tilting k) :=
  DualClosed.rightRigidCategory (tiltingModules (typeA 1) (param k))

instance (k : ℕ) : BraidedCategory (Tilting k) :=
  rankOneBraided (levelRoot_sq k)

instance (k : ℕ) : RibbonCategory (Tilting k) :=
  rMatrixRibbonOf (levelRoot_sq k) (isRankOneBraiding_rankOneBraided (levelRoot_sq k))

/-- The pivotal structure of the twist is that of `K`. -/
theorem pivotalCategory_eq (k : ℕ) :
    (RibbonCategory.pivotalCategory : PivotalCategory (Tilting k)) = tiltingPivotal (param k) :=
  pivotalCategory_eq_tiltingPivotal (levelRoot_sq k)
    (isRankOneBraiding_rankOneBraided (levelRoot_sq k)) _
    (isInverseRibbonAction_rMatrixRibbonOf (levelRoot_sq k)
      (isRankOneBraiding_rankOneBraided (levelRoot_sq k)))

/-- The quantum integers up to `[k + 1]` do not vanish. -/
theorem qNat_param_ne_zero {k : ℕ} (m : ℕ) (hm : m + 1 < k + 2) : qNat (param k) (m + 1) ≠ 0 :=
  qNat_succ_ne_zero_of_isPrimitiveRoot (Nat.le_add_left 2 k)
    (isPrimitiveRoot_levelParameter_sq (Nat.succ_ne_zero _)) m hm

/-- The quantum integer `[k + 2]` vanishes. -/
theorem qNat_param_eq_zero (k : ℕ) : qNat (param k) (k + 2) = 0 :=
  qNat_eq_zero_of_isPrimitiveRoot (Nat.le_add_left 2 k)
    (isPrimitiveRoot_levelParameter_sq (Nat.succ_ne_zero _))

/-- The Weyl module of weight `j ≤ k + 1`. -/
abbrev weyl (k j : ℕ) (hj : j < k + 2) : Tilting k :=
  weylTilting (ℓ := k + 2) qNat_param_ne_zero j hj

instance (k : ℕ) : IsAdditiveSpherical ℂ (Tilting k) where
  trace_eq := RibbonCategory.isSpherical.trace_eq
  finiteDimensional :=
    (isAdditiveSpherical_rankOne (levelRoot_sq k)).finiteDimensional
  unit_bijective := (isAdditiveSpherical_rankOne (levelRoot_sq k)).unit_bijective

/-- The Weyl module of weight `k + 1` is negligible. -/
theorem isNegligible_id_weyl_top (k : ℕ) :
    IsNegligible (𝟙 (weyl k (k + 1) (Nat.lt_succ_self _))) := by
  have key : ∀ P : PivotalCategory (Tilting k), P = tiltingPivotal (param k) →
      letI := P
      IsNegligible (𝟙 (weyl k (k + 1) (Nat.lt_succ_self _))) := by
    rintro P rfl
    exact (isNegligible_id_weylTilting_iff (ℓ := k + 2) qNat_param_ne_zero _).2 (qNat_param_eq_zero
        k)
  exact key _ (pivotalCategory_eq k)

end Sl2Level

/-- The category of quantum `sl₂` at level `k`: tilting modules modulo negligible morphisms. -/
abbrev Sl2Level (k : ℕ) : Type 1 :=
  NegligibleQuotient (Sl2Level.Tilting k)

namespace Sl2Level

/-- The quotient functor. -/
abbrev proj (k : ℕ) : Tilting k ⥤ Sl2Level k :=
  NegligibleQuotient.functor (Tilting k)

/-- The simple object of weight `a`. -/
def simpleObj (k : ℕ) (a : Fin (k + 1)) : Sl2Level k :=
  (proj k).obj (weyl k a (Nat.lt_succ_of_lt a.2))

/-- The simples split the category. -/
theorem isSplittingFamily (k : ℕ) : IsSplittingFamily ℂ (simpleObj k) :=
  (weylTilting_quotient_facts (ℓ := k + 2) qNat_param_ne_zero (qNat_param_eq_zero k)
    (levelRoot_sq k) (Nat.le_add_left 2 k) _ (pivotalCategory_eq k)).1

instance (k : ℕ) : HasFiniteBiproducts (Sl2Level k) := by
  have := tiltingModules_hasFiniteBiproducts (D := typeA 1) (ζ := param k)
  exact NegligibleQuotient.hasFiniteBiproducts (C := Tilting k)

instance (k : ℕ) : HasFiniteProducts (Sl2Level k) := inferInstance

instance (k : ℕ) : HasKernels (Sl2Level k) := (isSplittingFamily k).abelian_exists.1

instance (k : ℕ) : HasCokernels (Sl2Level k) := (isSplittingFamily k).abelian_exists.2.1

instance (k : ℕ) : IsNormalMonoCategory (Sl2Level k) := (isSplittingFamily k).abelian_exists.2.2.1

instance (k : ℕ) : IsNormalEpiCategory (Sl2Level k) := (isSplittingFamily k).abelian_exists.2.2.2

instance (k : ℕ) : Abelian (Sl2Level k) where

instance (k : ℕ) : LeftRigidCategory (Sl2Level k) where
  leftDual X := { leftDual := Xᘁ, exact := exactPairingDualSelf X }

instance (k : ℕ) : RigidCategory (Sl2Level k) where

instance isFusionCategory (k : ℕ) : IsFusionCategory ℂ (Sl2Level k) :=
  have : IsAdditiveSpherical ℂ (Sl2Level k) := NegligibleQuotient.isAdditiveSpherical
  (Sl2Level.isSplittingFamily k).isFusionCategory

end Sl2Level

end Canon

end
