import Canon.Other.Proofs.Lemmas.Category.NegligibleQuotient.Functor
import Canon.Other.Proofs.Lemmas.Category.Ribbon.FunctorDim
import Canon.Other.Proofs.Lemmas.Category.Split.Rigid
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Level
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Pivotal
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Splitting
import Canon.Other.Proofs.QuantumGroup.TiltingCategory.Level
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The simple objects of a category of `sl₂` at a level

A category of `sl₂` at the level `ℓ` is split by `ℓ - 1` objects, of dimensions the quantum
integers `[1], …, [ℓ - 1]`, and the second times the last is the one before the last.

## Main results

* `Canon.LusztigSpecialisation.exists_splittingFamily_of_isLevelCategory`
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

section Transport

variable {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C]
  {D : Type*} [Category D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] [RibbonCategory D]

/-- A linear ribbon equivalence pulls back a splitting family, its dimensions and its products. -/
theorem IsRibbonFunctor.exists_splittingFamily {F : C ⥤ D} [F.Monoidal] [F.Additive] [F.Linear ℂ]
    [F.IsEquivalence] (hF : IsRibbonFunctor F) {ι : Type} {t : ι → D}
    (ht : IsSplittingFamily ℂ t) {c : ι → ℂ} (hc : ∀ a, catDim (t a) = c a • 𝟙 (𝟙_ D)) :
    ∃ s : ι → C, IsSplittingFamily ℂ s ∧ (∀ a, catDim (s a) = c a • 𝟙 (𝟙_ C)) ∧
      ∀ a b d, Nonempty (t a ⊗ t b ≅ t d) → Nonempty (s a ⊗ s b ≅ s d) := by
  have : F.asEquivalence.functor.Linear ℂ := inferInstanceAs (F.Linear ℂ)
  have : F.asEquivalence.functor.Additive := inferInstanceAs F.Additive
  have : F.asEquivalence.inverse.Additive := F.asEquivalence.inverse_additive
  let e (a) : F.obj (F.asEquivalence.inverse.obj (t a)) ≅ t a :=
    F.asEquivalence.counitIso.app (t a)
  refine ⟨fun a => F.asEquivalence.inverse.obj (t a), ht.map_of_isEquivalence _, fun a => ?_,
    fun a b d ⟨i⟩ => ⟨F.preimageIso ((Functor.Monoidal.μIso F _ _).symm ≪≫
      tensorIso (e a) (e b) ≪≫ i ≪≫ (e d).symm)⟩⟩
  refine F.map_injective ?_
  rw [← cancel_epi (ε F), ← cancel_mono (η F), Category.assoc, hF.map_catDim, catDim_congr (e a),
    hc, F.map_smul, F.map_id, Linear.comp_smul, Category.comp_id, Linear.smul_comp,
    Functor.Monoidal.ε_η]

end Transport

namespace LusztigSpecialisation

open CartanDatum (typeA)

/-- The parameter of `sl₂` at `ℓ` squares to a primitive `ℓ`-th root of unity. -/
lemma isPrimitiveRoot_levelParameter_sq {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    IsPrimitiveRoot (((typeA 1).levelRoot ℓ ^ (typeA 1).weightDenominator) ^ 2 : ℂˣ) ℓ := by
  refine (IsPrimitiveRoot.coe_units_iff).1 ?_
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, CartanDatum.levelRoot, Units.val_mk0,
    NaturalModule.weightDenominator_A1, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  convert Complex.isPrimitiveRoot_exp ℓ hℓ using 2
  push_cast
  ring

section Quotient

variable {ζ : ℂˣ} {ℓ : ℕ} (hne : ∀ m, m + 1 < ℓ → qNat ζ (m + 1) ≠ 0)

attribute [local instance] rankOneRightRigid

/-- The classes of the simple Weyl modules split the quotient of the pivotal structure of `K`,
with the quantum integers as dimensions, and the last is moved down by the natural module. -/
theorem weylTilting_quotient_facts (hzero : qNat ζ ℓ = 0) {s : ℂˣ} (hs : s ^ 2 = ζ) (h1 : 1 < ℓ)
    (P : PivotalCategory (RankOneTilting ζ)) (hP : P = tiltingPivotal ζ) :
    let w : Fin (ℓ - 1) → RankOneTilting ζ :=
      fun a => weylTilting hne a (lt_of_lt_of_le a.2 (Nat.sub_le ℓ 1))
    IsSplittingFamily ℂ (fun a => (NegligibleQuotient.functor (RankOneTilting ζ)).obj (w a)) ∧
      (∀ a, catDim (w a) = qNat ζ ((a : ℕ) + 1) • 𝟙 (𝟙_ (RankOneTilting ζ))) ∧
      ∀ h : 3 ≤ ℓ, Nonempty
        ((NegligibleQuotient.functor (RankOneTilting ζ)).obj
            (w ⟨1, by omega⟩ ⊗ w ⟨ℓ - 2, by omega⟩) ≅
          (NegligibleQuotient.functor (RankOneTilting ζ)).obj (w ⟨ℓ - 3, by omega⟩)) := by
  subst hP
  let := tiltingPivotal ζ
  intro w
  let F := NegligibleQuotient.functor (RankOneTilting ζ)
  have := isSpherical_rankOne hs
  refine ⟨isSplittingFamily_weylClass (rankOneSplits_all (hne := hne) hzero h1), fun a => ?_,
    fun h => ?_⟩
  · rw [← catTrace_id]
    refine ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext
      (LinearMap.ext_ring ?_)))
    rw [← one_smul ℂ (𝟙 (w a))]
    refine (catTrace_smul_id_weyl _ _ 1).trans ?_
    show (1 : ℂ) * qNat ζ _ = qNat ζ _ * (1 : ℂ)
    exact mul_comm _ _
  obtain ⟨j, rfl⟩ : ∃ j, ℓ = j + 3 := ⟨ℓ - 3, by omega⟩
  obtain ⟨i₀, p₀, i₂, p₂, h₀, -, htot⟩ :=
    exists_clebschGordan (ζ := ζ) (j := j) fun m hm => hne m (by omega)
  let B : RankOneTilting ζ := weylTilting hne (j + 2) (by omega)
  let A : RankOneTilting ζ := weylTilting hne j (by omega)
  let Q : RankOneTilting ζ := weylTilting hne 1 (by omega) ⊗ weylTilting hne (j + 1) (by omega)
  let a₀ : Q ⟶ A := ObjectProperty.homMk p₀
  let b₀ : A ⟶ Q := ObjectProperty.homMk i₀
  let a₂ : Q ⟶ B := ObjectProperty.homMk p₂
  let b₂ : B ⟶ Q := ObjectProperty.homMk i₂
  have hid : a₀ ≫ b₀ + a₂ ≫ b₂ = 𝟙 Q := ObjectProperty.hom_ext _ htot
  have hB : F.map (𝟙 B) = F.map 0 := (NegligibleQuotient.map_eq_map_iff _ _).2 (by
    rw [sub_zero, isNegligible_id_weylTilting_iff, hzero])
  have hB' : F.map (a₂ ≫ b₂) = 0 := by
    rw [← Category.id_comp b₂, F.map_comp, F.map_comp, hB, F.map_zero, Limits.zero_comp,
      Limits.comp_zero]
  exact ⟨{
    hom := F.map a₀
    inv := F.map b₀
    hom_inv_id := by
      rw [← F.map_comp, ← CategoryTheory.Functor.map_id]
      show F.map (a₀ ≫ b₀) = F.map (𝟙 Q)
      rw [← hid, F.map_add, hB', add_zero]
    inv_hom_id := by
      rw [← F.map_comp, ← CategoryTheory.Functor.map_id]
      exact congrArg F.map (ObjectProperty.hom_ext _ h₀) }⟩

end Quotient

/-- A category of `sl₂` at the level `ℓ` is split by `ℓ - 1` objects of dimensions the quantum
integers, the second times the last being the one before the last. -/
theorem exists_splittingFamily_of_isLevelCategory {ℓ : ℕ} {C : Type 1} [Category.{0} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [RibbonCategory C] (hℓ : 2 ≤ ℓ) (h : IsLevelCategory (typeA 1) ℓ Set.univ C) :
    ∃ s : Fin (ℓ - 1) → C, IsSplittingFamily ℂ s ∧
      (∀ a, catDim (s a) =
        qNat ((typeA 1).levelRoot ℓ ^ (typeA 1).weightDenominator) ((a : ℕ) + 1) • 𝟙 (𝟙_ C)) ∧
      ∀ h : 3 ≤ ℓ,
        Nonempty (s ⟨1, by omega⟩ ⊗ s ⟨ℓ - 2, by omega⟩ ≅ s ⟨ℓ - 3, by omega⟩) := by
  obtain ⟨-, -, -, -, h1, h2, hB, hT, hR, hθ, F, hM, hF, hFa, hFl, hFf, hFt, hess⟩ := h
  let ζ := (typeA 1).levelRoot ℓ ^ (typeA 1).weightDenominator
  let := DualClosed.rightRigidCategory (tiltingModules (typeA 1) ζ)
  have hq := isPrimitiveRoot_levelParameter_sq (by omega : ℓ ≠ 0)
  have hs : (typeA 1).levelRoot ℓ ^ 2 = ζ :=
    (congrArg ((typeA 1).levelRoot ℓ ^ ·) NaturalModule.weightDenominator_A1).symm
  have hw := NaturalModule.isLongestWord_A1
  have hne := qNat_succ_ne_zero_of_isPrimitiveRoot hℓ hq
  obtain ⟨hsplit, hdim, hfus⟩ := weylTilting_quotient_facts hne
    (qNat_eq_zero_of_isPrimitiveRoot hℓ hq) hs hℓ _
    (pivotalCategory_eq_tiltingPivotal hs (isRankOneBraiding_of_commutor hs (hR [0] hw)) hT
      (hθ [0] hw))
  let Q := NegligibleQuotient.functor (RankOneTilting ζ)
  let w : Fin (ℓ - 1) → RankOneTilting ζ :=
    fun a => weylTilting hne a (lt_of_lt_of_le a.2 (Nat.sub_le ℓ 1))
  have : F.EssSurj := ⟨fun Y => (hess Y).2 ⟨Y.as, fun _ _ => trivial, ⟨Iso.refl _⟩⟩⟩
  have : F.IsEquivalence := {}
  have hQ (a) : catDim (Q.obj (w a)) = qNat ζ ((a : ℕ) + 1) • 𝟙 (𝟙_ _) := by
    refine Eq.trans (NegligibleQuotient.isRibbonFunctor_functor.map_catDim (w a)).symm ?_
    rw [hdim a, NegligibleQuotient.map_smul]
    simp only [Linear.smul_comp, Linear.comp_smul]
    exact congrArg _ (Functor.Monoidal.ε_η (F := Q))
  obtain ⟨s, hs1, hs2, hs3⟩ := hF.exists_splittingFamily hsplit hQ
  exact ⟨s, hs1, hs2, fun h3 => hs3 _ _ _
    ((hfus h3).map fun i => Functor.Monoidal.μIso Q _ _ ≪≫ i)⟩

end LusztigSpecialisation

end Canon

end
