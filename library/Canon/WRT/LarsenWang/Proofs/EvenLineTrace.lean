/-
Coloured numbers and Hopf links in the even part of the level of quantum `sl₂`.
-/
import Canon.Bridge.Proofs.WRT.StarSurgery.LevelColour
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.ColouringSumBracket
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertModel.Pieces
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LineTrace

/-!
# Traces in the even part of the level of `sl₂`

A coloured number of a closed word in even weights is the closed trace of its letters on the
simple objects of `PSU(2)_k`, and the Hopf link and the dimensions of these objects are those of
the level `k` of `SU(2)`.

## Main results

* `Canon.Sl2Level.eq_lineTrace_of_isColouredInvariant`
* `Canon.Sl2Level.hopfLinkScalar_integerObj`
* `Canon.Sl2Level.qdim_integerObj_eq_suQuantumDimension`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.Sl2Level

open LusztigSpecialisation BraidLine BraidGroup BraidWord CableFormula
open CartanDatum (typeA suLevelRoot)

variable {k : ℕ}

/-- The parameters of the root of the level of `SU(2)`. -/
theorem quantumParameter_suLevelRoot_two (k : ℕ) :
    (typeA 1).quantumParameter (suLevelRoot 2 k) = param k ∧
      (typeA 1).rMatrixRoot (suLevelRoot 2 k) = (typeA 1).levelRoot (k + 2) ∧
      param k = suLevelRoot 2 k ^ 2 := by
  have hN : (typeA 1).connectionIndex = 2 := by
    rw [CartanDatum.TypeA.isFiniteType.connectionIndex_eq_natAbs_det]
    simp [CartanDatum.typeA, CartanMatrix.A]
  refine ⟨?_, ?_, ?_⟩
  · rw [CartanDatum.quantumParameter, hN, ← levelRoot_sq k]
    rfl
  · rw [CartanDatum.rMatrixRoot, hN, NaturalModule.weightDenominator_A1, Nat.div_self two_pos,
      pow_one]
    rfl
  · rw [← levelRoot_sq k]
    rfl

/-- The coloured number of a closed word in even weights is the closed trace of its letters on the
simple objects. -/
theorem eq_lineTrace_of_isColouredInvariant
    [IsFiniteSemisimpleSpherical ℂ (integer k).prop.FullSubcategory] {J : Type} [Fintype J] {n : ℕ} {w : BraidWord n}
    (c : Fin n → J) (b : J → Fin (k / 2 + 1))
    (hv : top (List.ofFn c) (natLetters w.reverse) = List.ofFn c) {x : ℂ}
    (hx : IsColouredInvariant (typeA 1) (param k) ((typeA 1).levelRoot (k + 2))
      (fun j => WeylModule (typeA 1) (param k) fun _ => 2 * (b j : ℕ))
      (ofWord w) c x) :
    x = lineTrace ℂ integerObj (List.ofFn (b ∘ c)) (natLetters w.reverse) := by
  let T : J → Tilting k := fun j => weyl k (2 * (b j : ℕ)) (by have := (b j).2; omega)
  have h₀ := IsColouredInvariant.eq_endScalar_catTrace (P := tiltingModules (typeA 1) (param k))
    (X := T) CartanDatum.TypeA.isFiniteType (isRMatrixCommutor_rankOneBraiding (levelRoot_sq k))
    (isInverseRibbonAction_rMatrixRibbonOf (levelRoot_sq k)
      (isRankOneBraiding_rankOneBraided (levelRoot_sq k))) hx hv
  have h₁ := endScalar_catTrace_act_map (F := (integer k).prop.ι) (k := ℂ)
    isRibbonFunctor_integer_ι (fun j => integerObj (b j)) hv
  have h₂ := endScalar_catTrace_act_map (F := proj k) (k := ℂ)
    NegligibleQuotient.isRibbonFunctor_functor T hv
  rw [h₀]
  refine (h₂.symm.trans h₁).trans ?_
  refine ((lineTrace_eq (k := ℂ) (f := fun j => integerObj (b j)) hv).trans rfl).symm.trans ?_
  have hb : top ((List.ofFn c).map b) (natLetters w.reverse) = (List.ofFn c).map b := by
    rw [top_map, hv]
  rw [← List.map_ofFn, lineTrace_eq hv, lineTrace_eq hb]
  exact (closedTrace_map _ b hv hb).symm

/-- The dimension of a simple object is that of the level of `SU(2)`. -/
theorem qdim_integerObj_eq_suQuantumDimension (a : Fin (k / 2 + 1)) :
    qdim ℂ (integerObj a) = CartanDatum.suQuantumDimension 2 k fun _ => 2 * (a : ℕ) := by
  rw [qdim_integerObj, CartanDatum.suQuantumDimension_two, colorWeight, pow_mul, neg_one_sq,
    one_pow, one_mul, qInt_natCast]
  refine congrArg (fun q => qNat q _) ?_
  exact (quantumParameter_suLevelRoot_two k).2.2

/-- The Hopf link of two simple objects is the Hopf value of the level of `SU(2)`. -/
theorem hopfLinkScalar_integerObj (a b : Fin (k / 2 + 1)) :
    hopfLinkScalar ℂ (integerObj b) (integerObj a) =
      CartanDatum.suHopfValue 2 k (fun _ => 2 * (a : ℕ)) (fun _ => 2 * (b : ℕ)) := by
  have hfin : (typeA 1).IsFiniteType := CartanDatum.TypeA.isFiniteType
  let T : Fin (k / 2 + 1) → Tilting k := fun c => weyl k (2 * (c : ℕ)) (by have := c.2; omega)
  have h : hopfLinkScalar ℂ (integerObj b) (integerObj a) = hopfLinkScalar ℂ (T b) (T a) := by
    refine Eq.trans ?_ (NegligibleQuotient.hopfLinkScalar_functor_obj (k := ℂ) (T b) (T a))
    have hs := congrArg (fun f => f.hom) (endScalar_smul_id (k := ℂ)
      (catTrace ((β_ (integerObj b) (integerObj a)).hom ≫ (β_ (integerObj a) (integerObj b)).hom)))
    refine ((endScalar_eq_iff (k := ℂ) (X := 𝟙_ (Sl2Level k))).2 ?_).symm
    exact hs.symm
  rw [h, hopfLinkScalar_eq_weightedCharacterSum (tiltingModules (typeA 1) (param k)) hfin
    (X := T b) (Y := T a) (n := fun _ => 2 * (b : ℕ)) (LinearEquiv.refl _ _)
    (isRMatrixCommutor_rankOneBraiding (levelRoot_sq k))
    (isInverseRibbonAction_rMatrixRibbonOf (levelRoot_sq k)
      (isRankOneBraiding_rankOneBraided (levelRoot_sq k)))]
  have hd : qdim ℂ (T b) = CartanDatum.suQuantumDimension 2 k fun _ => 2 * (b : ℕ) := by
    rw [← qdim_integerObj_eq_suQuantumDimension, qdim_fullSubcategory ℂ (integer k)]
    exact (NegligibleQuotient.qdim_functor_obj (k := ℂ) (T b)).symm
  have step : ∀ z w : ℂˣ, z = param k → w = (typeA 1).levelRoot (k + 2) →
      weightedCharacterSum (typeA 1) z (WeylModule (typeA 1) z fun _ => 2 * (a : ℕ)) w
          ((fun i => ((2 * (b : ℕ) : ℕ) : ℤ)) + (typeA 1).weylVector) =
        weightedCharacterSum (typeA 1) (param k) (T a).obj ((typeA 1).levelRoot (k + 2))
          ((fun i => ((2 * (b : ℕ) : ℕ) : ℤ)) + (typeA 1).weylVector) := by
    rintro _ _ rfl rfl
    rfl
  rw [hd, CartanDatum.suHopfValue]
  refine congrArg (· * _) (Eq.symm ?_)
  exact step _ _ (hfin.quantumParameter_kirbyLevelRoot (k + 2))
    (hfin.rMatrixRoot_kirbyLevelRoot (k + 2))

end Canon.Sl2Level

end
