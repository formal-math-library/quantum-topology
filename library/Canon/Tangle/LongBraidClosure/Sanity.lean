/-
Tests for the long knot of a braid, `TangleB.FT.longBraidClosure`.
-/
import Canon.Tangle.LongBraidClosure
import Canon.Tangle.FramedRibbon.Sanity
import Canon.Lemmas.ModifiedTrace.BraidClosure
import Canon.Lemmas.Tangle.Ribbon.FTRibbon
import Canon.Lemmas.Tangle.Ribbon.CircleDimension

namespace TangleB.LongBraidClosureSanity

open CategoryTheory MonoidalCategory Braid.BraidGroup

/-! ### The closing arcs -/

/-- The arc that closes a strand from above is the plain cap: in `FT` the evaluation on the
other side of the generating object, made of its twist, the braiding and the cap on the left of
the strand, is the class of the cap on the right of the strand. -/
theorem twistedEvaluation_generator :
    ModifiedTrace.twistedEvaluation FT.twist (FT.of [true]) =
      (FramedHom.cap false : FT.of [true] ⊗ FT.of [false] ⟶ 𝟙_ FT) := by
  have h := @Pivotal.rightPartialTrace_braiding_hom_comp_evaluation FT _ _ _ (FT.of [true])
    (FT.of [true])ᘁ _ (FT.strandPairing' true)
  have hc : @Pivotal.rightPartialTrace FT _ _ (FT.of [true]) (FT.of [true])ᘁ _
      (FT.strandPairing' true) _ _ (β_ (FT.of [true]) (FT.of [true])).hom =
      FT.twist.hom.app (FT.of [true]) :=
    ((FramedRibbonSanity.twist_app_singleton_eq_curl true).trans (by
      rw [FramedRibbonSanity.evaluation_leftDual_singleton]; rfl)).symm
  rw [hc] at h
  exact h

/-- Closing the second of two strands directed downwards, in pictures: a cup below on the right
of the first strand, the given tangle on the two strands directed downwards, and a cap above on
the right of the first strand. -/
theorem rightPartialTrace_generator
    (b : FT.of [true] ⊗ FT.of [true] ⟶ FT.of [true] ⊗ FT.of [true]) :
    ModifiedTrace.rightPartialTrace FT.twist (FT.of [true]) b =
      (ρ_ (FT.of [true])).inv ≫
        FT.of [true] ◁ (FramedHom.cup true : 𝟙_ FT ⟶ FT.of [true] ⊗ FT.of [false]) ≫
        (α_ (FT.of [true]) (FT.of [true]) (FT.of [false])).inv ≫ b ▷ FT.of [false] ≫
        (α_ (FT.of [true]) (FT.of [true]) (FT.of [false])).hom ≫
        FT.of [true] ◁ (FramedHom.cap false : FT.of [true] ⊗ FT.of [false] ⟶ 𝟙_ FT) ≫
        (ρ_ (FT.of [true])).hom := by
  unfold ModifiedTrace.rightPartialTrace
  rw [twistedEvaluation_generator, FramedRibbonSanity.coevaluation_singleton]
  rfl

/-! ### One strand -/

/-- A braid on one strand has nothing to close: its long knot is the straight strand, the
identity of the one-letter word. -/
theorem longBraidClosure_one_strand (β : Braid.BraidGroup 1) :
    FT.longBraidClosure β = 𝟙 (FT.of [true]) :=
  ModifiedTrace.rightPartialTrace_rep_one FT.isTwist_twist (FT.of [true]) β

/-! ### Two strands -/

/-- The long knot of the generator of the braid group on two strands is the straight ribbon with
one full turn: the closure of the generator is the unknot with framing `+1`, and the crossing is
a curl of the open strand. -/
theorem longBraidClosure_σ :
    FT.longBraidClosure (σ (n := 2) (0 : Fin 1)) = FT.fullTwist :=
  (ModifiedTrace.rightPartialTrace_rep_two_σ FT.twist (FT.of [true])).trans
    (FT.twistHom_singleton true)

/-- The straight ribbon with one full right-handed turn is a member of the long knot of the
generator of the braid group on two strands. -/
theorem isClassOf_longBraidClosure_σ :
    FramedHom.IsClassOf (FT.longBraidClosure (σ (n := 2) (0 : Fin 1)))
      FramedTangleB.fullTwist :=
  ⟨_, longBraidClosure_σ⟩

/-- Every member of the long knot of the generator of the braid group on two strands has the
framing number `1`: a positive crossing adds one right-handed turn to the blackboard framing. -/
theorem framingNumber_of_isClassOf_longBraidClosure_σ {T : FramedTangleB 1 0}
    (h : FramedHom.IsClassOf (FT.longBraidClosure (σ (n := 2) (0 : Fin 1))) T) :
    T.framingNumber 0 = 1 :=
  (isClassOf_longBraidClosure_σ.framingNumber_eq h).trans
    ((FramedHom.framingNumber_twist 1).trans Int.cast_one)

/-- The long knot of the generator of the braid group on two strands is not the straight
strand. -/
theorem longBraidClosure_σ_ne_id :
    FT.longBraidClosure (σ (n := 2) (0 : Fin 1)) ≠ 𝟙 (FT.of [true]) := by
  rw [longBraidClosure_σ]
  exact FramedHom.twist_ne_strands

/-- The long knot of the inverse of the generator of the braid group on two strands is the
inverse of the full turn: followed by the full turn it is the straight strand. -/
theorem longBraidClosure_σ_inv_comp_fullTwist :
    FT.longBraidClosure (σ (n := 2) (0 : Fin 1))⁻¹ ≫ FT.fullTwist = 𝟙 (FT.of [true]) := by
  have h : FT.longBraidClosure (σ (n := 2) (0 : Fin 1))⁻¹ = FT.twist.inv.app (FT.of [true]) :=
    ModifiedTrace.rightPartialTrace_rep_two_σ_inv FT.isRibbon_twist (FT.of [true])
  have e : FT.fullTwist = FT.twist.hom.app (FT.of [true]) := (FT.twistHom_singleton true).symm
  rw [h, e]
  exact FT.twist.inv_hom_id_app (FT.of [true])

/-- The generator of the braid group on two strands and its inverse have different long knots:
the two curls are not isotopic as framed tangles. -/
theorem longBraidClosure_σ_inv_ne :
    FT.longBraidClosure (σ (n := 2) (0 : Fin 1))⁻¹ ≠
      FT.longBraidClosure (σ (n := 2) (0 : Fin 1)) := by
  intro e
  have h := longBraidClosure_σ_inv_comp_fullTwist
  rw [e, longBraidClosure_σ] at h
  exact FramedHom.comp_twist_twist_ne_strands h

/-- The source's example: the long knot of `σ₁³` in the braid group on two strands, the trefoil
broken at the first strand. It is the first strand with, on its right, a cup below, three
crossings in each of which the strand from the bottom left passes in front, and a cap above. -/
theorem longBraidClosure_σ_pow_three :
    FT.longBraidClosure ((σ (n := 2) (0 : Fin 1)) ^ 3) =
      (ρ_ (FT.of [true])).inv ≫
        FT.of [true] ◁ (FramedHom.cup true : 𝟙_ FT ⟶ FT.of [true] ⊗ FT.of [false]) ≫
        (α_ (FT.of [true]) (FT.of [true]) (FT.of [false])).inv ≫
        ((FramedHom.crossing true true true :
              FT.of [true] ⊗ FT.of [true] ⟶ FT.of [true] ⊗ FT.of [true]) ≫
            (FramedHom.crossing true true true :
              FT.of [true] ⊗ FT.of [true] ⟶ FT.of [true] ⊗ FT.of [true]) ≫
            (FramedHom.crossing true true true :
              FT.of [true] ⊗ FT.of [true] ⟶ FT.of [true] ⊗ FT.of [true])) ▷ FT.of [false] ≫
        (α_ (FT.of [true]) (FT.of [true]) (FT.of [false])).hom ≫
        FT.of [true] ◁ (FramedHom.cap false : FT.of [true] ⊗ FT.of [false] ⟶ 𝟙_ FT) ≫
        (ρ_ (FT.of [true])).hom := by
  refine (congrArg (ModifiedTrace.rightPartialTrace FT.twist (FT.of [true] ⊗ 𝟙_ FT))
    (BraidRep.rep_two_σ_pow_three_hom (FT.of [true]))).trans
    ((ModifiedTrace.rightPartialTrace_tensor_unit FT.twist (FT.of [true]) _).trans ?_)
  rw [rightPartialTrace_generator, FramedRibbonSanity.braiding_hom_singleton]

/-- The closure of the trivial braid on two strands is not a knot: its long knot is the straight
strand with an unknotted circle on its right, a cup followed by a cap. -/
theorem longBraidClosure_one_two_strands :
    FT.longBraidClosure (1 : Braid.BraidGroup 2) =
      (ρ_ (FT.of [true])).inv ≫
        FT.of [true] ◁ ((FramedHom.cup true : 𝟙_ FT ⟶ FT.of [true] ⊗ FT.of [false]) ≫
          (FramedHom.cap false : FT.of [true] ⊗ FT.of [false] ⟶ 𝟙_ FT)) ≫
        (ρ_ (FT.of [true])).hom := by
  refine (ModifiedTrace.rightPartialTrace_rep_two_one FT.twist (FT.of [true])).trans
    ((ModifiedTrace.rightPartialTrace_id_eq_loop FT.twist (FT.of [true]) (FT.of [true])).trans ?_)
  rw [twistedEvaluation_generator, FramedRibbonSanity.coevaluation_singleton]
  rfl

/-- The circle beside the strand cannot be removed: the long knot of the trivial braid on two
strands is not the straight strand. Closing the open strand would make two circles isotopic to
one, and a ribbon functor to vector spaces tells them apart. -/
theorem longBraidClosure_one_two_strands_ne_id :
    FT.longBraidClosure (1 : Braid.BraidGroup 2) ≠ 𝟙 (FT.of [true]) := fun h =>
  FT.ribbonDim_comp_self_ne
    (ModifiedTrace.ribbonDim_comp_self_of_rightPartialTrace_id FT.isTwist_twist (FT.of [true])
      ((ModifiedTrace.rightPartialTrace_rep_two_one FT.twist (FT.of [true])).symm.trans h))

/-! ### Three strands -/

/-- The closure of `σ₁ σ₂` in the braid group on three strands is the unknot with framing `2`:
its long knot is the straight ribbon with two full turns. -/
theorem longBraidClosure_σ_mul_σ :
    FT.longBraidClosure (σ (n := 3) (0 : Fin 2) * σ (n := 3) (1 : Fin 2)) =
      FT.fullTwist ≫ FT.fullTwist := by
  have h := ModifiedTrace.rightPartialTrace_rep_three_σ_mul_σ FT.isTwist_twist (FT.of [true])
  rw [show FT.twist.hom.app (FT.of [true]) = FT.fullTwist from FT.twistHom_singleton true] at h
  exact h

/-- The closure of `σ₁ σ₂⁻¹` in the braid group on three strands is the unknot with framing `0`:
its long knot is the straight strand. -/
theorem longBraidClosure_σ_mul_σ_inv :
    FT.longBraidClosure (σ (n := 3) (0 : Fin 2) * (σ (n := 3) (1 : Fin 2))⁻¹) =
      𝟙 (FT.of [true]) :=
  ModifiedTrace.rightPartialTrace_rep_three_σ_mul_σ_inv FT.isRibbon_twist (FT.of [true])

/-! ### Conjugation and the closure -/

/-- The long knot of a braid does not change when the braid is conjugated by a generator that
does not touch the first strand: the crossing slides around the closing arcs. -/
theorem longBraidClosure_conj_σ_succ {n : ℕ} (j : Fin n) (β : Braid.BraidGroup (n + 2)) :
    FT.longBraidClosure (σ (n := n + 2) (j.succ : Fin (n + 1)) * β *
        (σ (n := n + 2) (j.succ : Fin (n + 1)))⁻¹) =
      FT.longBraidClosure β :=
  ModifiedTrace.rightPartialTrace_rep_conj_σ_succ FT.twist (FT.of [true]) j β

/-- Closing the open strand of the long knot of a braid gives the closure of the braid: the
trace of the long knot in the ribbon category `FT` is the trace of the braid, the framed link
obtained by closing all its strands. -/
theorem ribbonTrace_longBraidClosure {n : ℕ} (β : Braid.BraidGroup (n + 1)) :
    TensorCat.ribbonTrace FT.twist (FT.longBraidClosure β) =
      TensorCat.ribbonTrace FT.twist (BraidRep.rep (FT.of [true]) (n + 1) β).hom :=
  ModifiedTrace.ribbonTrace_rightPartialTrace_rep FT.isTwist_twist (FT.of [true]) β

end TangleB.LongBraidClosureSanity
