/-
Tests for the long knot of a braid word, `TangleB.FT.longKnotOfBraidWord`.
-/
import Canon.Tangle.LongKnotOfBraidWord
import Canon.Tangle.LongBraidClosure.Sanity
import Canon.Lemmas.Braid.Dehornoy.ShortestThree
import Canon.Lemmas.Tangle.Ribbon.CircleDimension

namespace TangleB.LongKnotOfBraidWordSanity

open CategoryTheory MonoidalCategory Braid.BraidGroup

/-! ### The braid of the word -/

/-- The long knot of a word is the long knot of the product of its letters in their order: a
letter `(i, true)` is the generator `σ i`, a letter `(i, false)` its inverse. -/
theorem longKnotOfBraidWord_eq_longBraidClosure_prod {n : ℕ} (w : List (Fin n × Bool)) :
    FT.longKnotOfBraidWord w =
      FT.longBraidClosure
        (w.map fun x => if x.2 then σ (n := n + 1) x.1 else (σ (n := n + 1) x.1)⁻¹).prod :=
  congrArg FT.longBraidClosure <| (mk_mk_eq_prod (n := n + 1) w).trans <|
    congrArg List.prod <| List.map_congr_left fun x _ => by cases x.2 <;> rfl

/-- Two words that represent the same braid have the same long knot. -/
theorem longKnotOfBraidWord_congr {n : ℕ} {w w' : List (Fin n × Bool)}
    (h : Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w) =
      Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w')) :
    FT.longKnotOfBraidWord w = FT.longKnotOfBraidWord w' :=
  congrArg FT.longBraidClosure h

/-- Deleting a letter followed by its inverse, or the inverse of a letter followed by the
letter, does not change the long knot of a word. -/
theorem longKnotOfBraidWord_append_cancel {n : ℕ} (u v : List (Fin n × Bool)) (i : Fin n)
    (b : Bool) :
    FT.longKnotOfBraidWord (u ++ (i, b) :: (i, !b) :: v) = FT.longKnotOfBraidWord (u ++ v) :=
  congrArg FT.longBraidClosure (mk_mk_append_cancel (n := n + 1) u v i b)

/-- The two sides of the braid relation, the words `σ₁ σ₂ σ₁` and `σ₂ σ₁ σ₂` on three strands,
have the same long knot. -/
theorem longKnotOfBraidWord_braid_relation :
    FT.longKnotOfBraidWord [((0 : Fin 2), true), (1, true), (0, true)] =
      FT.longKnotOfBraidWord [((1 : Fin 2), true), (0, true), (1, true)] := by
  apply longKnotOfBraidWord_congr
  rw [mk_mk_eq_prod (n := 3), mk_mk_eq_prod (n := 3)]
  have h := σ_braid (n := 3) (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl
  simpa [mul_assoc] using h

/-! ### One strand -/

/-- On one strand there is only the empty word, and its long knot is the straight strand. -/
theorem longKnotOfBraidWord_one_strand (w : List (Fin 0 × Bool)) :
    FT.longKnotOfBraidWord w = 𝟙 (FT.of [true]) :=
  LongBraidClosureSanity.longBraidClosure_one_strand _

/-! ### Two strands -/

/-- The closure of the empty word on two strands is not a knot, and its long knot is not the
straight strand: a circle remains beside the open strand. -/
theorem longKnotOfBraidWord_nil_two_strands_ne_id :
    FT.longKnotOfBraidWord ([] : List (Fin 1 × Bool)) ≠ 𝟙 (FT.of [true]) := fun h =>
  LongBraidClosureSanity.longBraidClosure_one_two_strands_ne_id
    ((congrArg FT.longBraidClosure (mk_mk_nil (n := 2))).symm.trans h)

/-- The long knot of the one-letter word `σ₁` on two strands is the straight ribbon with one
full turn. -/
theorem longKnotOfBraidWord_letter :
    FT.longKnotOfBraidWord [((0 : Fin 1), true)] = FT.fullTwist :=
  (congrArg FT.longBraidClosure (mk_mk_singleton_true (n := 2) (0 : Fin 1))).trans
    LongBraidClosureSanity.longBraidClosure_σ

/-- The long knot of the one-letter word `σ₁` on two strands is not the straight strand. -/
theorem longKnotOfBraidWord_letter_ne_id :
    FT.longKnotOfBraidWord [((0 : Fin 1), true)] ≠ 𝟙 (FT.of [true]) := by
  rw [longKnotOfBraidWord_letter]
  exact FramedHom.twist_ne_strands

/-- The long knot of the one-letter word `σ₁⁻¹` on two strands is the inverse of the full turn:
followed by the full turn it is the straight strand. -/
theorem longKnotOfBraidWord_letter_inv_comp_fullTwist :
    FT.longKnotOfBraidWord [((0 : Fin 1), false)] ≫ FT.fullTwist = 𝟙 (FT.of [true]) :=
  (congrArg (fun f => f ≫ FT.fullTwist)
    (congrArg FT.longBraidClosure (mk_mk_singleton_false (n := 2) (0 : Fin 1)))).trans
    LongBraidClosureSanity.longBraidClosure_σ_inv_comp_fullTwist

/-- The source's example: the long knot of the word `σ₁ σ₁ σ₁` on two strands, the trefoil
broken at the first strand. It is the first strand with, on its right, a cup below, three
crossings in each of which the strand from the bottom left passes in front, and a cap above. -/
theorem longKnotOfBraidWord_trefoil :
    FT.longKnotOfBraidWord [((0 : Fin 1), true), (0, true), (0, true)] =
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
  have h : Braid.BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin 1), true), (0, true), (0, true)]) =
      (σ (n := 2) (0 : Fin 1)) ^ 3 := by
    rw [mk_mk_eq_prod (n := 2), pow_three]
    simp
  exact (congrArg FT.longBraidClosure h).trans
    LongBraidClosureSanity.longBraidClosure_σ_pow_three

/-! ### Three strands -/

/-- The closure of the word `σ₁ σ₂` on three strands is the unknot with framing `2`: its long
knot is the straight ribbon with two full turns. -/
theorem longKnotOfBraidWord_σ_σ :
    FT.longKnotOfBraidWord [((0 : Fin 2), true), (1, true)] = FT.fullTwist ≫ FT.fullTwist := by
  have h : Braid.BraidGroup.mk 3 (FreeGroup.mk [((0 : Fin 2), true), (1, true)]) =
      σ (n := 3) (0 : Fin 2) * σ (n := 3) (1 : Fin 2) := by
    rw [mk_mk_eq_prod (n := 3)]
    simp
  exact (congrArg FT.longBraidClosure h).trans LongBraidClosureSanity.longBraidClosure_σ_mul_σ

/-- The closure of the word `σ₁ σ₂⁻¹` on three strands is the unknot with framing `0`: its long
knot is the straight strand. -/
theorem longKnotOfBraidWord_σ_σ_inv :
    FT.longKnotOfBraidWord [((0 : Fin 2), true), (1, false)] = 𝟙 (FT.of [true]) := by
  have h : Braid.BraidGroup.mk 3 (FreeGroup.mk [((0 : Fin 2), true), (1, false)]) =
      σ (n := 3) (0 : Fin 2) * (σ (n := 3) (1 : Fin 2))⁻¹ := by
    rw [mk_mk_eq_prod (n := 3)]
    simp
  exact (congrArg FT.longBraidClosure h).trans
    LongBraidClosureSanity.longBraidClosure_σ_mul_σ_inv

/-! ### The closure -/

/-- Closing the open strand of the long knot of a word gives the closure of its braid: the
trace of the long knot in the ribbon category `FT` is the trace of the action of the braid on
the word of `n + 1` strands directed downwards. -/
theorem ribbonTrace_longKnotOfBraidWord {n : ℕ} (w : List (Fin n × Bool)) :
    TensorCat.ribbonTrace FT.twist (FT.longKnotOfBraidWord w) =
      TensorCat.ribbonTrace FT.twist
        (BraidRep.rep (FT.of [true]) (n + 1)
          (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w))).hom :=
  LongBraidClosureSanity.ribbonTrace_longBraidClosure _

end TangleB.LongKnotOfBraidWordSanity
