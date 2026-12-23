/-
Tests for the Kauffman bracket of a tangle diagram with four ends.
-/
import Canon.Lemmas.LinkPoly.JonesBridge
import Canon.Lemmas.Links2.ConwayTangle.BracketPair
import Canon.Lemmas.Tangle.BracketReindex
import Canon.Published2.ConwayTangle.Bracket
import Canon.Published2.ConwayTangle.QuarterTurn.Sanity
import Canon.Published2.KauffmanBracket.Diagram
import Canon.Tangle.KauffmanBracket.Sanity
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the Kauffman bracket of a tangle diagram with four ends

* Every resolution joins the end NW to the end SW or to the end NE, so each one is counted once.
* Values on the tangles without crossings and on the tangles with one and two crossings.
* The bracket of a tangle diagram with one crossing more, on its right or on top, from the bracket
  of the diagram.  This determines the brackets of all rational tangles.
* The formula for the sum of two tangle diagrams.
* The brackets of the two closures, and the exchange of the coefficients under the quarter turn.
* The comparison with the bracket of tangle diagrams with values in the Temperley–Lieb category.
-/

namespace Published2.ConwayTangle.BracketSanity

open Diagram TangleB TangleB.PD Links.ConwayTangle
open Diagram.RationalJones (closePair circles nextClosing extraCircles)

variable {R : Type*} [CommRing R]

/-! ### The two types of resolutions -/

/-- Every resolution joins the end NW to the end SW or to the end NE. -/
theorem partner_endNW (T : PD 2 2) (s : T.State) :
    T.partner s endNW = endSW ∨ T.partner s endNW = endNE := by
  rcases partner_eq_closePair T s with h | h <;> rw [h]
  exacts [Or.inr rfl, Or.inl rfl]

/-! ### One crossing more -/

/-- A crossing added on the right, with overcrossing strand of positive or negative slope. -/
theorem bracketPair_hTwist (A : Rˣ) (T : PD 2 2) :
    bracketPair A (hTwist true T) =
      (A * (bracketPair A T).2 - A ^ 3 * (bracketPair A T).1,
        ((A⁻¹ : Rˣ) : R) * (bracketPair A T).2) ∧
    bracketPair A (hTwist false T) =
      (((A⁻¹ : Rˣ) : R) * (bracketPair A T).2 - ((A⁻¹ : Rˣ) : R) ^ 3 * (bracketPair A T).1,
        A * (bracketPair A T).2) :=
  Links.ConwayTangle.bracketPair_hTwist A T

/-- A crossing added on top, with overcrossing strand of positive or negative slope. -/
theorem bracketPair_vTwist (A : Rˣ) (T : PD 2 2) :
    bracketPair A (vTwist true T) = (A * (bracketPair A T).1,
        ((A⁻¹ : Rˣ) : R) * (bracketPair A T).1 - ((A⁻¹ : Rˣ) : R) ^ 3 * (bracketPair A T).2) ∧
    bracketPair A (vTwist false T) = (((A⁻¹ : Rˣ) : R) * (bracketPair A T).1,
        A * (bracketPair A T).1 - A ^ 3 * (bracketPair A T).2) :=
  Links.ConwayTangle.bracketPair_vTwist A T

/-! ### Values -/

/-- The two tangles without crossings. -/
theorem bracketPair_zero_infty (A : Rˣ) :
    bracketPair A inftyTangle = (1, 0) ∧ bracketPair A zeroTangle = (0, 1) :=
  Links.ConwayTangle.bracketPair_zero_infty A

/-- One crossing, with overcrossing strand of positive or negative slope. -/
theorem bracketPair_one (A : Rˣ) :
    bracketPair A (rationalTangle [1]) = ((A : R), ((A⁻¹ : Rˣ) : R)) ∧
      bracketPair A (rationalTangle [-1]) = (((A⁻¹ : Rˣ) : R), (A : R)) := by
  have h1 : rationalTangle [1] = hTwist true zeroTangle := rfl
  have h2 : rationalTangle [-1] = hTwist false zeroTangle := rfl
  rw [h1, h2, (bracketPair_hTwist A _).1, (bracketPair_hTwist A _).2, (bracketPair_zero_infty A).2]
  simp

/-- The integral tangle `2` at `A = 2` modulo `101`: the coefficients `1 - A ^ 4` and `A⁻¹ ^ 2`. -/
theorem bracketPair_two :
    bracketPair (⟨2, 51, by decide, by decide⟩ : (ZMod 101)ˣ) (rationalTangle [2]) = (86, 76) := by
  decide

/-! ### Sums -/

/-- The bracket of a sum of two tangle diagrams. -/
theorem bracketPair_tangleSum (A : Rˣ) (S T : PD 2 2) :
    bracketPair A (tangleSum S T) =
      ((bracketPair A S).1 * (bracketPair A T).2 + (bracketPair A S).2 * (bracketPair A T).1 -
        (A ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) * ((bracketPair A S).1 * (bracketPair A T).1),
        (bracketPair A S).2 * (bracketPair A T).2) :=
  Links.ConwayTangle.bracketPair_tangleSum A S T

/-! ### Closures and the quarter turn -/

/-- The Kauffman brackets of the numerator closure and of the denominator closure. -/
theorem diagramValue_closures (A : Rˣ) (T : PD 2 2) :
    KauffmanBracket.diagramValue A (numerator T) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * (bracketPair A T).1 +
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 * (bracketPair A T).2 ∧
    KauffmanBracket.diagramValue A (denominator T) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 * (bracketPair A T).1 +
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * (bracketPair A T).2 := by
  have key : ∀ (b : Bool) {e₁ e₁' e₂ e₂' : Fin 2 ⊕ Fin 2} (h : [e₁, e₁', e₂, e₂'].Nodup)
      (hadj : boundaryEquiv 2 2 e₁' ≠ boundaryEquiv 2 2 e₁ + 2) (_ : closePair b e₁ = e₁')
      (_ : closePair b e₂ = e₂'),
      KauffmanBracket.diagramValue A (closeUp T e₁ e₁' e₂ e₂' h hadj) =
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * coeff A T (!b) +
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 * coeff A T b := by
    intro b e₁ e₁' e₂ e₂' h hadj h₁ h₂
    refine (LinkPoly.eval₂_kauffmanBracket A _).trans ?_
    unfold coeff
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    obtain ⟨t, ht⟩ : ∃ t, T.partner s = closePair t :=
      (partner_eq_closePair T s).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    rw [numCircles_closeUp T h hadj h₁ h₂ s, circles_eq T s ht, ht]
    refine (congrArg (· * _) (weight_eq A T.numCrossings s)).trans ?_
    simp only [closePair_injective.eq_iff, pow_add]
    cases t <;> cases b <;> simp <;> ring
  rw [bracketPair_eq]
  exact ⟨key true _ _ (by decide) (by decide),
    (key false _ _ (by decide) (by decide)).trans (add_comm _ _)⟩

/-- The quarter turn exchanges the two coefficients. -/
theorem bracketPair_quarterTurn (A : Rˣ) (T : PD 2 2) :
    bracketPair A (quarterTurn T) = (bracketPair A T).swap := by
  have hn : ∀ s : T.State, (quarterTurn T).numCircles s = T.numCircles s :=
    RawPD.reindex_numCircles T.toRaw QuarterTurnSanity.corner
  have key : ∀ t, coeff A (quarterTurn T) t = coeff A T !t := fun t => by
    refine Finset.sum_congr rfl fun s _ => ?_
    obtain ⟨t₀, ht⟩ : ∃ t, T.partner s = closePair t :=
      (partner_eq_closePair T s).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    have ht' : (quarterTurn T).partner s = closePair !t₀ := funext fun p => by
      obtain ⟨p, rfl⟩ := QuarterTurnSanity.corner.surjective p
      refine (QuarterTurnSanity.partner_quarterTurn T s p).trans ?_
      rw [ht]
      exact (by decide : ∀ t p, QuarterTurnSanity.corner (closePair t p) =
        closePair (!t) (QuarterTurnSanity.corner p)) t₀ p
    refine if_congr (Iff.trans (Eq.congr_left ht') (Iff.trans ?_ (Eq.congr_left ht).symm))
      (congrArg (fun n => weight A T.numCrossings s * _ ^ n) (hn s)) rfl
    rw [closePair_injective.eq_iff, closePair_injective.eq_iff]
    exact (by decide : ∀ t₀ t, (!t₀) = t ↔ t₀ = !t) t₀ t
  rw [bracketPair_eq, bracketPair_eq, key, key]
  rfl

/-! ### Comparison with the bracket in the Temperley–Lieb category -/

/-- The two coefficients are those of the library's bracket of tangle diagrams at `q = -A ^ 2`,
times `A` to the number of crossings. -/
theorem bracketPair_eq_bracket (A : Rˣ) (T : PD 2 2) :
    bracketPair A T =
      (A ^ T.numCrossings * LaurentPolynomial.eval₂ (Int.castRingHom R) (-A ^ 2) (T.bracket one22),
        A ^ T.numCrossings *
          LaurentPolynomial.eval₂ (Int.castRingHom R) (-A ^ 2) (T.bracket cupCap)) := by
  rw [bracketPair_eq, coeff_eq_bracket A T false one22 (by decide),
    coeff_eq_bracket A T true cupCap (by decide)]

end Published2.ConwayTangle.BracketSanity
