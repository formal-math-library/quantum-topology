import Canon.Other.Proofs.Lemmas.Knot.BlackboardWrithe
import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram
import Canon.Other.Proofs.Lemmas.KnotPolynomial.JonesSpecialValues
import Canon.Other.Proofs.Lemmas.Skein.FramingParity.Relation
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.SpaceSpan
import Canon.Other.Proofs.Knot.Framed.Sphere
import Mathlib.Data.ZMod.Basic

/-!
# The framing sign of a knot is the parity of its framing number

Where `A + A⁻¹ = -1` the bracket weighs each state by a power of `A` alone, so it is `(-1)` to the
number of crossings. The framing parity form takes the same value on the empty link, hence on
every link, and the writhe of a blackboard diagram of a framed knot is the framing number.

## Main results

* `Canon.Skein.FrameParity.frameSign_toFramedLink`
-/

noncomputable section

open scoped Manifold ContDiff
open LaurentPolynomial

namespace Canon.Skein.FrameParity

open SpaceBracket WritheForm

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- Where `A + A⁻¹ = -1` the bracket is `(-1)` to the number of crossings. -/
lemma evalAt_kauffmanBracket_eq_neg_one_pow (hA : (A : R) + ↑A⁻¹ = -1) (D : UnorientedDiagram) :
    evalAt A D.kauffmanBracket = (-1) ^ D.numCrossings := by
  have hδ : evalAt A circleValue = 1 := by
    simp [circleValue, map_sub, map_neg, evalAt_T, zpow_neg]
    linear_combination -((A : R) + ↑A⁻¹ - 1) * hA + 2 * A.mul_inv
  simp only [UnorientedDiagram.kauffmanBracket, map_sum, map_mul, map_pow, hδ, one_pow, mul_one,
    evalAt_T]
  have h := Fintype.sum_pow_mul_eq_add_pow (Fin D.numCrossings) (↑A⁻¹ : R) (A : R)
  rw [add_comm, hA, Fintype.card_fin] at h
  rw [← h]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hB : B.card ≤ D.numCrossings := (Finset.card_le_univ B).trans_eq (Fintype.card_fin _)
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 1
  rw [← zpow_natCast, ← zpow_natCast, inv_zpow', ← zpow_add, Nat.cast_sub hB]
  congr 1
  ring

/-- The framing parity form is the bracket: both take the value one on the empty link. -/
lemma frameForm_eq_spaceBracket (hA : (A : R) + ↑A⁻¹ = -1) (L : FramedLink (𝓡 3) E3) :
    ((frameSign L : ℤ) : R) =
      spaceBracket A (SkeinModule.mk (standardOrientation 3) R A L) := by
  obtain ⟨t, ht⟩ := PlanarCircle.exists_mk_eq_smul_empty R A L
  have he : frameSign (FramedLink.emptyLink (𝓡 3) E3) = 1 := by
    rw [frameSign, linkTrace,
      show (Finset.univ : Finset (Fin (liftLink (FramedLink.emptyLink (𝓡 3) E3)).numComponents)) = ∅
        from Finset.eq_empty_of_forall_notMem fun i => Fin.elim0 i]
    simp
  rw [← SkeinModule.frameForm_mk (standardOrientation 3) hA, ht, map_smul, map_smul,
    spaceBracket_empty, SkeinModule.frameForm_mk, he, Int.cast_one]

/-- The framing sign of a framed knot is the parity of its framing number. -/
theorem frameSign_toFramedLink (G : SpatialFramedLink) (hG : G.IsKnot)
    (i : Fin G.numComponents) :
    frameSign G.toFramedLink = ((G.framingNumber i).negOnePow : ℤ) := by
  obtain ⟨D, hD⟩ := G.exists_representsFramed
  let A : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩
  have hA : (A : ZMod 7) + ↑A⁻¹ = -1 := by decide
  have hv := (frameForm_eq_spaceBracket hA G.toFramedLink).trans
    (spaceBracket_mk_of_representsFramed A (L := G.toFramedLink) (D := D) hD)
  rw [evalAt_kauffmanBracket_eq_neg_one_pow hA] at hv
  rw [hD.framingNumber_eq_writhe hG i, D.negOnePow_writhe]
  have hs : frameSign G.toFramedLink = 1 ∨ frameSign G.toFramedLink = -1 := by
    unfold frameSign; split_ifs <;> simp
  have hne : (1 : ZMod 7) ≠ -1 := by decide
  have hne' : (-1 : ZMod 7) ≠ 1 := by decide
  rw [show D.toUnorientedDiagram.numCrossings = D.numCrossings from rfl] at hv
  rcases Nat.even_or_odd D.numCrossings with h | h <;> rcases hs with e | e <;>
    simp [e, h.neg_one_pow, hne, hne'] at hv ⊢

end Canon.Skein.FrameParity

end
