import Canon.RepresentationTheory.Modular.GAlgebra
import Mathlib.Data.ZMod.Basic

noncomputable section

open scoped MonoidAlgebra

namespace AveragingIdempotentWidening

/-- The cyclic group of order `2`, written multiplicatively.

Catalogue: rt-con-averaging-idempotent. -/
abbrev C2 : Type := Multiplicative (ZMod 2)

/-- The whole group `C₂` as a finite subgroup of itself.

Catalogue: rt-con-averaging-idempotent. -/
abbrev fintypeTop : Fintype (⊤ : Subgroup C2) := Fintype.ofFinite _

attribute [local instance] fintypeTop

/-- The whole group `C₂` has two elements.

Catalogue: rt-con-averaging-idempotent. -/
theorem card_top : Fintype.card (⊤ : Subgroup C2) = 2 := by
  rw [← Nat.card_eq_fintype_card, Subgroup.card_top, Nat.card_eq_fintype_card]
  rfl

/-- `|C₂| = 2` is invertible in `ℤ/9`, with inverse `5`.

Catalogue: rt-con-averaging-idempotent. -/
abbrev invertibleCard : Invertible (Fintype.card (⊤ : Subgroup C2) : ZMod 9) :=
  (⟨5, by decide, by decide⟩ : Invertible (2 : ZMod 9)).copy _ (by rw [card_top]; rfl)

attribute [local instance] invertibleCard

/-- The instance: over `ℤ/9` the subgroup sum of `K = C₂` has coefficient `1` at the identity.
See more: webb-finite-group-rep-theory, §8.3, introduced in Lemma 8.3.1 and Proposition 8.3.2,
p. 124.
Catalogue: rt-con-averaging-idempotent. -/
theorem coeff_subgroupSum_one :
    (MonoidAlgebra.subgroupSum (ZMod 9) (⊤ : Subgroup C2)).coeff 1 = 1 := by
  simp [MonoidAlgebra.subgroupSum, MonoidAlgebra.coeff_sum, MonoidAlgebra.of_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- The instance: over `ℤ/9` the averaging idempotent of `K = C₂` has coefficient
`⅟2 = 5` at the identity.
See more: webb-finite-group-rep-theory, §8.3, introduced in Lemma 8.3.1 and Proposition 8.3.2,
p. 124.
Catalogue: rt-con-averaging-idempotent. -/
theorem coeff_averagingIdempotent_one :
    (MonoidAlgebra.averagingIdempotent (ZMod 9) (⊤ : Subgroup C2)).coeff 1 = 5 := by
  rw [MonoidAlgebra.averagingIdempotent, MonoidAlgebra.coeff_smul_apply, coeff_subgroupSum_one,
    smul_eq_mul, mul_one]
  rfl

/-- The assumption dropped: `ℤ/9` is not a field (`3` has no inverse in it).
See more: webb-finite-group-rep-theory, §8.3, introduced in Lemma 8.3.1 and Proposition 8.3.2,
p. 124.
Catalogue: rt-con-averaging-idempotent. -/
theorem not_isField_zmod_nine : ¬ IsField (ZMod 9) := fun h => by
  obtain ⟨b, hb⟩ := h.mul_inv_cancel (a := 3) (by decide)
  revert b
  decide

end AveragingIdempotentWidening
