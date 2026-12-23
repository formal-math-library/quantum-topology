import Canon.HigherCat.Adjoints
import Canon.HigherCat.KMonoidal
import Canon.Lemmas.HigherCat.AdjointsOutOfRange

/-!
# The targets of the tangle hypothesis

The two forms of the tangle hypothesis have as targets complete Segal spaces and monoidal ones,
which are discrete instead of complete in the delooping directions.  What they share is a Segal
space with Kan levels that is complete in the last directions and has adjoints from the dimension
of the point on.

## Main definitions

* `TangleGeneral.IsTangleTarget k C`.

## Main results

* `TangleGeneral.isTangleTarget_of_isCompleteNFoldSegal`,
  `TangleGeneral.isTangleTarget_of_isKMonoidal`
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace TangleGeneral

variable {N : ℕ}

/-- A target for tangles of codimension `k`: a Segal space with Kan levels, complete in the
directions from `k` on, with adjoints for the cells of dimension from `k` to below the number of
directions.  Nothing is asked in the first `k` directions beyond the Segal condition. -/
structure IsTangleTarget (k : ℕ) (C : NUpleSimplicialSpace.{0} N) : Prop where
  /-- It is a Segal space in every direction, constant behind a `0`. -/
  isNFoldSegal : IsNFoldSegal C
  /-- Its levels are Kan complexes. -/
  kanComplex : ∀ S : Fin N → SimplexCategory, SSet.KanComplex (C.obj (op S))
  /-- It is complete from direction `k` on. -/
  satisfiesCSS : ∀ i : Fin N, k ≤ (i : ℕ) → SatisfiesCSS C i
  /-- It has adjoints from the dimension `k` on. -/
  admitsAdjoints : ∀ j, k ≤ j → j < N → AdmitsAdjoints j C

/-- A complete Segal space with adjoints is a target in every codimension. -/
theorem isTangleTarget_of_isCompleteNFoldSegal {k : ℕ} {C : NUpleSimplicialSpace.{0} N}
    (hC : IsCompleteNFoldSegal C) (hA : HasAdjoints C) : IsTangleTarget k C where
  isNFoldSegal := hC.1
  kanComplex := hC.2.1
  satisfiesCSS i _ := hC.2.2 i
  admitsAdjoints j _ hjN := (Nat.eq_zero_or_pos j).elim
    (fun h ↦ AdmitsAdjoints.of_eq_zero_or_lt C (Or.inl h)) fun h ↦ hA j h hjN

/-- The delooping of a monoidal higher category with duals and adjoints is a target. -/
theorem isTangleTarget_of_isKMonoidal {k n : ℕ} {X : NUpleSimplicialSpace.{0} (k + n)}
    (hX : IsKMonoidal k 0 X) (hd : AdmitsAdjoints k X)
    (ha : ∀ j, k < j → j < k + n → AdmitsAdjoints j X) : IsTangleTarget k X where
  isNFoldSegal := hX.1.1
  kanComplex := hX.1.2.1
  satisfiesCSS i hi := hX.1.2.2.1 i ((Nat.zero_add k).symm ▸ hi)
  admitsAdjoints j hj hjN := hj.eq_or_lt.elim (fun h ↦ h ▸ hd) fun h ↦ ha j h hjN

end TangleGeneral
