import Canon.CobordismGeneral.Values.Proofs.Reverse.Duals
import Canon.TangleGeneral.Assembly.Proofs.Targets

/-!
# Targets with one direction read backwards

Reading one direction of a target for tangles backwards gives a target of the same codimension:
slices in that direction are read backwards, which keeps the Segal condition and completeness, and
adjoints of cells stay, left and right being exchanged.

## Main results

* `TangleGeneral.isNFoldSegal_revDirections`: reversing a direction keeps `n`-fold Segal spaces.
* `TangleGeneral.satisfiesCSS_revDirections`: it keeps completeness in each direction.
* `TangleGeneral.IsTangleTarget.revDirections`: so it keeps the targets of tangle theories.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat
open CobordismGeneral.Values (revDirections)

noncomputable section

namespace TangleGeneral

variable {N : ℕ} {X : NUpleSimplicialSpace.{u} N}

/-- Reversing a direction keeps the Segal condition and globularity. -/
theorem isNFoldSegal_revDirections (i : Fin N) (h : IsNFoldSegal X) :
    IsNFoldSegal ((revDirections i).op ⋙ X) := by
  refine ⟨CobordismGeneral.Values.isNUpleSegal_revDirections i h.1, fun j l l' ↦ ?_⟩
  change IsWeakEquivalence (X.map ((freezeFunctor j l ⋙ revDirections i).map (toZero l')).op)
  rw [show (freezeFunctor j l ⋙ revDirections i).map (toZero l') =
      (freezeFunctor j l).map (toZero l') from
    (eq_of_heq ((Functor.hcongr_hom
      (CobordismGeneral.Values.freezeFunctor_comp_revDirections i j l) (toZero l')).trans
      (heq_of_eq (congrArg (freezeFunctor j l).map
        (CobordismGeneral.Values.revDirections_map_toZero i l')))))]
  exact h.2 j l l'

/-- Reversing a direction keeps completeness in every direction. -/
theorem satisfiesCSS_revDirections (i : Fin N) {j : Fin N} (h : SatisfiesCSS X j) :
    SatisfiesCSS ((revDirections i).op ⋙ X) j := fun l ↦ by
  rcases eq_or_ne j i with rfl | hj
  · exact CobordismGeneral.Values.slice_revDirections (X := X) j (zeroAfter j l) ▸
      CobordismGeneral.Values.isCompleteSegalSpace_revSpace (h l)
  · exact CobordismGeneral.Values.slice_revDirections_of_ne (X := X) i hj (zeroAfter j l) ▸ h l

/-- A target for tangles of codimension `k` with one direction read backwards is one. -/
theorem IsTangleTarget.revDirections {k : ℕ} {C : NUpleSimplicialSpace.{0} N}
    (hC : IsTangleTarget k C) (i : Fin N) :
    IsTangleTarget k ((CobordismGeneral.Values.revDirections i).op ⋙ C) where
  isNFoldSegal := isNFoldSegal_revDirections i hC.isNFoldSegal
  kanComplex _ := hC.kanComplex _
  satisfiesCSS j hj := satisfiesCSS_revDirections i (hC.satisfiesCSS j hj)
  admitsAdjoints j hj hjN := j.eq_zero_or_pos.elim
    (fun h ↦ AdmitsAdjoints.of_eq_zero_or_lt _ (Or.inl h))
    fun h ↦ CobordismGeneral.Values.admitsAdjoints_revDirections hC.isNFoldSegal.1 h hjN
      (hC.satisfiesCSS ⟨j, hjN⟩ hj) (hC.admitsAdjoints j hj hjN) i

end TangleGeneral
