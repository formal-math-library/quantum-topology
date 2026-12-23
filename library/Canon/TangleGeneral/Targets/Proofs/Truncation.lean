import Canon.CobordismGeneral.Slices.Proofs.TruncationDuals
import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.Contractible
import Canon.TangleGeneral.Assembly.Proofs.Targets

/-!
# Targets read one direction down

A target of tangle theories in `m + 1` directions, read at the last index zero, is a target in `m`
directions: the Segal condition, globularity, completeness in a given direction and the adjoints
of the cells below the last dimension are all kept.  This lets the tangle hypothesis in one
dimension less be applied to the truncation of a target.

## Main results

* `TangleGeneral.isNFoldSegal_truncation`: truncation keeps `n`-fold Segal spaces.
* `TangleGeneral.satisfiesCSS_truncation`: it keeps completeness in each direction that stays.
* `TangleGeneral.admitsAdjoints_truncation`: it keeps adjoints of cells below the last dimension.
* `TangleGeneral.IsTangleTarget.truncation`: so it keeps the targets of tangle theories.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace TangleGeneral

variable {m : ℕ}

/-- A multi-index with a zero index appended. -/
private abbrev snocZero (k : Fin m → SimplexCategory) : Fin (m + 1) → SimplexCategory :=
  Fin.snoc k ⦋0⦌

/-- Inserting a variable index and then appending a zero is inserting it in the longer
multi-index. -/
private theorem sliceFunctor_comp_appendZero (i : Fin m) (k : Fin m → SimplexCategory) :
    sliceFunctor i k ⋙ appendZeroFunctor m 1 = sliceFunctor i.castSucc (snocZero k) := by
  refine Functor.pi_ext _ _ fun j ↦ ?_
  rw [Functor.assoc]
  induction j using Fin.lastCases with
  | last =>
    rw [appendZeroFunctor_comp_eval_last]
    simp [sliceFunctor, Functor.pi'_eval, (Fin.castSucc_lt_last i).ne', snocZero]
    rfl
  | cast j =>
    rw [appendZeroFunctor_comp_eval_castSucc]
    simp only [sliceFunctor, Functor.pi'_eval, snocZero, Fin.snoc_castSucc, Fin.castSucc_inj]

/-- Freezing an index and then appending a zero is appending it and then freezing. -/
private theorem freezeFunctor_comp_appendZero (i : Fin m) (k : Fin m → SimplexCategory) :
    freezeFunctor i k ⋙ appendZeroFunctor m 1 =
      appendZeroFunctor m 1 ⋙ freezeFunctor i.castSucc (snocZero k) := by
  refine Functor.pi_ext _ _ fun j ↦ ?_
  rw [Functor.assoc, Functor.assoc]
  induction j using Fin.lastCases with
  | last =>
    rw [appendZeroFunctor_comp_eval_last]
    simp only [freezeFunctor, Functor.pi'_eval, if_neg (Fin.castSucc_lt_last i).not_gt,
      if_neg (Fin.castSucc_lt_last i).ne']
    exact (appendZeroFunctor_comp_eval_last m).symm
  | cast j =>
    rw [appendZeroFunctor_comp_eval_castSucc]
    simp only [freezeFunctor, Functor.pi'_eval, snocZero, Fin.snoc_castSucc,
      Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj]
    split_ifs
    · rfl
    · rfl
    · exact (appendZeroFunctor_comp_eval_castSucc m j).symm

/-- The slices of the truncation are slices of the diagram. -/
theorem slice_truncation (X : NUpleSimplicialSpace.{u} (m + 1)) (i : Fin m)
    (k : Fin m → SimplexCategory) :
    ((truncation m 1).obj X).slice i k = X.slice i.castSucc (Fin.snoc k ⦋0⦌) :=
  congrArg (fun F : SimplexCategory ⥤ (Fin (m + 1) → SimplexCategory) ↦ F.op ⋙ X)
    (sliceFunctor_comp_appendZero i k)

variable {X : NUpleSimplicialSpace.{u} (m + 1)}

/-- Truncation keeps the Segal condition and globularity. -/
theorem isNFoldSegal_truncation (h : IsNFoldSegal X) :
    IsNFoldSegal ((truncation m 1).obj X) := by
  refine ⟨fun i k ↦ (slice_truncation X i k).symm ▸ h.1 _ _, fun i k ↦ ?_⟩
  have e : (freezeFunctor i k).op ⋙ (truncation m 1).obj X =
      (appendZeroFunctor m 1).op ⋙ (freezeFunctor i.castSucc (snocZero k)).op ⋙ X :=
    congrArg (fun F : (Fin m → SimplexCategory) ⥤ (Fin (m + 1) → SimplexCategory) ↦ F.op ⋙ X)
      (freezeFunctor_comp_appendZero i k)
  rw [e]
  refine fun l ↦ (h.2 i.castSucc (snocZero k)).isWeakEquivalence_map ?_
    ((appendZeroFunctor m 1).map (toZero l))
  funext j
  induction j using Fin.lastCases with
  | last => exact appendZeroFunctor_obj_last m _
  | cast j => exact appendZeroFunctor_obj_castSucc m _ j

/-- Truncation keeps completeness in every direction before the last. -/
theorem satisfiesCSS_truncation {i : Fin m} (h : SatisfiesCSS X i.castSucc) :
    SatisfiesCSS ((truncation m 1).obj X) i := fun k ↦ by
  have e : (Fin.snoc (zeroAfter i k) ⦋0⦌ : Fin (m + 1) → SimplexCategory) =
      zeroAfter i.castSucc (snocZero k) := by
    funext j
    induction j using Fin.lastCases with
    | last => simp [zeroAfter, Fin.castSucc_lt_last i]
    | cast j => simp [zeroAfter, snocZero]
  rw [slice_truncation, e]
  exact h _

/-- Truncation keeps adjoints of the cells below the last dimension. -/
theorem admitsAdjoints_truncation {j : ℕ} (hj : j < m) (h : AdmitsAdjoints j X) :
    AdmitsAdjoints j ((truncation m 1).obj X) := by
  unfold AdmitsAdjoints at h ⊢
  rw [CobordismGeneral.Slices.cells_truncation hj]
  exact h

/-- The truncation of a target for tangles of codimension `k` is one, in one direction less. -/
theorem IsTangleTarget.truncation {k : ℕ} {C : NUpleSimplicialSpace.{0} (m + 1)}
    (hC : IsTangleTarget k C) : IsTangleTarget k ((truncation m 1).obj C) where
  isNFoldSegal := isNFoldSegal_truncation hC.isNFoldSegal
  kanComplex _ := hC.kanComplex _
  satisfiesCSS i hi := satisfiesCSS_truncation (hC.satisfiesCSS i.castSucc hi)
  admitsAdjoints j hj hjm :=
    admitsAdjoints_truncation hjm (hC.admitsAdjoints j hj (hjm.trans m.lt_succ_self))

end TangleGeneral
