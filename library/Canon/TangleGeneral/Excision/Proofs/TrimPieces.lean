import Canon.TangleGeneral.Excision.Proofs.CutTrim
import Canon.TangleGeneral.Excision.Proofs.Pieces

/-!
# Trimmed families are pieces

A family of a cut model trimmed by a scale is a piece of it from the first direction on, so
trimmings keep the subdiagrams which contain with a family all its pieces.

## Main results

* `TangleGeneral.Excision.CutModel.isPiece_trimFamily`: a trimmed family is a piece.
* `TangleGeneral.Excision.CutModel.isTrimClosed_of_isHereditary`: hereditary subdiagrams are kept
  by trimmings.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord
open CobordismLow.Tower (Scale)

noncomputable section

namespace TangleGeneral.Excision.CutModel

variable {n N l : ℕ} {M : CutModel n N} {K : Fin N → ℕ}

/-- A trimmed family is a piece of the family from the first direction on. -/
theorem isPiece_trimFamily (r : Scale l) (v : (M.level K) _⦋l⦌) :
    IsPiece (L := op ⦋l⦌) (L' := op ⦋l⦌) 0 v (trimFamily r v) (ContinuousMap.id _) where
  eq_regrid s := by
    change M.trimMember (r.1 s) (v.1 s) = M.regrid (M.base (M.trimMember (r.1 s) (v.1 s))).lo
      (M.base (M.trimMember (r.1 s) (v.1 s))).hi (v.1 s)
    unfold trimMember
    rw [M.base_regrid]
    rfl
  pullback _ h := absurd h (Nat.not_lt_zero _)
  span j s := by
    change _ ≤ (M.base (M.trimMember (r.1 s) (v.1 s))).lo j 0 ∧
      (M.base (M.trimMember (r.1 s) (v.1 s))).hi j (Fin.last _) ≤ _
    unfold trimMember
    rw [M.base_regrid]
    exact ⟨le_trimLo (r.2 s).2 ((intervals v j).lo_lt_hi 0 s).le,
      trimHi_le (r.2 s).2 ((intervals v j).lo_lt_hi _ s).le⟩

/-- A subdiagram which contains with a family all its pieces is kept by trimmings. -/
theorem isTrimClosed_of_isHereditary {Y : Local.Sub M.diagram} (hY : IsHereditary Y 0) :
    (trimming M).IsTrimClosed Y := fun {_ l} r x h ↦
  hY x (trimFamily (l := l) r x) (ContinuousMap.id _) (isPiece_trimFamily (l := l) r x) h

end TangleGeneral.Excision.CutModel
