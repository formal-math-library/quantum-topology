import Canon.CobordismGeneral.Values.Proofs.Targets.LastTwo
import Canon.TangleGeneral.Assembly.Proofs.Targets
import Canon.TangleGeneral.Values.Proofs.Cube
import Canon.TangleGeneral.Values.Proofs.PlaneAdjoints

/-!
# Three directions of a target

The exchange of two extrema is read in three adjacent directions, the earlier ones fixed at the
interval `[1]`.
A solid is a diagram in three directions which is a Segal space, constant behind a zero, complete
in the last two directions only: as for planes the first direction may be a delooping direction.
Its first index at the interval `[1]` gives its edge plane.

## Main definitions

* `TangleGeneral.Values.IsSolid Y`: the solids.
* `TangleGeneral.Values.solidIndex j`: the last three of `j + 3` directions, the others at `[1]`.

## Main results

* `TangleGeneral.Values.planeIndex_succ`: the edge plane of a solid of a target is its plane.
* `TangleGeneral.Values.isSolid_solid`, `isSolid_solid_of_isTangleTarget`: solids of targets.
* `TangleGeneral.Values.IsSolid.isPlane_edgePlane`,
  `IsSolid.isAdjointable_edgePlane`.
-/

open CategoryTheory Opposite HigherCat
open HigherCat.Bridge CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values (consIndex)

noncomputable section

namespace TangleGeneral.Values

/-- A solid: an injectively fibrant Segal space in three directions, constant behind a zero and
complete in the last two directions. -/
structure IsSolid (Y : Local.Diagram 3) : Prop where
  /-- The diagram is injectively fibrant. -/
  fibrant : Canon.IsInjectivelyFibrant Y
  /-- It is a Segal space in the three directions, constant behind a zero. -/
  segal : IsNFoldSegal Y
  /-- It is complete in the last two directions. -/
  complete : ∀ i : Fin 2, SatisfiesCSS Y i.succ

/-- The last three of `j + 3` directions, the others fixed at the interval `[1]`. -/
def solidIndex : (j : ℕ) → (Fin 3 → SimplexCategory) ⥤ (Fin (j + 3) → SimplexCategory)
  | 0 => 𝟭 _
  | j + 1 => solidIndex j ⋙ consIndex (.mk 1) (j + 3)

/-- A target read in its last three directions. -/
abbrev solid (j : ℕ) (C : Local.Diagram (j + 3)) : Local.Diagram 3 :=
  (solidIndex j).op ⋙ C

/-- The edge plane of a solid: its first index at the interval `[1]`. -/
abbrev edgePlane (Y : Local.Diagram 3) : Local.Diagram 2 :=
  (consIndex (.mk 1) 2).op ⋙ Y

/-- The last two of the last three directions are the last two. -/
theorem planeIndex_succ : (j : ℕ) → planeIndex (j + 1) = consIndex (.mk 1) 2 ⋙ solidIndex j
  | 0 => rfl
  | j + 1 => congrArg (· ⋙ consIndex (.mk 1) (j + 3)) (planeIndex_succ j)

/-- The edge plane of the solid of a target is its plane. -/
theorem edgePlane_solid (j : ℕ) (C : Local.Diagram (j + 3)) :
    edgePlane (solid j C) = plane (j + 1) C :=
  congrArg (fun F : (Fin 2 → SimplexCategory) ⥤ (Fin (j + 3) → SimplexCategory) ↦ F.op ⋙ C)
    (planeIndex_succ j).symm

/-- The last three directions keep the Segal conditions and globularity. -/
theorem isNFoldSegal_solid : ∀ (j : ℕ) {C : Local.Diagram (j + 3)}, IsNFoldSegal C →
    IsNFoldSegal (solid j C)
  | 0, _, h => h
  | j + 1, _, h => isNFoldSegal_solid j (CobordismGeneral.Values.isNFoldSegal_consIndex h (.mk 1))

/-- A target complete from the last direction but one on gives a solid complete in both. -/
theorem satisfiesCSS_solid : ∀ (j : ℕ) {C : Local.Diagram (j + 3)},
    (∀ i : Fin (j + 3), j + 1 ≤ (i : ℕ) → SatisfiesCSS C i) →
      ∀ i : Fin 2, SatisfiesCSS (solid j C) i.succ
  | 0, _, h, i => h _ (by simp)
  | j + 1, _, h, i => satisfiesCSS_solid j (fun l hl ↦
      CobordismGeneral.Values.satisfiesCSS_consIndex
        (h l.succ (by rw [Fin.val_succ]; omega)) (.mk 1)) i

/-- The cells of the last three directions are the last cells of the target. -/
theorem admitsAdjoints_solid : ∀ (j : ℕ) {C : Local.Diagram (j + 3)} {i : ℕ}, 0 < i →
    AdmitsAdjoints (i + j) C → AdmitsAdjoints i (solid j C)
  | 0, _, _, _, h => h
  | j + 1, C, i, hi, h => admitsAdjoints_solid j (C := (consIndex (.mk 1) (j + 3)).op ⋙ C) hi (by
      unfold AdmitsAdjoints at h ⊢
      rw [CobordismGeneral.Values.cells_fixFirst (by omega)]
      exact h)

/-- The solid of an injectively fibrant target is injectively fibrant. -/
theorem isInjectivelyFibrant_solid : ∀ (j : ℕ) {C : Local.Diagram (j + 3)},
    Canon.IsInjectivelyFibrant C → Canon.IsInjectivelyFibrant (solid j C)
  | 0, _, h => h
  | j + 1, _, h => isInjectivelyFibrant_solid j (isInjectivelyFibrant_consIndex h (.mk 1))

/-- **The solid of an injectively fibrant Segal target complete in its last two directions.** -/
theorem isSolid_solid {j : ℕ} {C : Local.Diagram (j + 3)} (hf : Canon.IsInjectivelyFibrant C)
    (hS : IsNFoldSegal C) (hC : ∀ i : Fin (j + 3), j + 1 ≤ (i : ℕ) → SatisfiesCSS C i) :
    IsSolid (solid j C) :=
  ⟨isInjectivelyFibrant_solid j hf, isNFoldSegal_solid j hS, satisfiesCSS_solid j hC⟩

/-- The solid of a target for tangles whose last two directions lie after the delooping ones. -/
theorem isSolid_solid_of_isTangleTarget {k j : ℕ} {C : Local.Diagram (j + 3)}
    (hC : IsTangleTarget k C) (hf : Canon.IsInjectivelyFibrant C) (hk : k ≤ j + 1) :
    IsSolid (solid j C) :=
  isSolid_solid hf hC.isNFoldSegal fun i hi ↦ hC.satisfiesCSS i (hk.trans hi)

/-- The edge plane has adjoints for its edges when the diagram has them for its 2-morphisms. -/
theorem admitsAdjoints_edgePlane {Y : Local.Diagram 3} (hA : AdmitsAdjoints 2 Y) :
    AdmitsAdjoints 1 (edgePlane Y) := by
  unfold AdmitsAdjoints at hA ⊢
  rw [CobordismGeneral.Values.cells_fixFirst Nat.one_pos]
  exact hA

namespace IsSolid

variable {Y : Local.Diagram 3}

/-- The edge plane of a solid is complete in both directions. -/
theorem satisfiesCSS_edgePlane (hY : IsSolid Y) (i : Fin 2) : SatisfiesCSS (edgePlane Y) i :=
  CobordismGeneral.Values.satisfiesCSS_consIndex (hY.complete i) (.mk 1)

/-- The edge plane of a solid is a plane. -/
theorem isPlane_edgePlane (hY : IsSolid Y) : IsPlane (edgePlane Y) :=
  ⟨isInjectivelyFibrant_consIndex hY.fibrant (.mk 1),
    CobordismGeneral.Values.isNFoldSegal_consIndex hY.segal (.mk 1), hY.satisfiesCSS_edgePlane 1⟩

/-- **Every edge of the edge plane is adjointable** when the 2-morphisms of the solid are. -/
theorem isAdjointable_edgePlane (hY : IsSolid Y) (hA : AdmitsAdjoints 2 Y)
    (f : levelPoint (NUpleSimplicialSpace.cells 1 (edgePlane Y)) 1) :
    IsAdjointable (NUpleSimplicialSpace.cells 1 (edgePlane Y)) f :=
  isAdjointable_of_admitsAdjoints (admitsAdjoints_edgePlane hA)
    (hY.satisfiesCSS_edgePlane 1) f

end IsSolid

end TangleGeneral.Values
