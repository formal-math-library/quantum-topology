import Canon.TangleGeneral.Higher.Proofs.Cover.SlopeSteps
import Canon.TangleGeneral.Higher.Proofs.Meets.Local
import Canon.TangleGeneral.Higher.Proofs.Meets.Members

/-!
# The meets of slope classes from those with the identity

Multiplying the matrices of a meet on the right by the inverse of one of them gives a meet with
the identity among its matrices, again of positive determinants.  So when every meet is twisted
onto the one so normalised, and those with the identity attach pairs whose families are restricted
from one family, every meet has pairs over the unit data of that family, and over all maps when
its members are forced.

## Main results

* `TangleGeneral.Higher.hasPairs_slopeMeet_of_normalised`: **the meets of the first step.**
* `TangleGeneral.Higher.hasPairs_slopeMeet_of_normalised_forced`: **those of the later steps.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismGeneral.Generation (cubeOld cubeOld_le_long cubeLong_le)
open TangleGeneral.Local (Sub IsPairAttached classesOver pointClasses)
open TangleGeneral.Values (shape shapeMap cubeUnitClasses)
open TangleGeneral.Continuous (markedSub markedSub_mono markedSub_le_joinMeet)
open TangleGeneral.Labels (baseMap)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ}

/-- The matrices of a meet normalised at one of them have positive determinants and the identity
there. -/
theorem det_pos_and_eq_one_of_normalised {N : ℕ} {g : ℕ → Matrix (Fin N) (Fin N) ℝ}
    (hg : ∀ i, 0 < (g i).det) (a : ℕ) :
    (∀ i, 0 < (g i * (g a)⁻¹).det) ∧ g a * (g a)⁻¹ = 1 := by
  refine ⟨fun i ↦ ?_, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hg a).ne')⟩
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact mul_pos (hg i) (inv_pos.2 (hg a))

variable {C : Local.Diagram (k + (m + 2))}

/-- At step `l` in dimension `m + 2` the pairs of a meet normalised at one of its matrices give
pairs to the meet, over the same maps. -/
abbrev IsNormalisable (hC : IsTangleTarget k C) (l : ℕ) : Prop :=
  ∀ g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ, (∀ i, 0 < (g i).det) →
    ∀ v : Finset ℕ, ∀ a ∈ v, ∀ T : Set (SSet.π₀ (mapSpace (markedPart k (m + 1) l).toDiagram
        (Canon.InjectiveReplacement.obj C))),
      HasPairs (j := k + m) hC (Nat.le_add_right k (m + 1)) T
        (markedSub_le_joinMeet (G₀ := filtrationCondition k (m + 1) l)
          (Gs := fun i ↦ slopeCondition k (m + 1) (g i * (g a)⁻¹) l) (baseMap 0 k (m + 2))
          (fun _ ↦ rfl) {v}) →
      HasPairs (j := k + m) hC (Nat.le_add_right k (m + 1)) T
        (markedSub_le_joinMeet (G₀ := filtrationCondition k (m + 1) l)
          (Gs := fun i ↦ slopeCondition k (m + 1) (g i) l) (baseMap 0 k (m + 2))
          (fun _ ↦ rfl) {v})

/-- The meets with the identity at step `l` attach pairs whose families are restricted, up to
homotopy, from one family `u₁`. -/
abbrev HasAlignedPairs {l : ℕ} {B₁ : SSet.{0}}
    (u₁ : (shape (cubeOld (k + m))).toDiagram ⋙ tensorRight B₁ ⟶
      (markedPart k (m + 1) l).toDiagram) : Prop :=
  ∀ g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ, (∀ i, 0 < (g i).det) →
    ∀ v : Finset ℕ, ∀ a ∈ v, g a = 1 →
      ∃ (B : SSet.{0}) (ρ : B ⟶ B₁) (u : (shape (cubeOld (k + m))).toDiagram ⋙ tensorRight B ⟶
          (markedPart k (m + 1) l).toDiagram),
        IsPairAttached u
          (Functor.whiskerRight (shapeMap (cubeOld_le_long (k + m))) (tensorRight B))
          (Functor.whiskerRight (shapeMap (cubeLong_le (k + m))) (tensorRight B))
          (Sub.homOfLE (markedSub_le_joinMeet (G₀ := filtrationCondition k (m + 1) l)
            (Gs := fun i ↦ slopeCondition k (m + 1) (g i) l) (baseMap 0 k (m + 2))
            (fun _ ↦ rfl) {v})) ∧
        SSet.π₀.mk (mapSpace.ofHom u) = SSet.π₀.mk (mapSpace.ofHom
          (Functor.whiskerLeft (shape (cubeOld (k + m))).toDiagram
            ((tensoringRight SSet.{0}).map ρ) ≫ u₁))

variable (hC : IsTangleTarget k C) {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}

/-- **The meets of the first step have pairs over the unit data of one family**, when those with
the identity attach pairs restricted from it and every meet is twisted onto a normalised one. -/
theorem hasPairs_slopeMeet_of_normalised (hg : ∀ i, 0 < (g i).det) (ht : IsNormalisable hC 1)
    {B₁ : SSet.{0}} {u₁ : (shape (cubeOld (k + m))).toDiagram ⋙ tensorRight B₁ ⟶
      (markedPart k (m + 1) 1).toDiagram} (hu : HasAlignedPairs u₁)
    (v : Finset ℕ) (hv : v.Nonempty) :
    HasPairs (j := k + m) hC (Nat.le_add_right k (m + 1))
      (⋂ _i : PUnit.{1}, classesOver _ u₁ (pointClasses _
        (cubeUnitClasses (j := k + m)
          (Values.plane_replacement hC (Nat.le_add_right k (m + 1))).1) B₁))
      (markedSub_le_joinMeet (G₀ := filtrationCondition k (m + 1) 1)
        (Gs := fun i ↦ slopeCondition k (m + 1) (g i) 1) (baseMap 0 k (m + 2))
        (fun _ ↦ rfl) {v}) := by
  obtain ⟨a, ha⟩ := hv
  obtain ⟨hdet, hone⟩ := det_pos_and_eq_one_of_normalised hg a
  obtain ⟨B, ρ, u, hB, e⟩ := hu _ hdet v a ha hone
  have hZ := Local.isTarget_replacement hC.isNFoldSegal.1 fun d ↦ hC.kanComplex d.unop
  exact ht g hg v a ha _ <| HasPairs.of_zigzag hC (Nat.le_add_right k (m + 1))
    (Category.comp_id _) (Category.comp_id _) (Local.isLocal_of_isIso (𝟙 _) _ hZ)
    (Local.isLocal_of_isIso (𝟙 _) _ hZ) hB
    (classesOver_pointClasses_subset_of_members (fun _ : PUnit.{1} ↦ u₁) u
      fun b ↦ ⟨⟨⟩, _, mk_member_eq_of_restriction ρ e b⟩)

/-- **The meets of a later step have pairs over all maps**, when those with the identity attach
pairs restricted from a family with forced members and every meet is twisted onto a normalised
one. -/
theorem hasPairs_slopeMeet_of_normalised_forced (hg : ∀ i, 0 < (g i).det) {l : ℕ}
    (ht : IsNormalisable hC l) {B₁ : SSet.{0}}
    {u₁ : (shape (cubeOld (k + m))).toDiagram ⋙ tensorRight B₁ ⟶
      (markedPart k (m + 1) l).toDiagram}
    (hmem : ∀ a : B₁ _⦋0⦌, ∃ (a' : B₁ _⦋0⦌) (w : (shape (cubeOld (k + m))).toDiagram ⟶
        (markedPart k (m + 1) l).toDiagram),
      SSet.π₀.mk a' = SSet.π₀.mk a ∧
      mapSpace.ofHom w = (Local.member _ _ B₁).app (op ⦋0⦌) (a', mapSpace.ofHom u₁) ∧
      classesOver (Canon.InjectiveReplacement.obj C) w
        (cubeUnitClasses (j := k + m)
          (Values.plane_replacement hC (Nat.le_add_right k (m + 1))).1) = Set.univ)
    (hu : HasAlignedPairs u₁) (v : Finset ℕ) (hv : v.Nonempty) :
    HasPairs (j := k + m) hC (Nat.le_add_right k (m + 1)) Set.univ
      (markedSub_le_joinMeet (G₀ := filtrationCondition k (m + 1) l)
        (Gs := fun i ↦ slopeCondition k (m + 1) (g i) l) (baseMap 0 k (m + 2))
        (fun _ ↦ rfl) {v}) := by
  obtain ⟨a, ha⟩ := hv
  obtain ⟨hdet, hone⟩ := det_pos_and_eq_one_of_normalised hg a
  obtain ⟨B, ρ, u, hB, e⟩ := hu _ hdet v a ha hone
  have hZ := Local.isTarget_replacement hC.isNFoldSegal.1 fun d ↦ hC.kanComplex d.unop
  refine ht g hg v a ha _ <| HasPairs.of_zigzag hC (Nat.le_add_right k (m + 1))
    (Category.comp_id _) (Category.comp_id _) (Local.isLocal_of_isIso (𝟙 _) _ hZ)
    (Local.isLocal_of_isIso (𝟙 _) _ hZ) hB fun c _ ↦ ?_
  refine classesOver_pointClasses_subset_of_members (fun _ : PUnit.{1} ↦ u₁) u
    (fun b ↦ ⟨⟨⟩, _, mk_member_eq_of_restriction ρ e b⟩) (Set.mem_iInter.2 fun _ ↦ ?_)
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  exact mem_pointClasses_of_members u₁ hmem y

end TangleGeneral.Higher
