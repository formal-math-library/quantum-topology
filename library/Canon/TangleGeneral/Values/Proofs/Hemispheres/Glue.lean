import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Lifting
import Canon.TangleGeneral.Labels.Proofs.PathLabelSub
import Canon.TangleGeneral.Values.Proofs.Hemispheres.Split

/-!
# The labels of the two halves of the boundary sphere

The sphere without its upper pole and the sphere without its lower pole cover it and meet in the
band.

## Main definitions

* `TangleGeneral.Values.halfLabels v`, `bandLabels`: the labels of a half and of the band.
* `TangleGeneral.Values.halfSub v`: the tangles labelled in a half.

## Main results

* `TangleGeneral.Values.halfLabels_union`: the halves cover the labels.
-/

open CategoryTheory Limits Simplicial TangleGeneral.Local TangleGeneral.Labels

noncomputable section

namespace TangleGeneral.Values

variable (c m : ℕ)

/-- The labels of the half around `v`. -/
abbrev halfLabels (v : RadiusSphere m) : Set (PathSpace (spherePlane c m)) :=
  pathLabels (spherePlane c m) (offPole m v)

/-- The labels of the band between the halves. -/
abbrev bandLabels : Set (PathSpace (spherePlane c m)) :=
  halfLabels c m (southPole m) ∩ halfLabels c m (northPole m)

/-- **The two halves cover the labels.** -/
theorem halfLabels_union :
    halfLabels c m (southPole m) ∪ halfLabels c m (northPole m) = Set.univ := by
  refine Set.eq_univ_of_forall fun z => (em _).imp_right fun h e => ?_
  have h' : z.1.1.1 = -(southPole m).1 := not_not.1 h
  have hne : (2 : ℝ) • EuclideanSpace.single (Fin.last m) (1 : ℝ) = 0 := by
    rw [two_smul]
    nth_rw 1 [show EuclideanSpace.single (Fin.last m) (1 : ℝ) =
      -EuclideanSpace.single (Fin.last m) (1 : ℝ) from
        (neg_neg _).symm.trans (h'.symm.trans e)]
    exact neg_add_cancel _
  simp at hne

/-- The tangles labelled in the half around `v`, among those labelled by the sphere. -/
abbrev halfSub (v : RadiusSphere m) : Sub (Labelled (pathStart (spherePlane c m))) :=
  labelSub _ (halfLabels c m v)

/-- The band lies in the half below. -/
theorem bandSub_le_south :
    labelSub (pathStart (spherePlane c m)) (bandLabels c m) ≤ halfSub c m (southPole m) :=
  labelSub_mono _ Set.inter_subset_left

/-- The band lies in the half above. -/
theorem bandSub_le_north :
    labelSub (pathStart (spherePlane c m)) (bandLabels c m) ≤ halfSub c m (northPole m) :=
  labelSub_mono _ Set.inter_subset_right

end TangleGeneral.Values
