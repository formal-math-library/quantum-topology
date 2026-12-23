import Canon.Skein.Hecke.RibbonCategory
import Canon.Skein.Hecke.RibbonCategory.Sanity

noncomputable section

open YoungDiagram Homfly Homfly.LabelledFramedPoints

namespace QT.Witnesses.Skein.Hecke.RibbonCategory

/-- `□ ∈ Γ_{2,1}`: one row of length `1 ≤ K = 1`, one column of length `1 < N = 2`. -/
theorem box_mem_admissible_two_one : box ∈ admissible 2 1 :=
  (RibbonCategorySanity.box_mem_admissible 2 1).2 ⟨le_rfl, le_rfl⟩

/-- The object `2 = □ ⊗ □` of `H^{Γ_{2,1}}` (`N = 2`, `K = 1`): the points `∓1/4` of the real
axis, direction `1`, sign `+`, each labelled `□`. Not the empty object: it has two points. -/
def twoBoxes : LabelledFramedPoints 2 1 :=
  boxes 2 box_mem_admissible_two_one

/-- `twoBoxes` has exactly two points. -/
theorem twoBoxes_card : twoBoxes.points.card = 2 :=
  RibbonCategorySanity.boxes_card 2 box_mem_admissible_two_one

/-- Every label of `twoBoxes` is the box `□`. -/
theorem twoBoxes_label (p : twoBoxes.points) : twoBoxes.label p = box := rfl

end QT.Witnesses.Skein.Hecke.RibbonCategory

