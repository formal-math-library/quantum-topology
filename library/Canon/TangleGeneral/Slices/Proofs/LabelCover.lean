import Canon.Lemmas.TangleGeneral.PathPieces
import Canon.TangleGeneral.Slices.Proofs.SlicedLabels

/-!
# A good cover of the labels of slices

A label of a slice is determined by its path, which is any path from a plane orthogonal to the
normal vector of the hyperplane to the base plane.  So the pieces of spaces of paths give an open
cover of the labels which is closed under intersection and consists of contractible or empty sets.

## Main definitions

* `TangleGeneral.Slices.labelPathsHomeo`: labels as paths.
* `TangleGeneral.Slices.labelPiece`: the sets of the cover.

## Main results

* `TangleGeneral.Slices.isOpen_labelPiece`, `exists_mem_labelPiece`, `labelPiece_append`.
* `TangleGeneral.Slices.contractibleSpace_labelPiece`: a nonempty piece is contractible.
-/

open Set unitInterval

noncomputable section

namespace TangleGeneral.Slices

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {d : ℕ}
  {ι : F →ₗᵢ[ℝ] E} {u : E} {B : RealGrassmannian d E}

/-- The path of a label starts orthogonal to `u` and ends at the base plane. -/
theorem path_mem_pathsFromTo (hι : range ι = {x | inner ℝ u x = 0}) (z : SlicedLabels ι B) :
    z.1.2 ∈ pathsFromTo u B := by
  refine ⟨?_, z.2.2⟩
  rw [z.2.1]
  exact includePlane_apply_normal hι z.1.1

/-- The plane of a path from a plane orthogonal to `u` starts it. -/
theorem start_eq_includePlane_levelPlane (hι : range ι = {x | inner ℝ u x = 0}) (hn : ‖u‖ = 1)
    (γ : ↥(pathsFromTo u B)) : γ.1 0 = includePlane ι
      (levelPlane hι hn ⟨γ.1 0, apply_ne_self_of_apply_eq_zero hn γ.2.1⟩) := by
  rw [includePlane_levelPlane, slidePlane_of_apply_eq_zero _ γ.2.1]

/-- **Labels of slices as paths of planes** from a plane orthogonal to `u` to the base plane. -/
def labelPathsHomeo (hι : range ι = {x | inner ℝ u x = 0}) (hn : ‖u‖ = 1) :
    SlicedLabels ι B ≃ₜ ↥(pathsFromTo u B) where
  toFun z := ⟨z.1.2, path_mem_pathsFromTo hι z⟩
  invFun γ := ⟨(levelPlane hι hn ⟨γ.1 0, apply_ne_self_of_apply_eq_zero hn γ.2.1⟩, γ.1),
    start_eq_includePlane_levelPlane hι hn γ, γ.2.2⟩
  left_inv z := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    refine (congrArg (levelPlane hι hn) (Subtype.ext z.2.1 : _ = (⟨includePlane ι z.1.1,
      apply_ne_self_of_apply_eq_zero hn (includePlane_apply_normal hι _)⟩ :
        RegularPlane d u))).trans ?_
    exact levelPlane_includePlane hι hn z.1.1
  right_inv γ := rfl
  continuous_toFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (((levelPlane hι hn).continuous.comp
    (((continuous_eval_const (0 : I)).comp continuous_subtype_val).subtype_mk _)).prodMk
      continuous_subtype_val).subtype_mk _

/-- The labels whose paths lie in a piece. -/
def labelPiece (l : List ((I × I) × RealGrassmannian d E)) : Set (SlicedLabels ι B) :=
  {z | z.1.2 ∈ pathPiece l}

/-- Pieces are open. -/
theorem isOpen_labelPiece (l : List ((I × I) × RealGrassmannian d E)) :
    IsOpen (labelPiece (ι := ι) (B := B) l) :=
  (isOpen_pathPiece l).preimage (continuous_snd.comp continuous_subtype_val)

/-- Intersections of pieces are pieces. -/
theorem labelPiece_append (l l' : List ((I × I) × RealGrassmannian d E)) :
    labelPiece (ι := ι) (B := B) (l ++ l') = labelPiece l ∩ labelPiece l' := by
  ext z
  exact (Set.ext_iff.1 (pathPiece_append l l') z.1.2)

/-- **The pieces cover the labels.** -/
theorem exists_mem_labelPiece (z : SlicedLabels ι B) :
    ∃ l, CoversTimes l ∧ z ∈ labelPiece l :=
  exists_mem_pathPiece z.1.2

/-- **A nonempty piece is contractible.** -/
theorem contractibleSpace_labelPiece (hι : range ι = {x | inner ℝ u x = 0}) (hn : ‖u‖ = 1)
    {l : List ((I × I) × RealGrassmannian d E)} (hl : CoversTimes l)
    (hne : (labelPiece (ι := ι) (B := B) l).Nonempty) :
    ContractibleSpace ↥(labelPiece (ι := ι) (B := B) l) := by
  obtain ⟨z, hz⟩ := hne
  have := contractibleSpace_pathPiece (isMixClosed_pathsFromTo u B) hl
    ⟨z.1.2, (labelPathsHomeo hι hn z).2, hz⟩
  have e : ↥(labelPiece (ι := ι) (B := B) l) ≃ₜ ↥(pathsFromTo u B ∩ pathPiece l) :=
    { toFun := fun z => ⟨z.1.1.2, (labelPathsHomeo hι hn z.1).2, z.2⟩
      invFun := fun γ => ⟨(labelPathsHomeo hι hn).symm ⟨γ.1, γ.2.1⟩, γ.2.2⟩
      left_inv := fun z => Subtype.ext ((labelPathsHomeo hι hn).symm_apply_apply z.1)
      right_inv := fun γ => rfl
      continuous_toFun :=
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := ((labelPathsHomeo hι hn).symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _ }
  exact e.contractibleSpace

end TangleGeneral.Slices
