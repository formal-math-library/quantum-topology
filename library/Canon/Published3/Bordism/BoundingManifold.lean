/-
Disjoint unions of bounding manifolds, and bounding manifolds of closed surfaces as bordisms with
corners.
-/
import Canon.Bordism.Signature

/-!
# Operations on bounding manifolds

A bounding manifold of a closed oriented manifold `P` is a compact oriented manifold whose boundary
is `P`, with a collar of its boundary.  The disjoint union of bounding manifolds of `P` and of `P'`
is a bounding manifold of `P ⊔ P'`.  A bounding manifold of a closed manifold `X` is a bordism from
the empty manifold to `X`, also in the bicategory of bordisms with corners, where `X` is a bordism
from the empty manifold to itself.

## Main definitions

* `Published3.boundingSum W W'`: the disjoint union of two bounding manifolds.
* `Published3.boundingTwoBordism W`: a bounding manifold of the closed manifold `X` as a bordism
  from the empty manifold to `X`.
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace Published3

section Sum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}
  {P' : Type} [TopologicalSpace P'] [ChartedSpace H P'] [IsManifold I ∞ P']
  {o' : Manifold.Orientation I P'}

/-- The **disjoint union** `W ⊔ W'` of an oriented manifold `W` with boundary `P` and an oriented
manifold `W'` with boundary `P'`, both with collars of their boundaries: an oriented manifold with
boundary `P ⊔ P'`, whose collar is the disjoint union of the two collars.

See more: carqueville-runkel-introductory-lectures-tqft p.10
See more: atiyah-tqft-1988 p.5 -/
def boundingSum (W : Bounding I P o) (W' : Bounding I P' o') :
    Bounding I (P ⊕ P') (o.sum o') where
  carrier := W.carrier ⊕ W'.carrier
  orientation := W.orientation.sum W'.orientation
  collar := Manifold.sumCollar W.collar W'.collar
  isLocalDiffeomorph_collar :=
    Manifold.isLocalDiffeomorph_sumCollar W.isLocalDiffeomorph_collar W'.isLocalDiffeomorph_collar
  injective_collar := Manifold.injective_sumCollar W.injective_collar W'.injective_collar
  reverses_collar :=
    Manifold.Orientation.reverses_sumCollar W.reverses_collar W'.reverses_collar
  boundary_eq := by
    rw [ModelWithCorners.boundary_disjointUnion, W.boundary_eq, W'.boundary_eq]
    exact (Manifold.image_sumCollar W.collar W'.collar {t | t.1 0 = 0}).symm

end Sum

section Closed

open ClosedOrientedManifold (empty)

variable {m : ℕ} {X : BordismB (empty m) (empty m)}

/-- A compact oriented manifold `W` with boundary a closed oriented manifold `X` of dimension
`m + 1`, **as a bordism from the empty manifold to `X`**: `X` is given as a bordism from the empty
manifold of dimension `m` to itself, and `W` as a bordism with corners from the empty bordism to
`X`.  The collar of its target is the collar of `W`; its source and its two sides are empty.

See more: carqueville-runkel-introductory-lectures-tqft p.10 -/
def boundingTwoBordism (W : Bounding (𝓡∂ (m + 1)) X.carrier X.orientation) :
    TwoBordism (emptyBordism (empty m) (empty m)) X :=
  haveI := isEmpty_cylinder_empty m
  { carrier := W.carrier
    orientation := W.orientation
    sourceCollar := fun p => isEmptyElim p.2
    targetCollar := W.collar
    inCollar := fun p => isEmptyElim p.2
    outCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_sourceCollar := fun p => isEmptyElim p.2
    injective_sourceCollar := fun p => isEmptyElim p.2
    preserves_sourceCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_targetCollar := W.isLocalDiffeomorph_collar
    injective_targetCollar := W.injective_collar
    reverses_targetCollar := W.reverses_collar
    isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
    injective_inCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_outCollar := fun p => isEmptyElim p.2
    injective_outCollar := fun p => isEmptyElim p.2
    disjoint_range_sourceCollar_targetCollar := by
      rw [Set.range_eq_empty]
      exact Set.empty_disjoint _
    disjoint_range_inCollar_outCollar := by
      rw [Set.range_eq_empty]
      exact Set.empty_disjoint _
    exists_sourceCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_sourceCollar_outCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_targetCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_targetCollar_outCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    boundary_eq := by
      rw [W.boundary_eq]
      simp [Set.eq_empty_of_isEmpty] }

end Closed

end Published3
