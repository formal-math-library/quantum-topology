import Canon.AlgebraicTopology.TQFT.Reflection.Basic
import Canon.CategoryTheory.Monoidal.Braided.Reverse
import Canon.Geometry.Manifold.Bordism.CobordismCategory
import Canon.Geometry.Manifold.Bordism.TwoCob
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

open CategoryTheory Manifold
open scoped Manifold ContDiff

noncomputable section

universe u

namespace QT.Witnesses.AlgebraicTopology.TQFT.AtiyahSegal.Basic

/-- The (unique) tangent orientation of an empty manifold. -/
def emptyOrientation {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [IsEmpty M] (m : ℕ) : TangentOrientation I M m where
  toFun x := isEmptyElim x
  exists_frame x := isEmptyElim x

/-- The empty closed oriented `n`-manifold: the monoidal unit of `(Cob(n+1), ⊔, ∅)`. -/
def emptyObj (n : ℕ) : ClosedOrientedManifold.{u} n :=
  letI : TopologicalSpace PEmpty.{u + 1} := ⊥
  letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) PEmpty.{u + 1} := ChartedSpace.empty _ _
  { carrier := PEmpty
    isManifold := IsManifold.empty _
    orientation := emptyOrientation _ _ _ }

theorem isEmpty_emptyObj (n : ℕ) : IsEmpty (emptyObj.{u} n).carrier :=
  inferInstanceAs (IsEmpty PEmpty)

/-- The empty `(n+1)`-manifold as a cobordism `∅ → ∅`. -/
def emptyCob (n : ℕ) : ClosedOrientedManifold.Cobordism (emptyObj.{u} n) (emptyObj.{u} n) :=
  letI : TopologicalSpace PEmpty.{u + 1} := ⊥
  letI : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1))
    PEmpty.{u + 1} := ChartedSpace.empty _ _
  haveI : IsEmpty (emptyObj.{u} n).carrier := isEmpty_emptyObj n
  { W := PEmpty
    isManifold := IsManifold.empty _
    orientation := emptyOrientation _ _ _
    inclIn := fun y => isEmptyElim y
    inclOut := fun y => isEmptyElim y
    isSmoothEmbedding_inclIn :=
      ⟨⟨ULift ℝ, inferInstance, inferInstance, fun y => isEmptyElim y⟩,
        Topology.IsEmbedding.of_subsingleton _⟩
    isSmoothEmbedding_inclOut :=
      ⟨⟨ULift ℝ, inferInstance, inferInstance, fun y => isEmptyElim y⟩,
        Topology.IsEmbedding.of_subsingleton _⟩
    disjoint_range := by simp
    range_union := by ext x; exact isEmptyElim x
    isBoundaryOrientation_in := by
      unfold TangentOrientation.IsBoundaryOrientation
      intro y; exact isEmptyElim y
    isBoundaryOrientation_out := by
      unfold TangentOrientation.IsBoundaryOrientation
      intro y; exact isEmptyElim y }

/-- The empty cobordism is self-dual on the nose (same manifold, ends swapped). -/
theorem emptyCob_dual_W (n : ℕ) : (emptyCob.{u} n).dual.W = (emptyCob.{u} n).W := rfl

instance : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
  Module.finrank_zero_iff.mp (by rw [finrank_euclideanSpace, Fintype.card_fin])

/-- The positively oriented point `+`, an object of `Cob(1)`. -/
def posPoint : ClosedOrientedManifold.{0} 0 where
  carrier := EuclideanSpace ℝ (Fin 0)
  compactSpace := ⟨Set.subsingleton_of_subsingleton.isCompact⟩
  orientation :=
    { toFun := fun _ => positiveOrientation
      exists_frame := fun _ => by
        refine ⟨Set.univ, Filter.univ_mem, fun i => i.elim0, fun i => i.elim0, true,
          fun x _ => ?_⟩
        have : Subsingleton
            (TangentSpace (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 0))) x) :=
          inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
        refine ⟨Module.Basis.empty _, fun i => i.elim0, ?_⟩
        rw [Module.Basis.orientation_isEmpty]
        exact iff_of_true rfl rfl }

end QT.Witnesses.AlgebraicTopology.TQFT.AtiyahSegal.Basic
