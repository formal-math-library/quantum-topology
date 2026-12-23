import Canon.AlgebraicTopology.LoopSpace.Recognition
import Canon.Topology.Category.CompactlyGenerated.SmashWH
import Canon.Topology.Category.DeltaGenerated.Quillen.Cube
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.Topology.Category.TopCat.Sphere

/-!
# Classes of based maps of weak Hausdorff k-spaces

* `KTopStar.weakHomotopyEquivalences`, `KTopStar.serreFibrations`,
  `KTopStar.generatingCofibrations`, `KTopStar.generatingAcyclicCofibrations`: the q-model data
  of the category `KTopStar.TObj` of based weak Hausdorff k-spaces.
-/

universe u

open CategoryTheory MonoidalCategory Topology unitInterval

attribute [local instance] KTopStar.instMonoidalT KTopStar.instSymmetricT

namespace KTopStar

/-- The continuous map underlying a based map. -/
abbrev toContinuousMap {X Y : TObj.{u}} (f : X ⟶ Y) : C(X.obj.right, Y.obj.right) :=
  f.hom.right.hom.hom

/-- The based maps whose underlying map is a weak homotopy equivalence, at every base point. -/
def weakHomotopyEquivalences : MorphismProperty TObj.{u} := fun _ _ f =>
  (toContinuousMap f).IsWeakHomotopyEquiv

/-- The based maps whose underlying map is a Serre fibration. -/
def serreFibrations : MorphismProperty TObj.{u} := fun _ _ f =>
  DeltaGeneratedQuillen.IsSerreFibration (toContinuousMap f)

/-- The space `K₊`: a Hausdorff space, made a k-space, with a disjoint basepoint. -/
noncomputable def addBasepoint (K : Type u) [TopologicalSpace K] [T2Space K] : TObj.{u} :=
  ⟨ofPt (KTop.kify (K ⊕ PUnit.{u + 1})) (KTop.toK (Sum.inr PUnit.unit)),
    have : T2Space (KTop.kify (K ⊕ PUnit.{u + 1})) :=
      .of_injective_continuous (WithGeneratedByTopology.equiv (X := KTop.KTest.{u})
        (Y := K ⊕ PUnit.{u + 1})).injective WithGeneratedByTopology.continuous_equiv
    (⟨fun _ g => (isCompact_range g.continuous).isClosed⟩ :
      WeakHausdorffSpace.{u} (KTop.kify (K ⊕ PUnit.{u + 1})))⟩

/-- The based map `f₊`. -/
noncomputable def addBasepointMap {K L : Type u} [TopologicalSpace K] [T2Space K]
    [TopologicalSpace L] [T2Space L] (f : C(K, L)) : addBasepoint K ⟶ addBasepoint L :=
  ObjectProperty.homMk (bmk (fun x => KTop.toK (Sum.map f id (KTop.fromK x)))
    (KTop.continuous_toK_comp _ ((f.continuous.sumMap continuous_id).comp
      WithGeneratedByTopology.continuous_equiv)) rfl)

instance (n : ℕ) : T2Space (TopCat.disk.{u} n) := by unfold TopCat.disk; infer_instance

instance (n : ℕ) : T2Space (TopCat.diskBoundary.{u} n) := by
  unfold TopCat.diskBoundary; infer_instance

/-- The based maps `(∂Dⁿ)₊ → (Dⁿ)₊`, `n ≥ 0`. -/
noncomputable def generatingCofibrations : MorphismProperty TObj.{u} :=
  MorphismProperty.ofHoms fun n : ℕ => addBasepointMap (TopCat.diskBoundaryInclusion.{u} n).hom

/-- The based maps `(Dⁿ)₊ → (Dⁿ × I)₊`, `x ↦ (x, 0)`, `n ≥ 0`. -/
noncomputable def generatingAcyclicCofibrations : MorphismProperty TObj.{u} :=
  MorphismProperty.ofHoms fun n : ℕ =>
    addBasepointMap (⟨fun x => (x, 0), by fun_prop⟩ : C(TopCat.disk.{u} n, TopCat.disk.{u} n × I))

end KTopStar
