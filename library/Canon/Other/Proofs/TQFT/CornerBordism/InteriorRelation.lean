import Canon.Other.Proofs.Lemmas.Algebra.LagrangianRelation
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelationEnds
import Canon.Other.Proofs.Lemmas.TQFT.WeightedCylinder
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Faces
import Canon.Other.Proofs.TQFT.CornerBordism.InteriorCohomology

/-!
# The boundary relation of a three-manifold with corners

A bordism with corners from `W` to `W'` relates the classes of the capped surfaces `W` and `W'`:
two classes are related when they extend to one class that vanishes on the two sides. Through
this relation Lagrangians of the bottom are pushed to the top and those of the top pulled back.

## Main definitions

* `Canon.CornerBordism.interiorRelation M`.
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon.CornerBordism

variable {X Y : ClosedOrientedManifold 1} {W W' : Bordism X Y} (M : CornerBordism W W')

/-- The bottom face in the bordism with corners. -/
def botInclusion : C(W.carrier, M.carrier) :=
  ⟨fun w ↦ M.botCollar (w, 0),
    M.isOpenEmbedding_botCollar.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- The top face in the bordism with corners. -/
def topInclusion : C(W'.carrier, M.carrier) :=
  ⟨fun w ↦ M.topCollar (w, 0),
    M.isOpenEmbedding_topCollar.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- The side over the source in the bordism with corners. -/
def inSideInclusion : C(X.carrier × Icc (0 : ℝ) 1, M.carrier) :=
  ⟨fun p ↦ M.inSide (p, 0),
    M.isOpenEmbedding_inSide.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- The side over the target in the bordism with corners. -/
def outSideInclusion : C(Y.carrier × Icc (0 : ℝ) 1, M.carrier) :=
  ⟨fun p ↦ M.outSide (p, 0),
    M.isOpenEmbedding_outSide.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- The classes of the bordism with corners that vanish on both sides. -/
def sideNullCohomology : Submodule ℝ (RealFirstCohomology M.carrier) :=
  LinearMap.ker (RealFirstCohomology.map M.inSideInclusion) ⊓
    LinearMap.ker (RealFirstCohomology.map M.outSideInclusion)

theorem map_botInclusion_mem {z : RealFirstCohomology M.carrier} (hz : z ∈ M.sideNullCohomology) :
    RealFirstCohomology.map M.botInclusion z ∈ W.interiorCohomology := by
  rw [Bordism.mem_interiorCohomology, RealFirstCohomology.map_map]
  refine RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap ?_ ?_ <;>
    rw [map_zero, RealFirstCohomology.map_map]
  · rw [show (M.botInclusion.comp W.boundaryInclusion).comp inlMap = M.inSideInclusion.comp
      ⟨fun x ↦ (x, ⟨0, by norm_num⟩), continuous_id.prodMk continuous_const⟩ from
      ContinuousMap.ext fun x ↦ M.botCollar_inCollar_zero x, ← RealFirstCohomology.map_map,
      show RealFirstCohomology.map M.inSideInclusion z = 0 from hz.1, map_zero]
  · rw [show (M.botInclusion.comp W.boundaryInclusion).comp inrMap = M.outSideInclusion.comp
      ⟨fun y ↦ (y, ⟨0, by norm_num⟩), continuous_id.prodMk continuous_const⟩ from
      ContinuousMap.ext fun y ↦ M.botCollar_outCollar_zero y, ← RealFirstCohomology.map_map,
      show RealFirstCohomology.map M.outSideInclusion z = 0 from hz.2, map_zero]

theorem map_topInclusion_mem {z : RealFirstCohomology M.carrier} (hz : z ∈ M.sideNullCohomology) :
    RealFirstCohomology.map M.topInclusion z ∈ W'.interiorCohomology := by
  rw [Bordism.mem_interiorCohomology, RealFirstCohomology.map_map]
  refine RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap ?_ ?_ <;>
    rw [map_zero, RealFirstCohomology.map_map]
  · rw [show (M.topInclusion.comp W'.boundaryInclusion).comp inlMap = M.inSideInclusion.comp
      ⟨fun x ↦ (x, ⟨1, by norm_num⟩), continuous_id.prodMk continuous_const⟩ from
      ContinuousMap.ext fun x ↦ M.topCollar_inCollar_zero x, ← RealFirstCohomology.map_map,
      show RealFirstCohomology.map M.inSideInclusion z = 0 from hz.1, map_zero]
  · rw [show (M.topInclusion.comp W'.boundaryInclusion).comp inrMap = M.outSideInclusion.comp
      ⟨fun y ↦ (y, ⟨1, by norm_num⟩), continuous_id.prodMk continuous_const⟩ from
      ContinuousMap.ext fun y ↦ M.topCollar_outCollar_zero y, ← RealFirstCohomology.map_map,
      show RealFirstCohomology.map M.outSideInclusion z = 0 from hz.2, map_zero]

/-- The restrictions to bottom and top of a class that vanishes on the sides. -/
def endRestriction :
    M.sideNullCohomology →ₗ[ℝ] W.interiorCohomology × W'.interiorCohomology :=
  LinearMap.prod
    (((RealFirstCohomology.map M.botInclusion).comp M.sideNullCohomology.subtype).codRestrict _
      fun z ↦ M.map_botInclusion_mem z.2)
    (((RealFirstCohomology.map M.topInclusion).comp M.sideNullCohomology.subtype).codRestrict _
      fun z ↦ M.map_topInclusion_mem z.2)

/-- The relation of a bordism with corners between the interior classes of its bottom and of its
top: the pairs of classes that extend to a class vanishing on both sides. Its image and preimage
of Lagrangians are the Lagrangians that enter the weight of a composite.


-/
def interiorRelation : Submodule ℝ (W.interiorCohomology × W'.interiorCohomology) :=
  LinearMap.range M.endRestriction

theorem mem_interiorRelation {p : W.interiorCohomology × W'.interiorCohomology} :
    p ∈ M.interiorRelation ↔ ∃ z ∈ M.sideNullCohomology,
      RealFirstCohomology.map M.botInclusion z = p.1 ∧
        RealFirstCohomology.map M.topInclusion z = p.2 := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, z.2, rfl, rfl⟩
  · rintro ⟨z, hz, h₁, h₂⟩
    exact ⟨⟨z, hz⟩, Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)⟩

end Canon.CornerBordism

end
