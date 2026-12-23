import Canon.Other.Proofs.Lemmas.TQFT.Surface.SmoothPiece
import Canon.Other.Proofs.TQFT.Bordism

/-!
# Pieces of oriented manifolds and of bordisms

A piece of an oriented manifold `M` on the collar model, not necessarily compact, is a compact
subset together with collars, into `M`, of two halves of its boundary; away from the zero sections
of the collars it is open in `M`. A piece is a bordism, and its inclusion into `M` is smooth with
bijective differentials. The pieces of a bordism are those of its underlying manifold.

## Main definitions

* `CollaredPiece o A B`: a piece from `A` to `B` of a manifold with orientation `o`.
* `CollaredPiece.toBordism`: the piece as a bordism.
* `Bordism.Piece W A B`: a piece of the bordism `W`.
-/

open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Canon

variable {d : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
  [IsManifold (collarModel d) ∞ M]

/-- A piece of the oriented manifold `M` from `A` to `B`: a piece of `M` whose incoming collar
preserves the orientations and whose outgoing collar reverses them. -/
structure CollaredPiece (o : ManifoldOrientation (collarModel d) M)
    (A B : ClosedOrientedManifold d) extends SmoothPiece (d := d) M A.carrier B.carrier where
  isOrientationPreserving_inMap :
    IsOrientationPreserving A.collarOrientation o inMap
  isOrientationReversing_outMap :
    IsOrientationReversing B.collarOrientation o outMap

namespace CollaredPiece

variable {o : ManifoldOrientation (collarModel d) M} {A B : ClosedOrientedManifold d}
  (P : CollaredPiece o A B)

/-- The inclusion of a piece has bijective differentials, also on its boundary. -/
theorem bijective_differential_val (q : P.Space) :
    Bijective (differential (collarModel d) (collarModel d) P.val q) := by
  obtain ⟨(w | p) | p, rfl⟩ := P.surjective_cover q
  · exact bijective_differential (P.isLocalDiffeomorphAt_val w.2) (by simp)
  · have h := PreservesOrientation.bijective (P.isOrientationPreserving_inMap p)
    rw [show P.inMap = P.val ∘ P.inIncl from rfl,
      differential_comp ((P.contMDiff_val _).mdifferentiableAt (by simp))
      ((P.isLocalDiffeomorph_inIncl p).mdifferentiableAt (by simp))] at h
    exact ((bijective_differential (P.isLocalDiffeomorph_inIncl p) (by simp)).of_comp_iff _).1 h
  · have h := PreservesOrientation.bijective (P.isOrientationReversing_outMap p)
    rw [show P.outMap = P.val ∘ P.outIncl from rfl,
      differential_comp ((P.contMDiff_val _).mdifferentiableAt (by simp))
      ((P.isLocalDiffeomorph_outIncl p).mdifferentiableAt (by simp))] at h
    exact ((bijective_differential (P.isLocalDiffeomorph_outIncl p) (by simp)).of_comp_iff _).1 h

/-- The orientation of a piece. -/
def orientation : ManifoldOrientation (collarModel d) P.Space :=
  o.comap P.val (P.contMDiff_val.of_le (by simp)) P.bijective_differential_val

/-- The inclusion of a piece preserves orientation. -/
theorem isOrientationPreserving_val :
    IsOrientationPreserving P.orientation o P.val :=
  o.isOrientationPreserving_comap _ _ _

theorem isOrientationPreserving_inIncl :
    IsOrientationPreserving A.collarOrientation P.orientation P.inIncl := fun p ↦
  PreservesOrientationAt.of_comp_left (g := P.val) (P.isOrientationPreserving_val _)
    (P.isOrientationPreserving_inMap p) ((P.contMDiff_val _).mdifferentiableAt (by simp))
    ((P.isLocalDiffeomorph_inIncl p).mdifferentiableAt (by simp))

theorem isOrientationReversing_outIncl :
    IsOrientationReversing B.collarOrientation P.orientation P.outIncl := fun p ↦
  PreservesOrientationAt.of_comp_left (g := P.val)
    (preservesOrientationAt_neg_neg_iff.2 (P.isOrientationPreserving_val _))
    (P.isOrientationReversing_outMap p) ((P.contMDiff_val _).mdifferentiableAt (by simp))
    ((P.isLocalDiffeomorph_outIncl p).mdifferentiableAt (by simp))

/-- A piece as a bordism. -/
def toBordism [T2Space M] : Bordism A B where
  carrier := P.Space
  orientation := P.orientation
  inCollar := P.inIncl
  outCollar := P.outIncl
  isOpenEmbedding_inCollar := P.isOpenEmbedding_inMap
  isOpenEmbedding_outCollar := P.isOpenEmbedding_outMap
  isLocalDiffeomorph_inCollar := P.isLocalDiffeomorph_inIncl
  isLocalDiffeomorph_outCollar := P.isLocalDiffeomorph_outIncl
  isOrientationPreserving_inCollar := P.isOrientationPreserving_inIncl
  isOrientationReversing_outCollar := P.isOrientationReversing_outIncl
  disjoint_collars := by
    rw [disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact disjoint_left.1 P.disjoint_maps ⟨p, rfl⟩ ⟨q, congrArg P.val hq⟩
  boundary_eq := P.boundary_eq

/-- A piece is homeomorphic to its underlying subset, compatibly with the inclusions. -/
def homeomorphCarrier [T2Space M] : P.toBordism.carrier ≃ₜ P.carrier := Homeomorph.refl _

theorem val_mem_inBoundary_iff [T2Space M] {q : P.toBordism.carrier} :
    q ∈ P.toBordism.inBoundary ↔ ∃ x, P.inMap (x, 0) = P.val q :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨x, congrArg P.val hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, P.val_injective hx⟩⟩

theorem val_mem_outBoundary_iff [T2Space M] {q : P.toBordism.carrier} :
    q ∈ P.toBordism.outBoundary ↔ ∃ y, P.outMap (y, 0) = P.val q :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨x, congrArg P.val hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, P.val_injective hx⟩⟩

end CollaredPiece

namespace Bordism

variable {X Y : ClosedOrientedManifold d}

/-- A piece of the bordism `W`: a piece of its underlying oriented manifold. -/
abbrev Piece (W : Bordism X Y) (A B : ClosedOrientedManifold d) :=
  CollaredPiece W.orientation A B

end Bordism

end Canon
