import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.CylinderDouble
import Canon.Other.Proofs.TQFT.CornerBordism.MappingCylinder

/-!
# Unit diffeomorphisms of composition

An identity cylinder glued to a bordism at either end is absorbed by a diffeomorphism relative to
the boundary. Both diffeomorphisms are the inclusion of the bordism away from a piece of the
collar used for gluing.

## Main definitions

* `Canon.Bordism.Iso.leftUnit W`, `Canon.Bordism.Iso.rightUnit W`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology

noncomputable section

namespace Canon.Bordism.Iso

open Canon.Manifold

variable {d : ℕ} {X Y : ClosedOrientedManifold d} (W : Bordism X Y)

theorem isCylinderGluing_left :
    IsCylinderGluing (𝓡 d) (collarModel d) W.inCollar (X.idCylinder.gluing W).inr
      (fun q ↦ (X.idCylinder.gluing W).seam (q.1, -q.2))
      (fun p ↦ (X.idCylinder.gluing W).inl (p.1, intervalFlip p.2)) :=
  (X.idCylinder.gluing W).isCylinderGluing_inr rfl

theorem isCylinderGluing_right :
    IsCylinderGluing (𝓡 d) (collarModel d) W.outCollar (W.gluing Y.idCylinder).inl
      (W.gluing Y.idCylinder).seam (W.gluing Y.idCylinder).inr :=
  (W.gluing Y.idCylinder).isCylinderGluing_inl rfl

/-- The cylinder glued to the incoming end is absorbed into the collar. -/
def leftUnit : Iso (X.idCylinder.comp W) W :=
  Iso.symm
    { toDiffeomorph := diffeomorphOfBijectiveLocal _
        (isCylinderGluing_left W).isLocalDiffeomorph_absorbMap
        ⟨(isCylinderGluing_left W).absorbMap_injective,
          (isCylinderGluing_left W).absorbMap_surjective⟩
      isOrientationPreserving := (X.idCylinder.gluing W).isOrientationPreserving_absorbMap_inr rfl
        (hc₁ := X.idCylinder.isOrientationPreserving_gluing₁ W)
        (hc₂ := X.idCylinder.isOrientationReversing_gluing₂ W)
      inCollar_eq := fun x ↦ by
        filter_upwards [eventually_halfLineCoord_lt x (by norm_num : (0 : ℝ) < 1 / 16)] with p hp
        exact (X.idCylinder.gluing W).absorbMap_collar₂ rfl (y := p.1) (s := p.2) hp.le
      outCollar_eq := fun y ↦ by
        obtain ⟨ε, hε, h⟩ := (isCylinderGluing_left W).exists_absorbMap_eq_left
          W.isOpenEmbedding_outCollar.continuous
          fun y' hy' ↦ disjoint_left.1 W.disjoint_collars hy' ⟨(y', 0), rfl⟩
        filter_upwards [eventually_halfLineCoord_lt y hε] with p hp
        exact h p.1 p.2 hp }

/-- The cylinder glued to the outgoing end is absorbed into the collar. -/
def rightUnit : Iso (W.comp Y.idCylinder) W :=
  Iso.symm
    { toDiffeomorph := diffeomorphOfBijectiveLocal _
        (isCylinderGluing_right W).isLocalDiffeomorph_absorbMap
        ⟨(isCylinderGluing_right W).absorbMap_injective,
          (isCylinderGluing_right W).absorbMap_surjective⟩
      isOrientationPreserving := (W.gluing Y.idCylinder).isOrientationPreserving_absorbMap_inl rfl
        (hc₁ := W.isOrientationPreserving_gluing₁ Y.idCylinder)
        (hc₂ := W.isOrientationReversing_gluing₂ Y.idCylinder)
      inCollar_eq := fun x ↦ by
        obtain ⟨ε, hε, h⟩ := (isCylinderGluing_right W).exists_absorbMap_eq_left
          W.isOpenEmbedding_inCollar.continuous
          fun x' hx' ↦ disjoint_left.1 W.disjoint_collars ⟨(x', 0), rfl⟩ hx'
        filter_upwards [eventually_halfLineCoord_lt x hε] with p hp
        exact h p.1 p.2 hp
      outCollar_eq := fun y ↦ by
        filter_upwards [eventually_halfLineCoord_lt y (by norm_num : (0 : ℝ) < 1 / 16)] with p hp
        exact (W.gluing Y.idCylinder).absorbMap_collar₁ rfl (y := p.1) (s := p.2) hp.le }

/-- Off the collar the left unit forgets the cylinder. -/
theorem leftUnit_inr {w : W.carrier}
    (hw : w ∉ W.inCollar '' {p | halfLineCoord p.2 ≤ 5}) :
    (leftUnit W).toDiffeomorph ((X.idCylinder.gluing W).inr w) = w :=
  (leftUnit W).toDiffeomorph.eq_symm_apply.1 ((isCylinderGluing_left W).absorbMap_eq_left hw).symm

/-- On the collar the inverse of the right unit is the turned-over cylinder followed by the
stretched seam. -/
theorem rightUnit_symm_outCollar (p : Y.Collar) :
    (rightUnit W).toDiffeomorph.symm (W.outCollar p) =
      absorbCollar (W.gluing Y.idCylinder).seam (W.gluing Y.idCylinder).inr p :=
  (isCylinderGluing_right W).absorbMap_collar p

/-- Off the collar the right unit forgets the cylinder. -/
theorem rightUnit_inl {w : W.carrier}
    (hw : w ∉ W.outCollar '' {p | halfLineCoord p.2 ≤ 5}) :
    (rightUnit W).toDiffeomorph ((W.gluing Y.idCylinder).inl w) = w :=
  (rightUnit W).toDiffeomorph.eq_symm_apply.1 ((isCylinderGluing_right W).absorbMap_eq_left hw).symm

end Canon.Bordism.Iso
