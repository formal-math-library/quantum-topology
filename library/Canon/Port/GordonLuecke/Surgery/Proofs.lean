/-
The surgery theorem of Gordon and Luecke, without the bridge: proof.
-/
import Canon.Port.GordonLuecke.Surgery.Statements
import Canon.Port.GordonLuecke.Surgery.Proofs.HalvedTube
import Canon.Lemmas.Port.Notions.Knot.GordonLuecke.Proofs

/-!
# Proof of the surgery theorem

The tube of the statement is only a topological embedding of the solid torus.  At half its
thickness it extends to an open embedding of `S¹ × ℂ` and the surgery along it is the same, so
the theorem for such tubes applies.
-/

open Metric

namespace Knot

section

-- the scalar instances on `ℂ` under which the statement is read
attribute [local instance 10000] NormedField.toNormedCommRing

/-- Surgery along a slope other than the meridian of a knot gives the 3-sphere back on the unknot
only.

Route: the source cites the theorem from Gordon and Luecke, whose proof is followed: the tube is
halved, which keeps the knot and the surgery (`Port.isDehnSurgery_comp_solidTorusShrink`), and
`q ≠ 0` says that the slope is not the meridian (`Port.Slope.ofCoprime_eq_meridian_iff`); the
theorem for tubes with an open collar is
`Port.areHomeoEquivalent_standardCircle_of_surgery_homeomorph_sphere_proved`, by a thin position
and two good level spheres (`Port.GordonLuecke.SurgeryPair.exists_isThin_moved`,
`Port.GordonLuecke.SurgeryPair.exists_goodLevels`) and the contradiction from their graphs of
intersection and Scharlemann cycles (`Port.GordonLuecke.SurgeryPair.isEmpty_goodLevels`).
Departures: topological tubes stand for smooth ones and are smoothed there; the cyclic surgery
theorem is not used. -/
theorem coarseEquivalent_sphereUnknot_of_isDehnSurgeryAlong_homeomorph_sphere_proved
    (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hν : IsTube K ν) (p q : ℤ) (hq : q ≠ 0) (W : Type*) [TopologicalSpace W]
    (hW : Manifold3.IsDehnSurgeryAlong ν p q W)
    (hS : Nonempty (W ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    CoarseEquivalent K sphereUnknot := by
  obtain ⟨e⟩ := hS
  have hpq : IsCoprime p q := hW.2.2.1
  exact Port.areHomeoEquivalent_standardCircle_of_surgery_homeomorph_sphere_proved
    (Port.isTube_comp_solidTorusShrink hW.1 hW.2.1) (Port.tubeCore_comp_solidTorusShrink hν.2.1)
    (fun h => hq ((Port.Slope.ofCoprime_eq_meridian_iff hpq).1 h))
    (Port.isDehnSurgery_comp_solidTorusShrink hW hpq e) (Homeomorph.refl _)

end

end Knot
