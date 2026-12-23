/-
The flattenings of the ordered tetrahedra of the knot 6₂.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.FlatteningCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixTwo.Gluing

/-!
# The flattenings of the gluing of `6₂`

In the order of `rank` the half logarithms of the squared determinants along the edges flatten the
tetrahedra with `p = (0, 1, 1, 0, 2)` and `q = (0, -1, 1, 0, -1)`.

## Main results

* `VolumeConjecture.Expansion.SixTwo.exists_flattening`
-/

noncomputable section

namespace VolumeConjecture.Expansion.SixTwo

/-- The integers of the flattenings. -/
theorem flatteningTest :
    gluingData.flatteningTest rank ![0, 1, 1, 0, 2] ![0, -1, 1, 0, -1] = true := by
  decide +kernel

/-- The flattenings of the half logarithms along the edges. -/
theorem exists_flattening {u : ℂ} (hu : gluingData.root.IsRoot u) :
    ∃ F : Fin 5 → FlattenedBloch.Flattening, ∀ i,
      let l := halfLogDet
        (orderedVertices (gluingData.gluing u) (fun i => (GluingData.rankPerm rank i).symm) i)
      (F i).logParam 0 = l 0 3 + l 1 2 - l 0 2 - l 1 3 ∧
      (F i).logParam 1 = l 0 2 + l 1 3 - l 0 1 - l 2 3 ∧
      (F i).z.1 = fracValue u (gluingData.flatShape rank i) ∧
      (F i).p = ![0, 1, 1, 0, 2] i ∧ (F i).q = ![0, -1, 1, 0, -1] i :=
  GluingData.exists_flattening_of_flatteningTest gluingData_isValid hu flatteningTest

end VolumeConjecture.Expansion.SixTwo

end
