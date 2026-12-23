import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerCover
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerGluing

/-!
# The Euler characteristic of embedded discs and annuli

An embedded contractible space has Euler characteristic `1` and an embedded open annulus `0`.

## Main results

* `Canon.hasEulerChar_range_annulus`.
* `Canon.hasEulerChar_range_of_contractible`.
-/

noncomputable section

open Set Function Topology

namespace Canon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- An embedded product of the circle with the line has Euler characteristic `0`. -/
theorem hasEulerChar_range_annulus {e : Circle × ℝ → X} (he : IsEmbedding e) :
    HasEulerChar ↥(range e) 0 :=
  (hasEulerChar_circle.of_homotopyEquiv (seamHomotopyEquiv Circle).symm).of_homeomorph
    he.toHomeomorph

/-- An embedded contractible space has Euler characteristic `1`. -/
theorem hasEulerChar_range_of_contractible [ContractibleSpace Y] {d : Y → X} (hd : IsEmbedding d) :
    HasEulerChar ↥(range d) 1 :=
  hasEulerChar_of_contractible.of_homeomorph hd.toHomeomorph

end Canon

end
