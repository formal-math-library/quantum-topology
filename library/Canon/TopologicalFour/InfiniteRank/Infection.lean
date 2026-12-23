/-
Infection of a link of the 3-sphere by a knot along an unknotted component.
-/
import Canon.Knot.SatelliteLink
import Canon.Knot.Sphere
import Canon.Knot.Standard

/-!
# Infection

Let `R` be a link of the 3-sphere whose last component `η` is an unknot.  The complement of `η`
is an open solid torus, in which the other components form a pattern.  Infection by a knot `J`
along `η` puts this pattern into a tube of `J` with the Seifert framing, so that the strands
that pass through a disc bounded by `η` are tied into `J` without twisting.

The solid torus is presented as the tube of an auxiliary unknot `u`, of which `η` is a positive
meridian: then the longitude of `η` becomes the meridian of `J`, and the meridian of `η`, which
is parallel to `u`, becomes the Seifert longitude of `J`.

## Main definitions

* `TopologicalFour.IsInfection o R J L`: the link `L` is the result of infection of `R` by `J`
  along the last component of `R`.
-/

open scoped Manifold ContDiff
open Metric (sphere)

noncomputable section

namespace TopologicalFour

/-- The link `L` is the result of **infection** of the link `R` along its last component `η` by
the knot `J`, in the 3-sphere with the orientation `o`.  There are an unknot `u` with a zero-framed
tube `U` that preserves the orientation and a pattern `P` in the solid torus such that `R` is
isotopic to the image of `P` under `U` followed by the meridian of `U`, and `L` is the satellite
of `J` with framing zero by the pattern `P`.

See more: chl-knot-concordance-higher p.6
See more: chl-knot-concordance-higher p.7
Convention: one infection curve, the last component; several come one by one, the others staying components; η is a positive meridian of u; its meridian, linking it +1, goes to the Seifert longitude of J in the same direction (the printed reverse would, with meridians so oriented, glue without reversing the boundary orientation); a relation, fixed up to isotopy. -/
def IsInfection {n : ℕ}
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (R : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
    (J : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  ∃ (P : Fin n → ℝ → ℝ × ℂ) (u : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (U : Knot.Tube u) (R' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)),
    u.IsotopicB Knot.unknot.toSphere ∧ U.IsZeroFramed ∧ U.PreservesOrientation o ∧
      (∀ i s, R' i.castSucc s = U 0 (P i s)) ∧
      (∀ s, R' (Fin.last n) s = U.meridian 0 0 s) ∧
      R.IsotopicB R' ∧ Knot.IsSatelliteLink o J 0 (fun _ => 0) P L

end TopologicalFour

end
