import Canon.TangleGeneral.Higher.Proofs.Birth.PlaneSources
import Canon.TangleGeneral.Higher.Proofs.Birth.RelabelStage

/-!
# The turns of the sources of graphs

At the end of a deformation through graphs the planes with the labels of the source points are
natural fields of planes with labels over them.  So the sources have turns onto the planes, which
see the paths of the labels and the planes alone.

## Main definitions

* `TangleGeneral.Higher.GraphChoice.planeSources`: **the planes and sources at the end.**
* `TangleGeneral.Higher.GraphChoice.sourceTurn`: the turns of the sources onto the planes.

## Main results

* `TangleGeneral.Higher.GraphChoice.sourceTurn_congr`: they see the paths and planes alone.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Labels (baseMap)

noncomputable section

namespace TangleGeneral.Higher.GraphChoice

variable {k n : ℕ} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles (baseMap 0 k (n + 1)) (Mark k n)).obj d).Subcomplex}
  {S : SimplexData (Z : SSet.{0})} {r : Fin (k + n)} (C : GraphChoice S r)
  {L : SimplexCategoryᵒᵖ} (D : S.Data L)

/-- **The planes and the labels of the sources at the end.** -/
def planeSources : PlaneSources S r where
  plane D := C.plane (fun _ ↦ 1) D
  label D := sourceLabel (C.source (fun _ ↦ 1) D) (C.point D) (C.point_mem (fun _ ↦ 1) D)
  isPlaneField D := C.isPlaneField (fun _ ↦ 1) D
  isSource D s := C.isSource (fun _ ↦ 1) D s
  congr h s := by
    obtain ⟨_, hs, hp⟩ := C.congr (fun _ ↦ 1) h
    exact ⟨congrArg (fun z ↦ z.1.2) (sourceLabel_congr _ _ hs (hp s).1),
      congrArg (fun P ↦ LinearMap.range P.toLinearMap) (hp s).2.2.1⟩
  natural f D s := by
    obtain ⟨_, hs, hp⟩ := C.natural f (fun _ ↦ 1) D
    exact ⟨congrArg (fun z ↦ z.1.2) (sourceLabel_spatial _ _ f.unop.toOrderHom hs (hp s).1),
      congrArg (fun P ↦ LinearMap.range P.toLinearMap) (hp s).2.2.1⟩

/-- **The turn of the source at a parameter onto the plane there.** -/
def sourceTurn (s : ExtSimplex L.unop.len) : PlanePath k (n + 1) :=
  C.planeSources.turn D s

variable {C D} in
/-- **It depends on the path of the source and the plane alone.** -/
theorem sourceTurn_congr {C' : GraphChoice S r} {L' : SimplexCategoryᵒᵖ} {D' : S.Data L'}
    {s : ExtSimplex L.unop.len} {s' : ExtSimplex L'.unop.len}
    (hz : (sourceLabel (C.source (fun _ ↦ 1) D) (C.point D) (C.point_mem (fun _ ↦ 1) D) s).1.2 =
      (sourceLabel (C'.source (fun _ ↦ 1) D') (C'.point D') (C'.point_mem (fun _ ↦ 1) D') s').1.2)
    (hP : LinearMap.range (C.plane (fun _ ↦ 1) D s.1).toLinearMap =
      LinearMap.range (C'.plane (fun _ ↦ 1) D' s'.1).toLinearMap) :
    C.sourceTurn D s = C'.sourceTurn D' s' :=
  PlaneSources.turn_congr (P := C.planeSources) (P' := C'.planeSources) hz hP

end TangleGeneral.Higher.GraphChoice

end
