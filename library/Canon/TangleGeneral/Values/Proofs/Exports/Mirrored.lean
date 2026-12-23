import Canon.TangleGeneral.Values.Proofs.CubeRelative
import Canon.TangleGeneral.Values.Proofs.Exports.Births
import Canon.TangleGeneral.Values.Proofs.Mirror.Zigzag

/-!
# The unit components of mirrored pairs over a cube

A minimum with the other sign lies in the mirrored configuration of a pair.  Over a cube, the
mirrored old data which read backwards in the plane of the target carry a unit are the chosen
components: maps extend from them, and two mirrored zigzags put them there.

## Main definitions

* `TangleGeneral.Values.cubeMirrorOld`, `cubeMirrorLong`: the mirrored sets of faces over a cube.
* `TangleGeneral.Values.cubeMirrorClasses`: the mirrored old data with a unit in the plane.

## Main results

* `TangleGeneral.Values.extendsOver_cubeMirror`: mirrored unit data extend over the cube.
* `TangleGeneral.Values.forced_mem_cubeMirrorClasses`: forcing by two mirrored zigzags.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.Local (pairRegion pairOld pairLong pairIndex pairOld_le_long)
open CobordismGeneral.Generation (cubePairIndex cubeFaces cubeRegion cubeWith cubeWith_le
  cubeWith_mono cubeFaces_le_cubeWith)
open CobordismLow.DimensionTwo.DualPart (IsAdjointable)
open CobordismGeneral.Values (mirrorRegion)
open TangleGeneral.Local (classesOver pointClasses)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- The mirrored old data over a cube, with the boundary of the cube. -/
abbrev cubeMirrorOld (j : ℕ) : Faces (cubePairIndex j) :=
  cubeWith j mirrorRegion (reflectFaces 0 pairOld)

/-- The mirrored old data with the long box over a cube, with the boundary of the cube. -/
abbrev cubeMirrorLong (j : ℕ) : Faces (cubePairIndex j) :=
  cubeWith j mirrorRegion (reflectFaces 0 pairLong)

/-- The mirrored old data over a cube are part of those with the long box. -/
theorem cubeMirrorOld_le_long (j : ℕ) : cubeMirrorOld j ≤ cubeMirrorLong j :=
  cubeWith_mono j (reflectFaces_mono 0 pairOld_le_long)

variable {j : ℕ} {Z : Local.Diagram (j + 2)}

/-- **The mirrored old data over the cube with a unit in the plane.** -/
def cubeMirrorClasses (hY : IsPlane (plane j Z)) :
    Set (SSet.π₀ (mapSpace (shape (cubeMirrorOld j)).toDiagram Z)) :=
  SSet.mapπ₀ (cubeReading j (cubeFaces_le_cubeWith j reflectFaces_pairOld_le) Z) ⁻¹'
    mirrorUnitClasses hY

/-- **Mirrored unit data over a cube extend uniquely** to the mirrored configuration. -/
theorem extendsOver_cubeMirror (hf : Canon.IsInjectivelyFibrant Z) (hS : IsNFoldSegal Z)
    (hC : SatisfiesCSS Z (Fin.last (j + 1))) (hY : IsPlane (plane j Z)) :
    Local.ExtendsOver Z
      (classesOver Z (shapeMap (cubeMirrorOld_le_long j)) (cubeMirrorClasses hY))
      (shapeMap (cubeWith_le j mirrorRegion (reflectFaces 0 pairLong))) := by
  refine (extendsOver_cubeWith reflectFaces_pairLong_le
    (T := fun Y hY ↦ classesOver Y (shapeMap (reflectFaces_mono 0 pairOld_le_long))
      (mirrorUnitClasses hY))
    (fun φ hY hY' c hc ↦ ?_) (fun Y hY ↦ extendsOver_mirror_pair hY) j hf hS hC hY).mono
    fun c hc ↦ ?_
  · obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
    rw [Local.mk_mem_classesOver] at hc
    have h := mapπ₀_mem_mirrorUnitClasses φ hY hY' hc
    rw [SSet.mapπ₀_mk] at h ⊢
    rw [Local.mk_mem_classesOver]
    exact h
  · obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
    rw [Local.mk_mem_classesOver, cubeMirrorClasses, Set.mem_preimage, SSet.mapπ₀_mk,
      ← NatTrans.comp_app_apply, ← cubeReading_precomp (reflectFaces_mono 0 pairOld_le_long)
      (cubeMirrorOld_le_long j) (h' := cubeFaces_le_cubeWith j reflectFaces_pairLong_le)] at hc
    rw [Set.mem_preimage, SSet.mapπ₀_mk, Local.mk_mem_classesOver]
    exact hc

/-- A mirrored zigzag with a universal shifted corner has its old data in the chosen components. -/
theorem mem_cubeMirrorClasses_of_cap (hY : IsPlane (plane j Z))
    {y : (mapSpace (shape (cubeFaces j mirrorRegion)).toDiagram Z) _⦋0⦌}
    (h : IsMirroredZigzag
      ((cubeReading j (S := cubeFaces j mirrorRegion) le_rfl Z).app (op ⦋0⦌) y))
    (hcap : IsUniversalCap hY ((mapSpace.precomp shiftedCorner (plane j Z)).app (op ⦋0⦌)
      ((cubeReading j (S := cubeFaces j mirrorRegion) le_rfl Z).app (op ⦋0⦌) y))) :
    SSet.π₀.mk y ∈ classesOver Z
      (shapeMap (cubeWith_le j mirrorRegion (reflectFaces 0 pairOld))) (cubeMirrorClasses hY) := by
  have hu := h.mk_mem_mirrorUnitClasses hcap
  rw [Local.mk_mem_classesOver, cubeMirrorClasses, Set.mem_preimage, SSet.mapπ₀_mk,
    ← NatTrans.comp_app_apply, ← cubeReading_precomp reflectFaces_pairOld_le
      (cubeWith_le j mirrorRegion (reflectFaces 0 pairOld))
      (h' := (le_rfl : cubeFaces j mirrorRegion ≤ cubeFaces j mirrorRegion))]
  exact hu

/-- **Two mirrored zigzags force a mirrored unit over the cube.** -/
theorem forced_mem_cubeMirrorClasses (hY : IsPlane (plane j Z))
    (hadj : ∀ q : levelPoint (NUpleSimplicialSpace.cells 1 (plane j Z)) 1,
      IsAdjointable (NUpleSimplicialSpace.cells 1 (plane j Z)) q)
    {y : (mapSpace (shape (cubeRegion j)).toDiagram Z) _⦋0⦌}
    (h : IsZigzag ((cubeReading j (s := pairRegion) (S := cubeRegion j) le_rfl Z).app _ y))
    {y' : (mapSpace (shape (cubeFaces j mirrorRegion)).toDiagram Z) _⦋0⦌}
    (h' : IsMirroredZigzag
      ((cubeReading j (S := cubeFaces j mirrorRegion) le_rfl Z).app (op ⦋0⦌) y'))
    (e : SSet.π₀.mk ((mapSpace.precomp shiftedCorner (plane j Z)).app (op ⦋0⦌)
          ((cubeReading j (S := cubeFaces j mirrorRegion) le_rfl Z).app (op ⦋0⦌) y')) =
      SSet.π₀.mk (regionCorner
        ((cubeReading j (s := pairRegion) (S := cubeRegion j) le_rfl Z).app _ y))) :
    SSet.π₀.mk y' ∈ classesOver Z
      (shapeMap (cubeWith_le j mirrorRegion (reflectFaces 0 pairOld))) (cubeMirrorClasses hY) :=
  mem_cubeMirrorClasses_of_cap hY h' (forced hY hadj h h' e).2.2

end TangleGeneral.Values

end
