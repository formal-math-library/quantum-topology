import Canon.TangleGeneral.Values.Proofs.CubeRelative
import Canon.TangleGeneral.Values.Proofs.Exports.Classes
import Canon.TangleGeneral.Values.Proofs.Extension.Pair
import Canon.TangleGeneral.Values.Proofs.Model

/-!
# Cancelling pairs over a cube extend uniquely

In a target complete in its last direction, maps out of the old data of a cancelling pair with the
long box over a cube, whose reading in the plane carries a unit, extend uniquely to the whole
configuration.

## Main results

* `TangleGeneral.Values.extendsOver_cubePair`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismLow.Local (pairIndex pairOld pairLong pairRegion pairOld_le_long pairLong_le)
open CobordismGeneral.Generation (cubePairIndex cubeFaces cubeFaces_mono cubeWith cubeWith_le
  cubeFaces_le_cubeWith cubeOld cubeLong cubeRegion cubeOld_le_long cubeLong_le)
open TangleGeneral.Local (classesOver pointClasses)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- Maps of planes keep long data over old data with a unit. -/
theorem postcomp_mem_classesOver_unitClasses {Y Y' : Local.Diagram 2} (φ : Y ⟶ Y')
    (hY : IsPlane Y) (hY' : IsPlane Y') :
    ∀ c ∈ classesOver Y (shapeMap pairOld_le_long) (unitClasses hY),
      SSet.mapπ₀ (mapSpace.postcomp _ φ) c ∈
        classesOver Y' (shapeMap pairOld_le_long) (unitClasses hY') := by
  intro c hc
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
  rw [Local.mk_mem_classesOver, mk_mem_unitClasses_iff] at hc
  rw [SSet.mapπ₀_mk, Local.mk_mem_classesOver, ← NatTrans.comp_app_apply,
    ← mapSpace_precomp_postcomp,
    NatTrans.comp_app_apply, mk_mem_unitClasses_iff]
  exact hc.postcomp φ hY'

/-- The cube times the long data lie in the long data over the cube. -/
theorem cubeFaces_pairLong_le (j : ℕ) : cubeFaces j pairLong ≤ cubeLong j :=
  cubeFaces_le_cubeWith j pairLong_le

variable {j : ℕ} {Z : Local.Diagram (j + 2)}

/-- Long data with a unit in the old data read long data over units in the plane. -/
theorem classesOver_cubeUnitClasses_subset (hY : IsPlane (plane j Z)) :
    classesOver Z (shapeMap (cubeOld_le_long j)) (cubeUnitClasses hY) ⊆
      SSet.mapπ₀ (cubeReading j (cubeFaces_pairLong_le j) Z) ⁻¹'
        classesOver _ (shapeMap pairOld_le_long) (unitClasses hY) := by
  intro c hc
  have e := cubeReading_precomp (Z := Z) pairOld_le_long (cubeOld_le_long j)
    (cubeFaces_pairOld_le j) (cubeFaces_pairLong_le j)
  have hc' : SSet.mapπ₀ (mapSpace.precomp (shapeMap (cubeOld_le_long j)) Z ≫
      cubeReading j (cubeFaces_pairOld_le j) Z) c ∈ unitClasses hY := by
    rw [SSet.mapπ₀_comp_apply]
    exact hc
  rw [← e, SSet.mapπ₀_comp_apply] at hc'
  exact hc'

/-- **Cancelling pairs over a cube extend uniquely.** -/
theorem extendsOver_cubePair (hf : Canon.IsInjectivelyFibrant Z) (hS : IsNFoldSegal Z)
    (hc : SatisfiesCSS Z (Fin.last (j + 1))) :
    Local.ExtendsOver Z
      (classesOver Z (shapeMap (cubeOld_le_long j)) (cubeUnitClasses (isPlane_plane hf hS hc)))
      (shapeMap (cubeLong_le j)) :=
  (extendsOver_cubeWith pairLong_le (T := fun Y hY ↦
      classesOver Y (shapeMap pairOld_le_long) (unitClasses hY))
    postcomp_mem_classesOver_unitClasses (fun _ hY ↦ extendsOver_pair hY) j hf hS hc _).mono
    (classesOver_cubeUnitClasses_subset _)

end TangleGeneral.Values
