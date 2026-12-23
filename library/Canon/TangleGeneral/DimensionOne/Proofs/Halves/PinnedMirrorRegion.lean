import Canon.TangleGeneral.DimensionOne.Proofs.Halves.PinnedEnds
import Canon.TangleGeneral.Values.Proofs.BirthPath.MirroredUnit

/-!
# The near end of a reading over mirrored old data with a unit

Values on a shape of the boundary of the paths which, on a piece at the near end, are those of the
maps out of the mirrored configuration over old data, are up to homotopy the long box at the near
end with the given values at the far end.

## Main results

* `TangleGeneral.DimensionOne.mirrorRegionUpperRight_fst`, `mirrorRegionLong_fst`: the two boxes.
* `TangleGeneral.DimensionOne.isHomotopic_precomp_mirrorRegionLong`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open Canon (mapSpace IsInjectivelyFibrant)
open CobordismLow.Local (hullBoundary longVertices)
open CobordismGeneral.Generation (cubeBox cubeIndex cubeFaces cubeWith_le)
open CobordismGeneral.Values (mirrorRegion)
open TangleGeneral.Values (mirrorRegionOver mirrorRegionLong mirrorRegionUpperRight fillersMap
  withFarEnd faceBox faceBoxBoundary cubeBox_mirrorLong cubeBox_upperRight upperRightVertices shape
  shapeMap cubeMirrorOld fibreAtBox)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ} {Z : Local.Diagram (j + 2)}
  (o : (mapSpace (shape (cubeMirrorOld j)).toDiagram Z) _⦋0⦌)

/-- The upper right box of the maps out of the mirrored configuration. -/
theorem mirrorRegionUpperRight_fst : mirrorRegionUpperRight o ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ mapSpace.precomp (faceBox (cubeBox j upperRightVertices)
      cubeBox_upperRight.1 ≫ shapeMap (cubeWith_le j mirrorRegion _)) Z := by
  simp [mirrorRegionUpperRight, fibreAtBox, pullback.map, pullback.lift_fst,
    pullback.lift_fst_assoc]

/-- The long box of the maps out of the mirrored configuration. -/
theorem mirrorRegionLong_fst : mirrorRegionLong o ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ mapSpace.precomp (faceBox (cubeBox j longVertices) cubeBox_mirrorLong.1 ≫
      shapeMap (cubeWith_le j mirrorRegion _)) Z := by
  simp [mirrorRegionLong, fibreAtBox, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc]

variable {o} {O B R₁ R K N₀ N : Local.Diagram (j + 2)} {i₀ : O ⟶ B} {bd : O ⟶ R₁} {r₁ : R₁ ⟶ R}
  {cell : B ⟶ R} {eO : O ⟶ (shape (hullBoundary 1 (cubeIndex (j + 2)))).toDiagram}
  {eC : B ⟶ mapSpace.corep (op (cubeIndex (j + 2)))}

/-- **The near end over old data.**  If on a piece `N` of the shape at the near end, local over
its part in the halves, the values `q` agree there with those of the maps out of the mirrored
configuration along `m`, and the cell is the long box, then `q` reads the long box with `c` at
the far end. -/
theorem isHomotopic_precomp_mirrorRegionLong (hZ : IsInjectivelyFibrant Z)
    (sq : IsPushout bd i₀ r₁ cell)
    (w₀ : eO ≫ (shape (hullBoundary 1 (cubeIndex (j + 2)))).ι = i₀ ≫ eC)
    {c : (mapSpace R₁ Z) _⦋0⦌}
    (hc₀ : (mapSpace.precomp eO Z).app _ ((mapSpace.precomp (faceBoxBoundary
      (cubeBox j longVertices) fun G hG ↦ (cubeBox_mirrorLong.2.1 G).2 hG) Z).app _ o) =
        (mapSpace.precomp bd Z).app _ c)
    {n₀ : N₀ ⟶ N} [Mono n₀] (hn₀ : Canon.IsWeakEquivalence (mapSpace.precomp n₀ Z)) (n : N ⟶ K)
    (ν : B ⟶ N) {r : R ⟶ K} (hν : cell ≫ r = ν ≫ n) (ν₀ : O ⟶ N₀) (hν₀ : i₀ ≫ ν = ν₀ ≫ n₀)
    (m : N ⟶ (shape (cubeFaces j mirrorRegion)).toDiagram)
    (hm : ν ≫ m = eC ≫ faceBox (cubeBox j longVertices) cubeBox_mirrorLong.1 ≫
      shapeMap (cubeWith_le j mirrorRegion _))
    (q : mirrorRegionOver o ⟶ mapSpace K Z)
    (hc : q ≫ mapSpace.precomp (r₁ ≫ r) Z = SSet.const c)
    (hq : pullback.fst _ _ ≫ mapSpace.precomp (n₀ ≫ m) Z = q ≫ mapSpace.precomp (n₀ ≫ n) Z) :
    Canon.IsHomotopic (q ≫ mapSpace.precomp r Z)
      (mirrorRegionLong o ≫ fillersMap w₀ hc₀ ≫ withFarEnd sq c) :=
  isHomotopic_precomp_fillersMap hZ sq w₀ hc₀ hn₀ n ν hν ν₀ hν₀ m hm (pullback.fst _ _)
    (mirrorRegionLong_fst o) q hc hq

end TangleGeneral.DimensionOne
