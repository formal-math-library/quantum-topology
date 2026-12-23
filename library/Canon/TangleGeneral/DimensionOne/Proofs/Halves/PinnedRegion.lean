import Canon.TangleGeneral.DimensionOne.Proofs.Halves.PinnedEnds

/-!
# The near end of a reading over old data with a unit

Values on a shape of the boundary of the paths which, on a piece at the near end, are those of the
maps out of the configuration over old data, are up to homotopy the long box at the near end with
the given values at the far end.

## Main results

* `TangleGeneral.DimensionOne.regionUpperLeft_fst`, `regionLong_fst`: the two boxes.
* `TangleGeneral.DimensionOne.isHomotopic_precomp_regionLong`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open Canon (mapSpace IsInjectivelyFibrant)
open CobordismLow.Local (hullBoundary longVertices upperLeftVertices)
open CobordismGeneral.Generation (cubeBox cubeIndex cubeOld cubeOld_le cubeCell_le cubeOld_le_long
  cubeLong_le)
open TangleGeneral.Values (regionOver regionLong regionUpperLeft fillersMap withFarEnd faceBox
  faceBoxBoundary cubeBox_long cubeBox_upperLeft shape shapeMap fibreAtBox)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ} {Z : Local.Diagram (j + 2)} (o : (mapSpace (shape (cubeOld j)).toDiagram Z) _⦋0⦌)

/-- The upper left box of the maps out of the configuration. -/
theorem regionUpperLeft_fst : regionUpperLeft o ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ mapSpace.precomp (faceBox (cubeBox j upperLeftVertices) cubeBox_upperLeft.1 ≫
      shapeMap (cubeCell_le j)) Z := by
  simp [regionUpperLeft, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc]

/-- The long box of the maps out of the configuration. -/
theorem regionLong_fst : regionLong o ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ mapSpace.precomp (faceBox (cubeBox j longVertices) cubeBox_long.1 ≫
      shapeMap (cubeLong_le j)) Z := by
  simp [regionLong, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc]

variable {o} {O B R₁ R K N₀ N : Local.Diagram (j + 2)} {i₀ : O ⟶ B} {bd : O ⟶ R₁} {r₁ : R₁ ⟶ R}
  {cell : B ⟶ R} {eO : O ⟶ (shape (hullBoundary 1 (cubeIndex (j + 2)))).toDiagram}
  {eC : B ⟶ mapSpace.corep (op (cubeIndex (j + 2)))}

/-- **The near end over old data.**  If on a piece `N` of the shape at the near end, local over
its part in the halves, the values `q` agree there with those of the maps out of the configuration
along `m`, and the cell is the long box, then `q` reads the long box with `c` at the far end. -/
theorem isHomotopic_precomp_regionLong (hZ : IsInjectivelyFibrant Z) (sq : IsPushout bd i₀ r₁ cell)
    (w₀ : eO ≫ (shape (hullBoundary 1 (cubeIndex (j + 2)))).ι = i₀ ≫ eC)
    {c : (mapSpace R₁ Z) _⦋0⦌}
    (hc₀ : (mapSpace.precomp eO Z).app _ ((mapSpace.precomp (faceBoxBoundary
      (cubeBox j longVertices) fun G hG ↦ (cubeBox_long.2.1 G).2 hG) Z).app _ o) =
        (mapSpace.precomp bd Z).app _ c)
    {n₀ : N₀ ⟶ N} [Mono n₀] (hn₀ : Canon.IsWeakEquivalence (mapSpace.precomp n₀ Z)) (n : N ⟶ K)
    (ν : B ⟶ N) {r : R ⟶ K} (hν : cell ≫ r = ν ≫ n) (ν₀ : O ⟶ N₀) (hν₀ : i₀ ≫ ν = ν₀ ≫ n₀)
    (m : N ⟶ (shape (CobordismGeneral.Generation.cubeRegion j)).toDiagram)
    (hm : ν ≫ m = eC ≫ faceBox (cubeBox j longVertices) cubeBox_long.1 ≫ shapeMap (cubeLong_le j))
    (q : regionOver o ⟶ mapSpace K Z)
    (hc : q ≫ mapSpace.precomp (r₁ ≫ r) Z = SSet.const c)
    (hq : pullback.fst _ _ ≫ mapSpace.precomp (n₀ ≫ m) Z = q ≫ mapSpace.precomp (n₀ ≫ n) Z) :
    Canon.IsHomotopic (q ≫ mapSpace.precomp r Z)
      (regionLong o ≫ fillersMap w₀ hc₀ ≫ withFarEnd sq c) :=
  isHomotopic_precomp_fillersMap hZ sq w₀ hc₀ hn₀ n ν hν ν₀ hν₀ m hm (pullback.fst _ _)
    (regionLong_fst o) q hc hq

end TangleGeneral.DimensionOne
