import Canon.CobordismGeneral.Generation.Proofs.Configuration.PairRegular
import Canon.TangleGeneral.Generation.Proofs.CurveFamily
import Canon.TangleGeneral.Values.Proofs.Shape

/-!
# The configuration of a cancelling pair of horizontal points

A curve in `ℝ^(m+2)` which is the graph of the standard cubic over the second last coordinate,
with the other coordinates zero, has two horizontal points. They lie in a configuration with
three steps in the second last direction and two in the last, whose faces are those of the
configuration of a cancelling pair of bordisms: on each the curve misses the intervals of the
directions before the last and moves in the last direction over its intervals. On the old faces
only the lower point is left and over the regular boxes none.

## Main definitions

* `TangleGeneral.Generation.IsGraphPlaced`: the conditions on a graph over given intervals.
* `TangleGeneral.Generation.faceIntervals`, `pairIntervals`: the intervals on the faces.

## Main results

* `TangleGeneral.Generation.isGraphPlaced_pairIntervals`: the cubic is placed.
* `TangleGeneral.Generation.eq_one_of_old`, `deriv_ne_zero_of_regularBox`: the horizontal points
  over the faces.
-/

open CategoryTheory Opposite Simplicial Set HigherBord
open CobordismLow (MovingGrid)
open CobordismLow.Sites (pairProfile)
open CobordismLow.Local (Index Face)
open CobordismGeneral.Generation (cubePairIndex cubeRegion cubeOld pairCubeGrid
  IsRegularBoxFace lastFace faceGrid colour isSome_colour_iff)

noncomputable section

namespace TangleGeneral.Generation

variable {m l : ℕ} {a K : Fin (m + 2) → SimplexCategory}

/-- A map of multi-indices as a map of indices with one label. -/
abbrev labelledMap (g : K ⟶ a) : Index.mk 1 a ⟶ Index.mk 1 K :=
  CobordismLow.Local.vertexIndex 1 g

/-- The face of the configuration that a map of multi-indices spans, with the label. -/
abbrev spannedFace (g : K ⟶ a) : Face 1 a :=
  Values.labelledFace g.op

/-- It has the label. -/
theorem zero_mem_spannedFace (g : K ⟶ a) : (0 : Fin 1) ∈ (spannedFace g).2 :=
  CobordismLow.Local.mem_labels.2 (Fin.succ_ne_zero (0 : Fin 1))

/-- The intervals of a grid as constant families of intervals. -/
def gridIntervals {k : Fin (m + 2) → ℕ} (D : MovingGrid PUnit.{1} k) (l : ℕ) (i : Fin (m + 2)) :
    IntSimplex (k i) l where
  a j _ := D.lo i j PUnit.unit
  b j _ := D.hi i j PUnit.unit
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt j _ := D.lo_lt_hi i j PUnit.unit
  a_mono _ _ h _ := D.monotone_lo i PUnit.unit h
  b_mono _ _ h _ := D.monotone_hi i PUnit.unit h

/-- The intervals of a grid on a face. -/
def faceIntervals (D : MovingGrid PUnit.{1} fun i ↦ (a i).len) (g : K ⟶ a) (l : ℕ) :
    ∀ i, IntSimplex (K i).len l :=
  gridIntervals (faceGrid D (labelledMap g)) l

/-- The intervals of a face of the configuration of a pair. -/
abbrev pairIntervals (g : K ⟶ cubePairIndex m) (l : ℕ) : ∀ i, IntSimplex (K i).len l :=
  faceIntervals (pairCubeGrid PUnit.{1} m) g l

/-- The point with the abscissa and height given and the other coordinates zero lies in the box. -/
abbrev GraphInBox {k : Fin (m + 2) → ℕ} (I : ∀ i, IntSimplex (k i) l) (s : ExtSimplex l)
    (X h : ℝ) : Prop :=
  (∀ i : Fin (m + 2), (i : ℕ) < m →
      (0 : ℝ) ∈ Ioo ((I i).a 0 s) ((I i).b (Fin.last _) s)) ∧
    X ∈ Ioo ((I (Fin.last m).castSucc).a 0 s) ((I (Fin.last m).castSucc).b (Fin.last _) s) ∧
    h ∈ Ioo ((I (Fin.last (m + 1))).a 0 s) ((I (Fin.last (m + 1))).b (Fin.last _) s)

/-- The graph of a height over the second last coordinate, with the other coordinates zero, misses
the intervals of the directions before the last, and is not horizontal over those of the last. -/
structure IsGraphPlaced {k : Fin (m + 2) → ℕ} (I : ∀ i, IntSimplex (k i) l)
    (h : ℝ × ExtSimplex l → ℝ) : Prop where
  /-- Zero lies in no interval of a direction before the last two. -/
  zero_notMem : ∀ (i : Fin (m + 2)), (i : ℕ) < m → ∀ j s,
    (0 : ℝ) ∉ Icc ((I i).a j s) ((I i).b j s)
  /-- The abscissa over the box misses the intervals of the second last direction. -/
  abscissa_notMem : ∀ s X, GraphInBox I s X (h (X, s)) →
    ∀ j, X ∉ Icc ((I (Fin.last m).castSucc).a j s) ((I (Fin.last m).castSucc).b j s)
  /-- The horizontal points over the box miss the intervals of the last direction. -/
  height_notMem : ∀ s X, GraphInBox I s X (h (X, s)) → deriv (fun Y ↦ h (Y, s)) X = 0 →
    ∀ j, h (X, s) ∉ Icc ((I (Fin.last (m + 1))).a j s) ((I (Fin.last (m + 1))).b j s)

/-- A map with the label has a colour. -/
theorem isSome_colour_labelledMap (g : K ⟶ a) :
    (colour (labelledMap g)).isSome :=
  (isSome_colour_iff _).2 (zero_mem_spannedFace g)

/-- **The cubic is placed on the faces of the configuration.** -/
theorem isGraphPlaced_pairIntervals (g : K ⟶ cubePairIndex m)
    (hg : spannedFace g ∈ cubeRegion m) :
    IsGraphPlaced (pairIntervals g l) fun q ↦ pairProfile 0 q.1 where
  zero_notMem i hi j _ :=
    (CobordismGeneral.Generation.isBirthModel_pairCubeGrid 0 (labelledMap g) hg).untimed
      (isSome_colour_labelledMap g) i (by omega) j PUnit.unit
  abscissa_notMem _ _ hX :=
    (CobordismGeneral.Generation.isBirthModel_pairCubeGrid 0 (labelledMap g) hg).first
      (isSome_colour_labelledMap g) PUnit.unit _ hX.2.1 hX.2.2
  height_notMem _ _ hX hd :=
    (CobordismGeneral.Generation.isBirthModel_pairCubeGrid 0 (labelledMap g) hg).last
      (isSome_colour_labelledMap g) PUnit.unit _ hX.2.1 hX.2.2 hd

/-- **On the old faces a horizontal point of the cubic is the lower one.** -/
theorem eq_one_of_old (g : K ⟶ cubePairIndex m) (hg : spannedFace g ∈ cubeOld m)
    (s : ExtSimplex l) {X : ℝ} (hX : GraphInBox (pairIntervals g l) s X (pairProfile 0 X))
    (hd : deriv (pairProfile 0) X = 0) : X = 1 :=
  CobordismGeneral.Generation.eq_one_of_mem_cubeOld (s := PUnit.unit) (labelledMap g) hg
    (zero_mem_spannedFace g) hX.1 hX.2.1 hX.2.2 hd

/-- **Over the regular boxes the cubic is nowhere horizontal.** -/
theorem deriv_ne_zero_of_regularBox (g : K ⟶ cubePairIndex m)
    (hg : IsRegularBoxFace (lastFace m (spannedFace g))) (s : ExtSimplex l) {X : ℝ}
    (hX : GraphInBox (pairIntervals g l) s X (pairProfile 0 X)) :
    deriv (pairProfile 0) X ≠ 0 :=
  CobordismGeneral.Generation.deriv_pairProfile_ne_zero_of_regularBox (s := PUnit.unit)
    (labelledMap g) hg hX.2.1 hX.2.2

end TangleGeneral.Generation
