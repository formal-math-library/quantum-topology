import Canon.HigherCat.ExtendedSingular
import Canon.TangleGeneral.Generation.Proofs.Classes.Filtration
import Canon.TangleGeneral.Generation.Proofs.Pair.AlignedMember
import Canon.TangleGeneral.Generation.Proofs.Pair.Mirrored

/-!
# The two configurations of a cancelling pair at aligned turns

Over the aligned turns the standard cubics of a chirality give marked curves on the faces of a
configuration on which their graphs are placed. The configuration of a pair is that of the first
chirality, the mirrored one that of the second. Over the regular boxes of the former the curves
have no horizontal point.

## Main definitions

* `TangleGeneral.Generation.alignedSet`: the simplicial set of aligned turns.
* `TangleGeneral.Generation.configuration`: the marked curves on a configuration.
* `TangleGeneral.Generation.pairConfiguration`, `mirrorConfiguration`: the two configurations.

## Main results

* `TangleGeneral.Generation.pairConfiguration_regularBox`: the regular boxes.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial HigherBord HigherTangle HigherCat
open CobordismLow (MovingGrid)
open CobordismLow.Sites (pairProfile)
open CobordismGeneral.Generation (cubePairIndex cubeRegion cubeOld cubeOld_le_long cubeLong_le
  cubeFaces pairCubeGrid IsRegularBoxFace lastFace)
open CobordismGeneral.Values (mirrorRegion)
open TangleGeneral.Local (Sub)

noncomputable section

namespace TangleGeneral.Generation

variable (m : ℕ)

/-- The simplicial set of aligned turns: continuous families over extended simplices. -/
abbrev alignedSet : SSet.{0} :=
  ContinuousMap.yonedaPresheaf extSimplexTop (AlignedTurn m)

/-- The old faces of the configuration are among its faces. -/
theorem cubeOld_le_region : cubeOld m ≤ cubeRegion m :=
  (cubeOld_le_long m).trans (cubeLong_le m)

variable {m} {a : Fin (m + 2) → SimplexCategory} (D : MovingGrid PUnit.{1} fun i ↦ (a i).len)
  (R : Values.Faces a) (c : Bool)

/-- The standard cubic of a chirality is placed on the faces of a configuration. -/
def IsConfiguration : Prop :=
  ∀ {K : Fin (m + 2) → SimplexCategory} (g : K ⟶ a), spannedFace g ∈ R → ∀ l,
    IsGraphPlaced (faceIntervals D g l) fun q ↦ pairProfile 0 (chirality c * q.1)

variable {D R c} (hD : IsConfiguration D R c) {K : Fin (m + 2) → SimplexCategory} {l : ℕ}

/-- The cubics on a face of a configuration. -/
def configurationSimplex (g : K ⟶ a) (hg : spannedFace g ∈ R)
    (B : C(ExtSimplex l, AlignedTurn m)) : MarkedSimplex (fun i ↦ (K i).len) l :=
  markedCubic B c (fun _ ↦ 0) contDiff_const (fun _ ↦ ⟨le_rfl, zero_le_one⟩) (hD g hg l)
    fun _ _ ↦ rfl

/-- **The cubics on a configuration, as marked curves.** -/
def configuration :
    (Values.shape R).toDiagram ⋙ tensorRight (alignedSet m) ⟶ Marked (m + 1) where
  app K :=
    { app := fun L ↦ ↾fun z ↦ configurationSimplex hD z.1.1.unop z.1.2 z.2
      naturality := fun L L' φ ↦ by
        ext ⟨⟨x, hx⟩, B⟩
        exact (markedCubic_spatial B c _ _ _ (hD x.unop hx _) (fun _ _ ↦ rfl)
          φ.unop.toOrderHom _ (fun _ ↦ rfl) _ contDiff_const (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
          (fun _ ↦ rfl) (hD x.unop hx _) fun _ _ ↦ rfl).symm }
  naturality K K' b := by
    ext L ⟨⟨x, hx⟩, B⟩
    exact (markedCubic_reindex B c _ _ _ (hD x.unop hx _) (fun _ _ ↦ rfl)
      (fun i ↦ (b.unop i).toOrderHom)
      (hD _ (R.lower (Values.labelledFace_comp_le x b) hx) _) fun _ _ ↦ rfl).symm

variable (m)

/-- The cubic is placed on the configuration of a pair. -/
theorem isConfiguration_pair : IsConfiguration (pairCubeGrid PUnit.{1} m) (cubeRegion m) true :=
  fun g hg l ↦ by simpa [chirality] using isGraphPlaced_pairIntervals (l := l) g hg

/-- The cubic read backwards is placed on the mirrored configuration. -/
theorem isConfiguration_mirror : IsConfiguration (mirrorGrid m) (cubeFaces m mirrorRegion) false :=
  fun g hg l ↦ by simpa [chirality] using isGraphPlaced_mirrorGrid (l := l) g hg

/-- **The configuration of a pair at aligned turns, as marked curves.** -/
abbrev pairConfiguration :
    (Values.shape (cubeRegion m)).toDiagram ⋙ tensorRight (alignedSet m) ⟶ Marked (m + 1) :=
  configuration (isConfiguration_pair m)

/-- **The mirrored configuration at aligned turns, as marked curves.** -/
abbrev mirrorConfiguration :
    (Values.shape (cubeFaces m mirrorRegion)).toDiagram ⋙ tensorRight (alignedSet m) ⟶
      Marked (m + 1) :=
  configuration (isConfiguration_mirror m)

/-- Over the regular boxes the configuration is regular. -/
theorem pairConfiguration_regularBox {K : (Fin (m + 2) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ}
    (z : (((Values.shape (cubeRegion m)).toDiagram ⋙ tensorRight (alignedSet m)).obj K).obj L)
    (hz : IsRegularBoxFace (lastFace m (Values.labelledFace z.1.1))) :
    (regularCurves (m + 1)).Mem (((pairConfiguration m).app K).app L z) :=
  hasPoints_markedCubic z.2 true _ contDiff_const _ (isConfiguration_pair m z.1.1.unop z.1.2 _)
    (fun _ _ ↦ rfl) _ fun s X hX hd _ _ _ _ _ _ ↦ by
      simp only [chirality, ↓reduceIte, one_mul] at hX hd
      exact deriv_ne_zero_of_regularBox _ hz s hX hd

end TangleGeneral.Generation
