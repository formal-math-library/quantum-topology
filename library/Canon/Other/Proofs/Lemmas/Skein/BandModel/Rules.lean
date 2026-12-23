import Canon.Other.Proofs.Lemmas.Skein.BandModel.Realisation
import Canon.Other.Proofs.Lemmas.Skein.BandModel.TurnJoin

/-!
# The rules of a band graph

The skeins of the chord diagrams of a band graph obey the rules of the chord calculus.
-/

noncomputable section

open Canon.ChordCalculus
open scoped ContDiff Manifold

namespace Canon.Skein.BandModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  (o : ManifoldOrientation I F) (R : Type*) [CommRing R] (A : Rˣ) {G : BandData F}

/-- Equal elements are unit multiples of one another. -/
lemma unitMultiple_of_eq {K : Type*} [AddCommGroup K] [Module R K] {x y : K} (h : x = y) :
    UnitMultiple R x y :=
  ⟨1, by rw [Units.val_one, one_smul, h]⟩

/-- The rules of the chord calculus for the skeins of the diagrams of a band graph. -/
def IsBandGraph.rules (hE : Module.finrank ℝ E = 2) (hG : IsBandGraph o G)
    (hskein : ∀ pre a c b d post, IsState G.sideDisc (pre ++ (a, c) :: (b, d) :: post) →
      Cross G.sidePos (a, c) (b, d) → ∃ u v u' v' : Rˣ,
      diagramSkein o R A G (pre ++ (a, c) :: (b, d) :: post) =
          (u : R) • diagramSkein o R A G (pre ++ (a, b) :: (c, d) :: post) +
          (v : R) • diagramSkein o R A G (pre ++ (a, d) :: (c, b) :: post) ∧
        diagramSkein o R A G (pre ++ (b, d) :: (a, c) :: post) =
          (u' : R) • diagramSkein o R A G (pre ++ (a, b) :: (c, d) :: post) +
          (v' : R) • diagramSkein o R A G (pre ++ (a, d) :: (c, b) :: post)) :
    ChordCalculus.Rules (Fin G.numEdges) R (SkeinAlgebra o R A) where
  pos := G.sidePos
  pos_injective := hG.sidePos_injective
  disc := G.sideDisc
  disc_mono _ _ := G.sideDisc_mono
  val := diagramSkein o R A G
  val_nil := diagramSkein_nil o R A hG
  val_flip pre a b post h := unitMultiple_of_eq R (diagramSkein_flip o R A hG pre a b post h)
  val_comm _ _ _ _ h hxy := unitMultiple_of_eq R (diagramSkein_swap o R A hG h hxy)
  val_skein := hskein
  val_turn _ _ _ hl hab hinner hcl := exists_diagramSkein_turn R A hE hG hl hab hinner hcl
  val_append _ _ hl hm hlm := unitMultiple_of_eq R (diagramSkein_append o R A hG hl hm hlm)
  val_relabel _ f hl hf := unitMultiple_of_eq R (diagramSkein_relabel o R A hG hl f hf)

end Canon.Skein.BandModel
