import Canon.Other.Proofs.Lemmas.Skein.BandModel.Basic

/-!
# A band graph seen in the surface without a point

When no middle line of a band graph passes through a point, its middle lines form the paths of a
graph in the surface without that point.
-/

noncomputable section

open Set

namespace Canon.Skein.BandModel.BandData

variable {F : Type*} (G : BandData F) {r : F}

open Classical in
/-- The squares and bands seen in the surface without `r`; the points sent to `r` go to `c`. -/
@[reducible] def avoiding (c : ({r}ᶜ : Set F)) : BandData ({r}ᶜ : Set F) where
  numVertices := G.numVertices
  numEdges := G.numEdges
  disc v p := if h : G.disc v p = r then c else ⟨G.disc v p, h⟩
  band e p := if h : G.band e p = r then c else ⟨G.band e p, h⟩
  src := G.src
  tgt := G.tgt
  srcSide := G.srcSide
  tgtSide := G.tgtSide
  width := G.width
  length := G.length

/-- A point of a middle line that misses `r` is the same point without `r`. -/
lemma val_avoiding_edgePoint {c : ({r}ᶜ : Set F)} {e : Fin G.numEdges} {t : ℝ}
    (h : G.edgePoint e t ≠ r) : ((G.avoiding c).edgePoint e t : F) = G.edgePoint e t := by
  simp only [edgePoint, avoiding] at h ⊢
  by_cases h₀ : t < 0
  · simp only [if_pos h₀] at h ⊢
    simp [h]
  by_cases h₁ : t ≤ G.length e
  · simp only [if_neg h₀, if_pos h₁] at h ⊢
    simp [h]
  · simp only [if_neg h₀, if_neg h₁] at h ⊢
    simp [h]

/-- A middle point of a square that misses `r` is the same point without `r`. -/
lemma val_avoiding_center {c : ({r}ᶜ : Set F)} {v : Fin G.numVertices} (h : G.center v ≠ r) :
    ((G.avoiding c).center v : F) = G.center v := by
  simp only [center] at h ⊢
  rw [dif_neg h]

end Canon.Skein.BandModel.BandData
