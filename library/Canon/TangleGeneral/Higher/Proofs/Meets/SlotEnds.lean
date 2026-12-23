import Canon.TangleGeneral.Higher.Proofs.Meets.MeetZoom
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.SlotSaddles
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.StagedLabel
import Canon.TangleGeneral.Smoothing.Proofs.SmoothMargins

/-!
# Ends of straightening the saddles of a slot in a meet

The factors and scales of the ends of straightening a saddle graph are open conditions, convex
and met, and pull back with the graph.  So over natural saddle graphs choosing them smoothly is a
weak equivalence, after which the graphs have paths of straightening in a meet, naturally.

## Main definitions

* `TangleGeneral.Higher.SlotSaddles.comap`: saddle graphs over simplices mapped to these.
* `TangleGeneral.Higher.SlotSaddles.endMargins`: the factors and scales.
* `TangleGeneral.Higher.SlotSaddles.withEnds`: the graphs of the simplices with them.
* `TangleGeneral.Higher.endFactor`, `TangleGeneral.Higher.endScale`: what is chosen.

## Main results

* `TangleGeneral.Higher.SlotSaddles.isWeakEquivalence_endMargins_proj`: choosing changes nothing.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart baseMap)
open TangleGeneral.Continuous
open TangleGeneral.Generation (OffBoundary)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {G G₀ : MarkCondition k (n + 1) V} {h₀ : IsGoodOffHorizontal π G₀}
  {hle : ∀ {U e v}, G₀.Good U e v → G.Good U e v} {j : ℕ}
  {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {t : OffBoundary (HigherCat.cellIndex (k + (n + 1)) (k + (n + 1))) J}
  {Y : SSet.{0}} {q : Y ⟶ morseSlot h₀ hle j t} (S : SlotSaddles q)

namespace SlotSaddles

/-- Saddle graphs over simplices mapped to simplices with saddle graphs. -/
def comap {Y' : SSet.{0}} (f : Y' ⟶ Y) : SlotSaddles (f ≫ q) where
  near L y := S.near (f.app L y)
  isOpen_near L y := S.isOpen_near (f.app L y)
  near_map _ _ g y :=
    (congrArg (fun x ↦ S.near x) (NatTrans.naturality_apply f g y)).trans (S.near_map g _)
  centre_mem L y s := S.centre_mem (f.app L y) s
  graph L y := S.graph (f.app L y)
  radius L y := S.radius (f.app L y)
  isLift L y := S.isLift (f.app L y)
  centre_eq L y := S.centre_eq (f.app L y)
  graph_map _ _ g y :=
    (congrArg (fun x ↦ S.graph x) (NatTrans.naturality_apply f g y)).trans (S.graph_map g _)
  radius_map _ _ g y :=
    (congrArg (fun x ↦ S.radius x) (NatTrans.naturality_apply f g y)).trans (S.radius_map g _)

variable (hj : j ≤ n)

/-- **The factors and scales of the ends** of straightening the graphs in a meet. -/
def endMargins : SmoothMargins Y (ℝ × ℝ) where
  Allows _ y s p := (S.graph y).IsMeetEnd s p
  map_iff _ _ f y s p := by
    rw [S.graph_map]
    exact (S.graph y).isMeetEnd_spatial_iff f.unop.toOrderHom s p
  isOpen _ y := (S.graph y).isOpen_setOf_isMeetEnd hj
  convex _ y s := (S.graph y).convex_setOf_isMeetEnd s
  exists_allows _ y s := (S.graph y).exists_isMeetEnd hj s

/-- **Choosing the ends is a weak equivalence.** -/
theorem isWeakEquivalence_endMargins_proj :
    Canon.IsWeakEquivalence (S.endMargins hj).proj :=
  (S.endMargins hj).isWeakEquivalence_proj

/-- **The saddle graphs of the simplices with chosen ends.** -/
abbrev withEnds : SlotSaddles ((S.endMargins hj).proj ≫ q) :=
  S.comap (S.endMargins hj).proj

end SlotSaddles

variable {S} {hj : j ≤ n} {L : SimplexCategoryᵒᵖ} (u : (S.endMargins hj).marked.obj L)

/-- The chosen factor. -/
abbrev endFactor : ExtSimplex L.unop.len → ℝ :=
  fun s ↦ (u.1.2 s).1

/-- The chosen scale. -/
abbrev endScale : ExtSimplex L.unop.len → ℝ :=
  fun s ↦ (u.1.2 s).2

/-- The factor moves smoothly. -/
theorem isSmooth_endFactor : ExtSimplex.IsSmooth (endFactor u) := by
  obtain ⟨G, hG, hG'⟩ := u.2.1
  exact ⟨fun y ↦ (G y).1, hG.fst, fun s ↦ congrArg Prod.fst (hG' s)⟩

/-- So does the scale. -/
theorem isSmooth_endScale : ExtSimplex.IsSmooth (endScale u) := by
  obtain ⟨G, hG, hG'⟩ := u.2.1
  exact ⟨fun y ↦ (G y).2, hG.snd, fun s ↦ congrArg Prod.snd (hG' s)⟩

/-- They are an end at the graph. -/
theorem isMeetEnd_endFactor (s : ExtSimplex L.unop.len) :
    ((S.withEnds hj).graph u).IsMeetEnd s (endFactor u s, endScale u s) :=
  u.2.2 s

end TangleGeneral.Higher

end
