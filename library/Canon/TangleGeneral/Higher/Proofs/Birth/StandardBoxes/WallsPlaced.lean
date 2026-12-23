import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.FrameWalls
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.OutStage

/-!
# Straight starts are placed while their walls move out

The members of a straight start are between walls and the numbers are far for its straight move,
so its graphs at the time zero are placed over the intervals on the way to the walls, in particular
over the given ones.

## Main results

* `TangleGeneral.Higher.StraightStarts.isPlanePlaced_wallsAt_start`: **they are placed on the
  way.**
* `TangleGeneral.Higher.StraightStarts.isPlanePlaced_intervals`: at the given intervals.
-/

open CategoryTheory Opposite Matrix Set HigherBord

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.StraightStarts

variable {k n i : ℕ} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {X : SSet.{0}} {ι : Type}
  [Fintype ι] {a₀ : ι}
  {R : ∀ {L}, (SimplexData.self X).Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  (T : StraightStarts (SimplexData.self X) d a₀ R) (g f : NaturalFunction X) {ax : Fin (k + n)}
  (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n) {p : Fin (n + 1)} (hp : (p : ℕ) = i)
  {K : Fin (k + (n + 1)) → ℕ}
  {σ : ∀ {L}, X.obj L → PBordSimplex 0 (n + 1) (k + (n + 1)) K L.unop.len}
  {ζ : ∀ {L}, X.obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ}
  (hT : ∀ {L} (z : X.obj L), IsStraightStart p ax (σ z) (T.intervals z) (ζ z) (T.frame z))
include hT

/-- **The graphs at the start are placed** over the intervals on the way to the walls. -/
theorem isPlanePlaced_wallsAt_start {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : X.obj L) :
    IsPlanePlaced (T.frame z).centre (T.frame z).plane ((T.frame z).timedHeight ax fun _ ↦ 0)
      (T.wallsAt g f hax hn hp w z) := by
  obtain ⟨-, -, -, hs, -⟩ := (hT z).spec (T.isStraightFrame z) hax hn (T.reads z) hp
  obtain ⟨hN, hC, hfar⟩ := T.number_spec g hax hn hp f z
  exact (T.isStraightFrame z).isPlanePlaced_wallsOut hN (T.radius_spec g z).1
    (fun s ↦ (hfar s).2.1) (fun s ↦ (hfar s).2.2.1) w hn hp hax a₀ (T.reads z) (T.continuous z)
    hC hs
    (fun t ↦ (T.start_spec g f hax hn hp hT z rfl (T.isStraightFrame z) (T.reads z) t).1)
    fun t ↦ (T.start_spec g f hax hn hp hT z rfl (T.isStraightFrame z) (T.reads z) t).2

include g f hax hn hp in
/-- **They are placed over the given intervals.** -/
theorem isPlanePlaced_intervals {L : SimplexCategoryᵒᵖ} (z : X.obj L) :
    IsPlanePlaced (T.frame z).centre (T.frame z).plane ((T.frame z).timedHeight ax fun _ ↦ 0)
      (T.intervals z) :=
  T.wallsAt_zero g f hax hn hp z ▸ T.isPlanePlaced_wallsAt_start g f hax hn hp hT (fun _ ↦ 0) z

end TangleGeneral.Higher.StraightStarts

end
