import Canon.Other.Proofs.Lemmas.Skein.Splitting.FingerInvariance
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Twist

/-!
# The finger slice

A finger that crosses the zero line of a band along a cut has the same state sum of classes as one
that stops short of it.

## Main results

* `Canon.SurfaceGluing.classValue_eq_of_fingerSlice`
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Canon.SurfaceGluing

open Skein Splitting

variable {S : MarkedSurface} {G : SurfaceGluing S} {R : Type*} [CommRing R] {u : Rˣ} {ι : Type*}
  {b : ι → LevelBand S.punctured} (hb : Pairwise (Disjoint on fun e => (b e).range))
  (hcuts : ∀ x, (∀ e, x ∉ (b e).strip 0 0) → x ∈ G.offCut)
  (hline : ∀ e, ∀ x ∈ (b e).strip 0 0, x ∉ G.offCut)
  (hedge : ∀ (k : Fin G.numPieces) (x y : (G.piece k).punctured), SameBoundaryEdge x y →
    G.proj k x = G.proj k y → G.proj k x ∉ G.offCut → x = y)

include hb hcuts hline hedge in
/-- **The finger slice**: a finger across a cut has the value of one that stops short of it. -/
theorem classValue_eq_of_fingerSlice (e : ι) (α β : StatedTangle S.punctured) (w ρ : ℝ) (p : ℂ)
    (δ : ℤˣ) (N : ℕ) (τ : Fin N → ℂ) (hwin : IsWindow ρ p τ)
    (hα : IsAdmissible b (fun _ => 0) α.strands) (hβ : IsAdmissible b (fun _ => 0) β.strands)
    (hpair : IsSlicePair (b e) w (straightPart w τ ∪ fingerPart w ρ p δ (-(1 / 2)))
      (straightPart w τ ∪ fingerPart w ρ p δ (1 / 2)) α β) :
    G.classValue u α = G.classValue u β := by
  have hcut : ∀ t, (b e).toFun (0, t) ∉ G.offCut := fun t =>
    hline e _ ⟨(0, t), ⟨⟨le_rfl, le_rfl⟩, trivial⟩, rfl⟩
  have hoff : ∀ q : ℝ × ℝ, q.1 ≠ 0 → (b e).toFun q ∈ G.offCut := fun q hq =>
    toFun_mem_offCut hb hcuts hq
  obtain ⟨B⟩ := exists_bandSides G (b e) hoff hcut
  obtain ⟨βα, hα'⟩ := exists_isPreimage_of_isAdmissible hb hcuts hedge hα
  obtain ⟨ββ, hβ'⟩ := exists_isPreimage_of_isAdmissible hb hcuts hedge hβ
  rw [classValue_eq hα', classValue_eq hβ']
  exact CutWindow.classSum_eq_of_finger B hoff hcut hwin hpair hα' hβ'

end Canon.SurfaceGluing

end
