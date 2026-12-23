import Canon.Other.Proofs.Lemmas.Skein.Splitting.Exchange
import Canon.Other.Proofs.Lemmas.Skein.Splitting.FingerSlice

/-!
# State sums of classes are invariant on the elementary slices

At bands with the cuts as zero lines the state sum of classes is the same on two tangles that
differ by an exchange, a twist or a finger at a cut.

## Main results

* `Canon.SurfaceGluing.isSliceInvariant_classValue`
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Canon.SurfaceGluing

open Skein Splitting

variable {S : MarkedSurface} {G : SurfaceGluing S} {R : Type*} [CommRing R] {u : Rˣ} {ι : Type*}
  {b : ι → LevelBand S.punctured}

/-- **Slice invariance**: the state sum of classes takes the same value on the members of each
elementary slice pair at bands with the cuts as zero lines. -/
theorem isSliceInvariant_classValue (hb : Pairwise (Disjoint on fun e => (b e).range))
    (hcuts : ∀ x, (∀ e, x ∉ (b e).strip 0 0) → x ∈ G.offCut)
    (hline : ∀ e, ∀ x ∈ (b e).strip 0 0, x ∉ G.offCut)
    (hedge : ∀ (k : Fin G.numPieces) (x y : (G.piece k).punctured), SameBoundaryEdge x y →
      G.proj k x = G.proj k y → G.proj k x ∉ G.offCut → x = y) :
    IsSliceInvariant b (G.classValue u :
      StatedTangle S.punctured →
        PiTensorProduct R fun k => StatedSkeinAlgebra (G.piece k).puncturedOrientation u) := by
  refine ⟨fun e α β w ρ p ε N τ hwin hα hβ hpair => ?_,
    classValue_eq_of_twistSlice hb hcuts hline hedge,
    classValue_eq_of_fingerSlice hb hcuts hline hedge⟩
  have hcut : ∀ t, (b e).toFun (0, t) ∉ G.offCut := fun t =>
    hline e _ ⟨(0, t), ⟨⟨le_rfl, le_rfl⟩, trivial⟩, rfl⟩
  have hoff : ∀ q : ℝ × ℝ, q.1 ≠ 0 → (b e).toFun q ∈ G.offCut := fun q hq =>
    toFun_mem_offCut hb hcuts hq
  obtain ⟨B⟩ := exists_bandSides G (b e) hoff hcut
  obtain ⟨βα, hα'⟩ := exists_isPreimage_of_isAdmissible hb hcuts hedge hα
  obtain ⟨ββ, hβ'⟩ := exists_isPreimage_of_isAdmissible hb hcuts hedge hβ
  rw [classValue_eq hα', classValue_eq hβ']
  exact CutWindow.classSum_eq_of_exchange B hoff hcut hwin hpair hα' hβ'

end Canon.SurfaceGluing

end
