import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.Strands
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Column
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Regular

/-!
# Straight windows along the shadow of a tangle

A window is a chart of the surface whose second axis runs along the shadow of a tangle, with the
heights of the tangle along it. Disjoint windows in which the tangle is vertically framed, and
which meet its shadow nowhere else, are where its framing can be turned and kinks can be put.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The points of a tangle are those of its strands. -/
lemma Tangle.mem_image_iff_strands (T : Tangle F) {y : F × ℝ} :
    y ∈ T.image ↔ ∃ c, ∃ t ∈ times c, (T.strands c t).proj = y := by
  rw [Tangle.mem_image_iff_componentImage]
  constructor
  · rintro ⟨i | i, h⟩
    · obtain ⟨t, rfl⟩ := h
      exact ⟨.inl i, t, trivial, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := h
      exact ⟨.inr i, t, ht, rfl⟩
  · rintro ⟨i | i, t, ht, rfl⟩
    exacts [⟨.inl i, t, rfl⟩, ⟨.inr i, t, ht, rfl⟩]

/-- The shadow of the tangle on the surface is immersed, up to the ends of the arcs. -/
structure Tangle.HasImmersedShadow (T : Tangle F) : Prop where
  loop : ∀ i t, curveVelocity (𝓡∂ 2) (fun u => (T.loop i u).proj.1) t ≠ 0
  arc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, shadowVelocity (fun u => (T.arc i u).proj.1) t ≠ 0

/-- The point of the thickening with the window coordinates `p`: the chart gives the shadow, the
heights `h` along the second axis and the scale `δ` give the height. -/
def windowMap (χ : EuclideanSpace ℝ (Fin 2) → F) (h : ℝ → ℝ) (δ : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : F × ℝ :=
  (χ (planePoint p), h (p 1) + δ * p 2)

/-- Windows of half length `δ` on a tangle around the times `time`: in each the tangle runs along
the middle axis with the vertical framing of length `δ`, and the shadow has no other point over
its square; the squares are disjoint. -/
structure IsWindowSystem (T : Tangle F) {N : ℕ}
    (comp : Fin N → Fin T.numLoops ⊕ Fin T.numArcs) (time : Fin N → ℝ)
    (χ : Fin N → EuclideanSpace ℝ (Fin 2) → F) (h : Fin N → ℝ → ℝ) (δ : ℝ) : Prop where
  pos : 0 < δ
  lt : δ < 1 / 4
  time_mem : ∀ a, time a ∈ Ioo δ (1 - δ)
  chart : ∀ a, IsPlaneChartMap (χ a)
  smooth : ∀ a, ContDiff ℝ ∞ (h a)
  height_mem : ∀ a p, p ∈ modelBox → (windowMap (χ a) (h a) δ p).2 ∈ Ioo (0 : ℝ) 1
  point_eq : ∀ a σ, |σ| ≤ 1 →
    T.compPath (comp a) (time a + δ * σ) = vertPoint (χ a !₂[0, σ]) (h a σ) δ
  only : ∀ a k, ∀ t ∈ times k, (T.compPath k t).proj.1 ∈ χ a '' (planePoint '' modelBox) →
    k = comp a ∧ ∃ m : ℤ, |t - time a - m| < δ
  disjoint : ∀ a b, a ≠ b →
    Disjoint (χ a '' (planePoint '' modelBox)) (χ b '' (planePoint '' modelBox))

end Canon.Skein

end
