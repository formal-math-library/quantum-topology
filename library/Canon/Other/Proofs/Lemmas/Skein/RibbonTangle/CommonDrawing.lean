import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningBranches
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.CutCongr
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.CollaredPicture

/-!
# One drawing for graphs that agree in a cube

Collared graphs that show the same in the closed cube are isotopic to graphs that show there one
drawing of a sliced diagram with nothing on the top and that are unchanged off the open cube.

## Main results

* `Canon.Skein.RibbonTangle.exists_common_drawing`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : ManifoldOrientation I M} {φ : Space → M}

/-- The picture of a boxed tangle lies in the closed cube. -/
lemma IsBoxed.points_subset_closedBox {G : Tangle κ Coupon} {δ : ℝ} (hG : IsBoxed G δ) :
    (RibbonPicture.ofGraph G).points ⊆ closedBox := by
  rintro z (⟨_, ⟨e, t, ht, r, -, rfl⟩, rfl⟩ | hz)
  · intro j
    obtain ⟨h0, h1, h1', h2⟩ := hG.curve_mem e ht
    fin_cases j
    exacts [h0.le, abs_le.2 ⟨h1, h1'⟩, h2.le]
  · obtain ⟨_, ⟨c, rfl⟩, p, rfl⟩ := mem_iUnion₂.1 hz
    exact modelBox_subset_closedBox (hG.coupon_mem c p.1 p.2).1

/-- Collared graphs with one picture in the closed cube are isotopic to graphs that show there the
image of one drawing with nothing on the top and are unchanged off the open cube. The drawing has
no coupons if the graphs have none in the cube. -/
theorem exists_common_drawing {ι : Type*} [Nonempty ι]
    {T : ι → ClosedEmbeddedRibbonGraph κ Coupon I M} {δ : ℝ} (hφ : IsPositiveEmbedding o φ)
    (hT : ∀ i, IsCollared φ (T i) δ)
    (h : ∀ i j, (RibbonPicture.ofGraph (T i).1).restrict (φ '' closedBox) =
      (RibbonPicture.ofGraph (T j).1).restrict (φ '' closedBox)) :
    ∃ (G : Tangle κ Coupon) (δ' : ℝ) (s : List (TangleEnd κ))
      (d : SlicedTangle κ Coupon s []),
      IsBoxed G δ' ∧ IsDrawing (RibbonPicture.ofGraph G) d ∧
      HasEnds (RibbonPicture.ofGraph G) (levelSet G (-1)) s ∧
      ((∀ i, ((RibbonPicture.ofGraph (T i).1).restrict (φ '' closedBox)).coupons = ∅) →
        (RibbonPicture.ofGraph G).coupons = ∅) ∧
      ∀ i, ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon I M, (T i).IsIsotopic T' ∧
        (RibbonPicture.ofGraph T'.1).restrict (φ '' closedBox) =
          (RibbonPicture.ofGraph G).map φ ∧
        ∀ U : Set M, Disjoint U (φ '' modelBox) →
          (RibbonPicture.ofGraph T'.1).restrict U = (RibbonPicture.ofGraph (T i).1).restrict U := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨G₀, δ₀, hbox, hcut⟩ := (hT i₀).exists_isCutOut hφ
  obtain ⟨G, δ', s, d, hrel, hG, hd, hs⟩ :=
    hbox.exists_drawing_of_top_empty (hcut.levelSet_one_eq_empty (hT i₀) hbox)
  refine ⟨G, δ', s, d, hG, hd, hs, fun hQ => ?_, fun i => ?_⟩
  · have h₀ := hQ i₀
    rw [hcut.restrict_closedBox_eq hφ (hT i₀) hbox] at h₀
    have hn : G.numCoupons = 0 := by
      rw [← hrel.numCoupons_eq]
      rcases Nat.eq_zero_or_pos G₀.numCoupons with h' | h'
      · exact h'
      · exact absurd (image_eq_empty.1 h₀) (range_nonempty_iff_nonempty.2 ⟨⟨0, h'⟩⟩).ne_empty
    refine range_eq_empty_iff.2 ?_
    rw [hn]
    infer_instance
  · have hc := hcut.of_restrict_eq hφ (hT i₀) (hT i) hbox (h i i₀)
    obtain ⟨T', hT', -, heq⟩ := hc.exists_glued hrel
    refine ⟨T', hT', ?_, fun U hU => ?_⟩
    · rw [heq, hc.union_eq_closed hφ (hT i) hbox hG hrel, RibbonPicture.restrict_union,
        RibbonPicture.restrict_eq_empty ((hT i).disjoint_points hc),
        (RibbonPicture.union_empty _).2, RibbonPicture.restrict_eq_self]
      rw [RibbonPicture.points_map]
      exact image_mono hG.points_subset_closedBox
    · rw [heq, RibbonPicture.restrict_union,
        RibbonPicture.restrict_restrict _ (U := (φ '' modelBox)ᶜ)
          fun z hz => hU.notMem_of_mem_left hz,
        RibbonPicture.restrict_eq_empty (P := RibbonPicture.map φ _) ?_,
        (RibbonPicture.union_empty _).1]
      rw [RibbonPicture.points_map]
      refine hU.symm.mono_left (image_mono ?_)
      rintro z (hz | hz)
      · rw [restrict_ribbonSet] at hz
        exact hz.2
      · obtain ⟨_, ⟨⟨c, rfl⟩, -⟩, p, rfl⟩ := mem_iUnion₂.1 hz
        exact (hG.coupon_mem c p.1 p.2).1

end Canon.Skein.RibbonTangle

end
