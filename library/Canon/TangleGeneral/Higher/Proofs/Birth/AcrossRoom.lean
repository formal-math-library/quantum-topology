import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossSet
import Canon.TangleGeneral.Higher.Proofs.Birth.FoldSet
import Canon.TangleGeneral.Higher.Proofs.Birth.StarData

/-!
# Room across the axis over a squeezed span

The axis of a member chart is the fold of the member, so new boxes in those of a family give room
to contract across the axis as soon as their span of the axis lies in the fold.  For a family about
a star fold the span at the end of the squeeze does.

## Main results

* `TangleGeneral.Higher.isAcrossRoom_of_foldSet`: room from the fold.
* `TangleGeneral.Higher.FoldStar.mem_foldSet`: the fold of a profile is in that of the family.
* `TangleGeneral.Higher.isAcrossRoom_squeezed`: room in the squeezed boxes.
-/

open Set HigherBord HigherTangle CobordismLow

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K K' : Fin (k + (n + 1)) → ℕ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}

/-- The fold of a profile lies in the fold of the family. -/
theorem FoldStar.mem_foldSet (C : FoldStar σ) {s : ExtSimplex l} {X : ℝ}
    (hX : X ∈ C.toProfile.foldSet s) : X ∈ foldSet σ s := by
  obtain ⟨⟨a, y, t⟩, hy, rfl, rfl, hf⟩ := C.onFold _ X hX
  obtain rfl : a = 0 := Subsingleton.elim _ _
  exact ⟨y, hy, hf, rfl⟩

/-- **Room from the fold**: new boxes in the old ones whose span of the axis lies in the fold. -/
theorem isAcrossRoom_of_foldSet (hn : 1 ≤ n) (hc : HasMemberCharts σ p)
    {J : ∀ i, IntSimplex (K' i) l} (hbox : boxFamily J ⊆ boxFamily σ.I)
    (hspan : ∀ s, ∀ X ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
      X ∈ foldSet σ s) :
    IsAcrossRoom p σ J where
  box := hbox
  exists_chart s := by
    obtain ⟨dom, φ, F, sh, h⟩ := hc s
    exact ⟨dom, φ, F, sh, h, fun X hX ↦ (mem_foldSet_iff hn h).1 (hspan s X hX)⟩

/-- **Room over a part of the squeezed span.** -/
theorem isAcrossRoom_of_squeezed_span (hn : 1 ≤ n) (hc : HasMemberCharts σ p) (C : FoldStar σ)
    {J : ∀ i, IntSimplex (K' i) l} (hbox : boxFamily J ⊆ boxFamily σ.I)
    (hspan : ∀ s, Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s) ⊆
      Icc ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).a 0 s)
        ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).b (Fin.last _) s)) :
    IsAcrossRoom p σ J :=
  isAcrossRoom_of_foldSet hn hc hbox fun s _ hX ↦
    C.mem_foldSet (foldSet_of_mem_squeezed C.toProfile C.isSmooth hn (hspan s hX)).1

/-- **Room in the squeezed boxes.** -/
theorem isAcrossRoom_squeezed (hn : 1 ≤ n) (hc : HasMemberCharts σ p) (C : FoldStar σ) :
    IsAcrossRoom p σ (foldIntervals C.toProfile C.isSmooth fun _ ↦ 1) :=
  isAcrossRoom_of_squeezed_span hn hc C (boxFamily_foldIntervals_subset _ _ _ hn)
    fun _ ↦ Ioo_subset_Icc_self

end TangleGeneral.Higher
