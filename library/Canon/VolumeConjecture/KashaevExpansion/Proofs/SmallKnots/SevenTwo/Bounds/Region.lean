import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.UpperRate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Saddle

/-!
# The region of the saddle point method for the double twist sum of `7₂`

The sum is continued a little across the facets `t = 0`, `t = s`, `s = n` of its range, where its
real rate exceeds the saddle value: the region is the polytope `1/2 ≤ n ≤ 63/64`,
`-9/64 ≤ n - s, t ≤ 105/128`,
`-23/256 ≤ s - t ≤ 105/128`.  The lattice axes are `e_n`, `e_s`, `e_n - e_t`, with a height
for each, and the contour is the plane through the saddle with the slope `3/4`.

## Main definitions

* `VolumeConjecture.Expansion.SevenTwo.region`: the polytope.
* `VolumeConjecture.Expansion.SevenTwo.axisDir`, `axisHeight`: the axes and their heights.
* `VolumeConjecture.Expansion.SevenTwo.contour`: the imaginary part of the contour.

## Main results

* `VolumeConjecture.Expansion.SevenTwo.upperRate_eq`: the continued rate in coordinates.
-/

noncomputable section

open Set
open scoped Real

namespace VolumeConjecture.Expansion.SevenTwo

/-- The polytope. -/
def region : Set (Fin 3 → ℝ) :=
  {x | x 0 ∈ Icc (1 / 2 : ℝ) (63 / 64) ∧ x 0 - x 1 ∈ Icc (-(9 / 64) : ℝ) (105 / 128) ∧
    x 2 ∈ Icc (-(9 / 64) : ℝ) (105 / 128) ∧ x 1 - x 2 ∈ Icc (-(23 / 256) : ℝ) (105 / 128)}

/-- The axes of the lattice coordinates. -/
def axisDir : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![1, 0, -1]]

/-- The heights along the axes. -/
def axisHeight : Fin 3 → ℝ := ![61 / 256, 3 / 32, 7 / 64]

/-- The imaginary part of the contour: the plane of slope `3/4` through the saddle. -/
def contour (u : ℂ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (fun k => (saddleData.point u k).im) +
    (3 / 4 : ℝ) • (x - fun k => (saddleData.point u k).re)

/-- The real arguments at a point. -/
theorem realArg_eq (x : Fin 3 → ℝ) (j : Fin 4) :
    (sumData.term j).realArg x = ![x 0, x 0 - x 1, x 2, x 1 - x 2] j := by
  fin_cases j <;>
    simp [DilogTerm.realArg, sumData, Fin.sum_univ_three, ← sub_eq_add_neg]

/-- The polytope is compact. -/
theorem isCompact_region : IsCompact region := by
  have hb : IsCompact (Set.univ.pi fun _ : Fin 3 => Icc (-2 : ℝ) 2) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hb.of_isClosed_subset ?_ ?_
  · exact ((isClosed_Icc.preimage (by fun_prop)).inter ((isClosed_Icc.preimage (by fun_prop)).inter
      ((isClosed_Icc.preimage (by fun_prop)).inter (isClosed_Icc.preimage (by fun_prop)))))
  · rintro x ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩, h3, h3'⟩ i -
    fin_cases i <;> constructor <;> simp <;> linarith

/-- A point with all inequalities strict is interior. -/
theorem mem_interior_region {x : Fin 3 → ℝ} (h0 : x 0 ∈ Ioo (1 / 2 : ℝ) (63 / 64))
    (h1 : x 0 - x 1 ∈ Ioo (-(9 / 64) : ℝ) (105 / 128)) (h2 : x 2 ∈ Ioo (-(9 / 64) : ℝ) (105 / 128))
    (h3 : x 1 - x 2 ∈ Ioo (-(23 / 256) : ℝ) (105 / 128)) : x ∈ interior region := by
  refine interior_maximal (s := region) (t := {x : Fin 3 → ℝ | x 0 ∈ Ioo (1 / 2 : ℝ) (63 / 64) ∧
    x 0 - x 1 ∈ Ioo (-(9 / 64) : ℝ) (105 / 128) ∧ x 2 ∈ Ioo (-(9 / 64) : ℝ) (105 / 128) ∧
      x 1 - x 2 ∈ Ioo (-(23 / 256) : ℝ) (105 / 128)})
    (fun y hy => ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2.1,
      Ioo_subset_Icc_self hy.2.2.1, Ioo_subset_Icc_self hy.2.2.2⟩)
    ((isOpen_Ioo.preimage (by fun_prop)).inter ((isOpen_Ioo.preimage (by fun_prop)).inter
      ((isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop)))))
    ⟨h0, h1, h2, h3⟩

/-- On the frontier one of the eight inequalities is an equality. -/
theorem frontier_cases {x : Fin 3 → ℝ} (hx : x ∈ frontier region) :
    x ∈ region ∧ (x 0 = 1 / 2 ∨ x 0 = 63 / 64 ∨ x 0 - x 1 = -(9 / 64) ∨
      x 0 - x 1 = 105 / 128 ∨ x 2 = -(9 / 64) ∨ x 2 = 105 / 128 ∨ x 1 - x 2 = -(23 / 256) ∨
      x 1 - x 2 = 105 / 128) := by
  have hm : x ∈ region := isCompact_region.isClosed.frontier_subset hx
  refine ⟨hm, ?_⟩
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩, h3, h3'⟩ := hm
  exact hx.2 (mem_interior_region ⟨h0.lt_of_ne' hne.1, h0'.lt_of_ne hne.2.1⟩
    ⟨h1.lt_of_ne' hne.2.2.1, h1'.lt_of_ne hne.2.2.2.1⟩
    ⟨h2.lt_of_ne' hne.2.2.2.2.1, h2'.lt_of_ne hne.2.2.2.2.2.1⟩
    ⟨h3.lt_of_ne' hne.2.2.2.2.2.2.1, h3'.lt_of_ne hne.2.2.2.2.2.2.2⟩)

/-- The continued rate in coordinates. -/
theorem upperRate_eq (x y : Fin 3 → ℝ) :
    sumData.upperRate (complexPoint x y) =
      -3 * termHeight (x 0) (y 0) + termHeight (x 0 - x 1) (y 0 - y 1) +
        termHeight (x 2) (y 2) + termHeight (x 1 - x 2) (y 1 - y 2) +
      π * ((x 0 - x 1 - 1 / 2) * (y 0 - y 1) + (x 2 - 1 / 2) * y 2 +
          (x 1 - x 2 - 1 / 2) * (y 1 - y 2) - 3 * (x 0 - 1 / 2) * y 0) -
        2 * π * (2 * x 1 * y 1 + 2 * x 2 * y 2 - y 0 - y 1 - y 2) := by
  have hre : (fun i => (complexPoint x y i).re) = x := funext fun i => by
    simp [complexPoint_apply]
  have him : (fun i => (complexPoint x y i).im) = y := funext fun i => by
    simp [complexPoint_apply]
  rw [DilogData.upperRate, hre, him, DilogData.slope]
  show -(∑ j : Fin 4, _) + (-(∑ j : Fin 4, _) - _) = _
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp [DilogTerm.arg, DilogTerm.realArg, DilogTerm.dir, sumData, Fin.sum_univ_three,
    complexPoint_apply, ← sub_eq_add_neg]
  ring

end VolumeConjecture.Expansion.SevenTwo

end
