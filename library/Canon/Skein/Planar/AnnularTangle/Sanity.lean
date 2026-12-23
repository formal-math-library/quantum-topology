import Canon.Skein.Planar.AnnularTangle
import Canon.Models.TwoHoleDisc
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open Set Metric TwoHoleDisc

noncomputable section

universe u

namespace PlanarAlgebra.AnnularTangleTests

open PlanarAlgebra

/-- The identity of the plane preserves orientation.
See more: V. F. R. Jones, Planar algebras, I, §0, pdf p. 2.
Catalogue: qt-def-annular-j-k-tangle. -/
theorem isOrientedDiffeo_refl : IsOrientedDiffeo (Homeomorph.refl ℂ) := by
  refine ⟨contDiff_id, contDiff_id, fun z => ?_⟩
  have h : fderiv ℝ (⇑(Homeomorph.refl ℂ)) z = ContinuousLinearMap.id ℝ ℂ := fderiv_id
  rw [h, ContinuousLinearMap.coe_id, LinearMap.det_id]
  exact zero_lt_one

/-- An affine chart `z ↦ c + r z` (`r > 0`) preserves orientation.
See more: V. F. R. Jones, Planar algebras, I, §0, pdf p. 2.
Catalogue: qt-def-annular-j-k-tangle. -/
theorem isOrientedDiffeo_affChart (c : ℂ) (r : ℝ) (hr : 0 < r) :
    IsOrientedDiffeo (affChart c r hr) := by
  refine ⟨contDiff_const.add (contDiff_id.const_smul r),
    (contDiff_id.sub contDiff_const).const_smul r⁻¹, fun z => ?_⟩
  have h : HasFDerivAt (affChart c r hr) (r • ContinuousLinearMap.id ℝ ℂ) z :=
    ((hasFDerivAt_id z).const_smul r).const_add c
  rw [h.fderiv, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
    LinearMap.det_smul, LinearMap.det_id, Complex.finrank_real_complex]
  positivity

/-- The curve system with no curves.
See more: V. F. R. Jones, Planar algebras, I, §0, pdf p. 2.
Catalogue: qt-def-annular-j-k-tangle. -/
def emptyCurves : CurveSystem where
  m := 0
  l := 0
  curve := fun s => by rcases s with a | a <;> exact a.elim0
  smooth := fun s => by rcases s with a | a <;> exact a.elim0
  regular := fun s => by rcases s with a | a <;> exact a.elim0
  injOn_arc := fun a => a.elim0
  periodic := fun c => c.elim0
  injOn_loop := fun c => c.elim0
  disjoint := fun s => by rcases s with a | a <;> exact a.elim0

/-- The curve system with no curves has empty support.
See more: V. F. R. Jones, Planar algebras, I, §0, pdf p. 2.
Catalogue: qt-def-annular-j-k-tangle. -/
theorem emptyCurves_support : emptyCurves.support = ∅ := by
  ext z
  simp only [CurveSystem.support, mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
  intro s
  rcases s with a | a <;> exact a.elim0

/-- The radius `¼` of both internal discs of the examples is positive.
See more: V. F. R. Jones, Planar algebras, I, Definition 1.11, pdf pp. 16-17.
Catalogue: qt-def-annular-j-k-tangle. -/
theorem quarter_pos : (0 : ℝ) < 1 / 4 := by norm_num

/-- The string-free diagram with two `0`-discs, `closedBall (i/2) (1/4)` (`D₁`) and
`closedBall (-i/2) (1/4)` (`D₂`), and no marks.
See more: V. F. R. Jones, Planar algebras, I, Definition 1.11, pdf pp. 16-17.
Catalogue: qt-def-annular-j-k-tangle. -/
def boxDiagram : PlanarDiagram where
  n := 2
  chart := ![Homeomorph.refl ℂ, affChart (Complex.I / 2) (1 / 4) quarter_pos,
    affChart (-Complex.I / 2) (1 / 4) quarter_pos]
  chart_diffeo := fun i => by
    fin_cases i
    exacts [isOrientedDiffeo_refl, isOrientedDiffeo_affChart _ _ quarter_pos,
      isOrientedDiffeo_affChart _ _ quarter_pos]
  chart_zero := rfl
  inside := fun i => by
    fin_cases i
    · show affChart (Complex.I / 2) (1 / 4) quarter_pos '' _ ⊆ _
      rw [affChart_image_closedBall]; exact closedBall_subset_unitBall (by simp; norm_num)
    · show affChart (-Complex.I / 2) (1 / 4) quarter_pos '' _ ⊆ _
      rw [affChart_image_closedBall]; exact closedBall_subset_unitBall (by simp; norm_num)
  disjoint := fun i j hij => by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · show Disjoint (affChart (Complex.I / 2) (1 / 4) quarter_pos '' _)
        (affChart (-Complex.I / 2) (1 / 4) quarter_pos '' _)
      rw [affChart_image_closedBall, affChart_image_closedBall]
      exact disjoint_closedBall_I_half le_rfl le_rfl
    · show Disjoint (affChart (-Complex.I / 2) (1 / 4) quarter_pos '' _)
        (affChart (Complex.I / 2) (1 / 4) quarter_pos '' _)
      rw [affChart_image_closedBall, affChart_image_closedBall]
      exact (disjoint_closedBall_I_half le_rfl le_rfl).symm
    · exact absurd rfl hij
  colour := fun _ => 0
  marks := fun _ => ∅
  card_marks := fun _ => by simp
  marks_sub := fun _ => by simp
  curves := emptyCurves
  interior := by rw [emptyCurves_support]; simp
  transversal := fun x => x.1.elim0
  ends := ⟨fun x => x.1.elim0, fun x => x.1.elim0, fun p ⟨i, hi⟩ => by simp at hi⟩

/-- The regions of `boxDiagram`: the open unit disc less the two closed discs.
See more: V. F. R. Jones, Planar algebras, I, Definition 1.11, pdf pp. 16-17.
Catalogue: qt-def-annular-j-k-tangle. -/
theorem boxDiagram_complement :
    boxDiagram.complement =
      ball 0 1 \ (closedBall (Complex.I / 2) (1 / 4) ∪ closedBall (-Complex.I / 2) (1 / 4)) := by
  show ball 0 1 \ (emptyCurves.support ∪ _) = _
  rw [emptyCurves_support, empty_union]
  congr 1
  ext z
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · left
      change z ∈ affChart (Complex.I / 2) (1 / 4) quarter_pos '' _ at hi
      rwa [affChart_image_closedBall] at hi
    · right
      change z ∈ affChart (-Complex.I / 2) (1 / 4) quarter_pos '' _ at hi
      rwa [affChart_image_closedBall] at hi
  · rintro (h | h)
    · exact ⟨(0 : Fin 2), show z ∈ affChart (Complex.I / 2) (1 / 4) quarter_pos ''
        closedBall 0 1 by rwa [affChart_image_closedBall]⟩
    · exact ⟨(1 : Fin 2), show z ∈ affChart (-Complex.I / 2) (1 / 4) quarter_pos ''
        closedBall 0 1 by rwa [affChart_image_closedBall]⟩

/-- The regions of `boxDiagram` form one preconnected set.
See more: V. F. R. Jones, Planar algebras, I, Definition 1.11, pdf pp. 16-17.
Catalogue: qt-def-annular-j-k-tangle. -/
theorem isPreconnected_boxDiagram_complement : IsPreconnected boxDiagram.complement := by
  rw [boxDiagram_complement]
  exact isPreconnected_ball_diff_two (by norm_num) le_rfl (by norm_num) le_rfl

/-- `boxDiagram` shaded `b`: no black region (`b = false`) or the whole complement black
(`b = true`). Its one region meets no other, so either shading alternates; every colour is `0`,
so there is no starred interval.
See more: V. F. R. Jones, Planar algebras, I, Definition 1.11, pdf pp. 16-17.
Catalogue: qt-def-annular-j-k-tangle. -/
def boxTangle (b : Bool) : PlanarTangle where
  diagram := boxDiagram
  black := if b then boxDiagram.complement else ∅
  black_sub := by cases b <;> simp
  black_union := by
    cases b
    · intro x hx; simp at hx
    · intro x _; exact connectedComponentIn_subset _ _
  alternate := by
    intro x hx y hy hne
    rw [isPreconnected_boxDiagram_complement.connectedComponentIn hx,
      isPreconnected_boxDiagram_complement.connectedComponentIn hy] at hne
    exact absurd rfl hne
  star := fun _ => ∅
  star_zero := fun _ _ => rfl
  star_spec := fun _ h => (h rfl).elim

/-- The white tangle `boxTangle false`, labelled on `L c = Unit`: `D₁` unlabelled (`none`), the box
`D₂` labelled `Q` (`some ()`).
See more: V. F. R. Jones, Planar algebras, I, Definition 1.11, pdf p. 17.
Catalogue: qt-def-annular-j-k-tangle. -/
def labelledBoxTangle : LabelledPlanarTangle fun c => Option ((fun _ => Unit) c) :=
  ⟨boxTangle false, fun i => if (i : ℕ) = 0 then none else some ()⟩

/-- The same tangle with the inner disc `D₁` labelled as well.
See more: V. F. R. Jones, Planar algebras, I, Definition 1.11, pdf p. 17.
Catalogue: qt-def-annular-j-k-tangle. -/
def overLabelledBoxTangle : LabelledPlanarTangle fun c => Option ((fun _ => Unit) c) :=
  ⟨boxTangle false, fun _ => some ()⟩

/-- The white shading is not black next to `∂D₀`.
See more: V. F. R. Jones, Planar algebras, I, Definition 1.11, pdf pp. 16-17.
Catalogue: qt-def-annular-j-k-tangle. -/
theorem not_isBlackAt_zero_white : ¬(boxTangle false).IsBlackAt 0 := by
  rintro ⟨r, hr, hs⟩
  have ht0 : 0 ≤ (max r 0 + 1) / 2 := by linarith [le_max_right r 0]
  have hn : ‖(((max r 0 + 1) / 2 : ℝ) : ℂ)‖ = (max r 0 + 1) / 2 := Complex.norm_of_nonneg ht0
  have hmax : max r 0 < 1 := max_lt hr zero_lt_one
  have := hs ⟨by rw [hn]; linarith [le_max_left r 0], by rw [hn]; linarith⟩
  simp [boxTangle] at this

/-- The white shading is not black around `D₁`.
See more: V. F. R. Jones, Planar algebras, I, Definition 1.11, pdf pp. 16-17.
Catalogue: qt-def-annular-j-k-tangle. -/
theorem not_isBlackAt_one_white : ¬(boxTangle false).IsBlackAt 1 := by
  intro h
  rw [PlanarTangle.IsBlackAt, if_neg (by decide)] at h
  obtain ⟨r, hr, hs⟩ := h
  have hn : ‖(((1 + r) / 2 : ℝ) : ℂ)‖ = (1 + r) / 2 := Complex.norm_of_nonneg (by linarith)
  have := hs ⟨(((1 + r) / 2 : ℝ) : ℂ), ⟨by rw [hn]; linarith, by rw [hn]; linarith⟩, rfl⟩
  simp [boxTangle] at this

/-- Test in earnest (Definition 1.11 and the Warning, p. 17: an annular tangle may hold a box).
The white string-free tangle with the hole `D₁` and one box `D₂` is an annular `0`–`0` tangle:
the whiteness at both circles of colour `0` is proved from the geometry. A reading with exactly
one internal disc (`PlanarTangle.IsAnnular`) refuses it: see `isAnnularTangle_not_isAnnular`.
See more: V. F. R. Jones, Planar algebras, I, Definition 1.11, pdf pp. 16-17.
Catalogue: qt-def-annular-j-k-tangle. -/
theorem boxTangle_isAnnularTangle : (boxTangle false).IsAnnularTangle 0 0 :=
  ⟨by decide, rfl, rfl, fun _ => not_isBlackAt_zero_white, fun _ => not_isBlackAt_one_white⟩

/-- Tie to `PlanarTangle.IsAnnular`: a tangle with `IsAnnularTangle 0 0`
that `PlanarTangle.IsAnnular` refuses, since it holds a box besides the hole (two internal
discs).
See more: V. F. R. Jones, Planar algebras, I, Definition 1.11, pdf pp. 16-17.
Catalogue: qt-def-annular-j-k-tangle. -/
theorem isAnnularTangle_not_isAnnular :
    ∃ T : PlanarTangle, T.IsAnnularTangle 0 0 ∧ ¬T.IsAnnular ∧ T.diagram.n = 2 :=
  ⟨boxTangle false, boxTangle_isAnnularTangle, by
    show ¬(2 = 1); decide, rfl⟩

/-- Near-miss refused: the same diagram shaded black is no annular `0`–`0` tangle, the region next
to `∂D₀` (outer colour `0`) being black, where the print asks positive orientation near
`(−½, −½)`. A reading that drops the whiteness at colour `0` would let it in.
See more: V. F. R. Jones, Planar algebras, I, Definition 1.11, pdf pp. 16-17.
Catalogue: qt-def-annular-j-k-tangle. -/
theorem not_boxTangle_black_isAnnularTangle : ¬(boxTangle true).IsAnnularTangle 0 0 := by
  rintro ⟨-, -, -, h0, -⟩
  refine h0 rfl ⟨7 / 8, by norm_num, fun z hz => ?_⟩
  show z ∈ (if true = true then boxDiagram.complement else ∅)
  rw [if_pos rfl, boxDiagram_complement]
  obtain ⟨h1, h2⟩ := hz
  refine ⟨mem_ball_zero_iff.2 h2, ?_⟩
  rintro (h | h)
  · have := norm_le_norm_add_norm_sub' z (Complex.I / 2)
    rw [mem_closedBall, dist_eq_norm] at h
    have : ‖Complex.I / 2‖ = 1 / 2 := by simp
    linarith [norm_sub_rev z (Complex.I / 2)]
  · have := norm_le_norm_add_norm_sub' z (-Complex.I / 2)
    rw [mem_closedBall, dist_eq_norm] at h
    have : ‖-Complex.I / 2‖ = 1 / 2 := by simp
    linarith [norm_sub_rev z (-Complex.I / 2)]

/-- Test in earnest of the labelled form: the white tangle with `D₁` unlabelled and the box
labelled `Q` is a labelled annular `0`–`0` tangle.
See more: V. F. R. Jones, Planar algebras, I, Definition 1.11, pdf p. 17.
Catalogue: qt-def-annular-j-k-tangle. -/
theorem labelledBoxTangle_isAnnularTangle :
    LabelledPlanarTangle.IsAnnularTangle 0 0 labelledBoxTangle := by
  refine ⟨boxTangle_isAnnularTangle, fun i => ?_⟩
  show (if (i : ℕ) = 0 then none else some ()) = none ↔ (i : ℕ) = 0
  by_cases h : (i : ℕ) = 0 <;> simp [h]

/-- Near-miss refused: labelling the hole `D₁` as a box is refused.
See more: V. F. R. Jones, Planar algebras, I, Definition 1.11, pdf p. 17.
Catalogue: qt-def-annular-j-k-tangle. -/
theorem not_overLabelledBoxTangle_isAnnularTangle :
    ¬LabelledPlanarTangle.IsAnnularTangle 0 0 overLabelledBoxTangle := by
  rintro ⟨-, h⟩
  have := (h ⟨0, by decide⟩).2 rfl
  exact Option.some_ne_none _ this

/-- The count of boundary marks (p. 16), read on `∂D₁` and `∂D₀`: an annular `(j, k)`-tangle has
`2 * j` marks on the inner disc `D₁` and `2 * k` marks on the outer disc `D₀`.
See more: V. F. R. Jones, Planar algebras, I, Definition 1.11, p. 16.
Catalogue: qt-def-annular-j-k-tangle. -/
theorem IsAnnularTangle.card_marks {T : PlanarTangle} {j k : ℕ} (h : T.IsAnnularTangle j k) :
    (T.diagram.marks 1).card = 2 * j ∧ (T.diagram.marks 0).card = 2 * k := by
  obtain ⟨-, h0, h1, -⟩ := h
  exact ⟨by rw [T.diagram.card_marks, h1], by rw [T.diagram.card_marks, h0]⟩

/-- Tie to `PlanarTangle.IsAnnular`: on a tangle with exactly one internal
disc, being an annular `j`–`k` tangle is having colours `k` outside and `j` inside and the
whiteness at a circle of colour `0`.
See more: V. F. R. Jones, Planar algebras, I, Definition 1.11, pdf pp. 16-17.
Catalogue: qt-def-annular-j-k-tangle. -/
theorem isAnnularTangle_iff_of_isAnnular {T : PlanarTangle} (hT : T.IsAnnular) (j k : ℕ) :
    T.IsAnnularTangle j k ↔ T.diagram.colour 0 = k ∧ T.diagram.colour 1 = j ∧
      (k = 0 → ¬T.IsBlackAt 0) ∧ (j = 0 → ¬T.IsBlackAt 1) := by
  have h1 : 1 ≤ T.diagram.n := by rw [hT]
  exact ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩

/-- Tie to the classes `A_{j,k}(L)`: a labelled tangle represents a class of
`AnnularClasses L j k` exactly when it is a labelled annular `j`–`k` tangle.
See more: V. F. R. Jones, Planar algebras, I, Definition 1.11, pdf p. 17.
Catalogue: qt-def-annular-j-k-tangle. -/
theorem isAnnularTangle_iff_exists_rep {L : ℕ → Type u} {j k : ℕ}
    (A : LabelledPlanarTangle fun c => Option (L c)) :
    LabelledPlanarTangle.IsAnnularTangle j k A ↔ ∃ a : AnnularClasses L j k, a.Rep A := by
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
    exact ⟨Quot.mk _ ⟨A, h1, h2, h3, h4, h5, h6⟩, ⟨h1, h2, h3, h4, h5, h6⟩, rfl⟩
  · rintro ⟨-, ⟨h1, h2, h3, h4, h5, h6⟩, -⟩
    exact ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩

/-- The labelled white tangle holding the box `Q` is a class of `A_{0,0}(L)`.
See more: V. F. R. Jones, Planar algebras, I, Definition 1.11, pdf p. 17.
Catalogue: qt-def-annular-j-k-tangle. -/
theorem exists_rep_labelledBoxTangle :
    ∃ a : AnnularClasses (fun _ => Unit) 0 0, a.Rep labelledBoxTangle :=
  (isAnnularTangle_iff_exists_rep labelledBoxTangle).1 labelledBoxTangle_isAnnularTangle

end PlanarAlgebra.AnnularTangleTests
