import Canon.TangleGeneral.Assembly.Proofs.StepBottom
import Canon.TangleGeneral.Higher.Proofs.Cap.BoundaryProduct
import Canon.TangleGeneral.Higher.Proofs.Pairs.CutBowl
import Canon.TangleGeneral.Slices.Proofs.StraightenDiagram

/-!
# The caps cut in the middle on the boundary of their corner

On the faces of the boundary of the corner of a pair the bowls with the middle cut miss the
origin, so they have no critical points of the last time, and a face with a point selects only the
upper interval of this time.  So selections keep the middles, which are at height two.

## Main definitions

* `TangleGeneral.Higher.cutCorner`: the caps on the corner, in the first step.
* `TangleGeneral.Higher.regularCut`: their boundary, in the tangles without critical points.

## Main results

* `TangleGeneral.Higher.cut_top_of_mem`: **points only over the upper interval.**
* `TangleGeneral.Higher.keepsMiddles_regularCut`: selections keep the middles.
* `TangleGeneral.Higher.regularCut_corner`: the boundary is that of the caps on the corner.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function HigherBord HigherTangle
open HigherCat hiding cellIndex
open CobordismGeneral.Generation (cubePairIndex cubeFaces cubeFaces_mono lastFace)
open CobordismLow.Local (pairCorner cornerBoundary cornerBoundary_le)
open TangleGeneral.Continuous
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Sub)
open TangleGeneral.Slices (IsRegular spanMiddle regularSub KeepsMiddles)
open TangleGeneral.Values (labelledFace shape shapeMap corepToRepresentable mem_labelledFace_iff
  zero_mem_labelledFace)

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 2)}

/-! ### The faces of the boundary -/

section Faces

variable {j : ℕ} {K : Fin (j + 2) → SimplexCategory} {g : K ⟶ cubePairIndex j}
  (hg : labelledFace g.op ∈ cubeFaces j cornerBoundary)
include hg

/-- A face of the boundary is one of the corner. -/
theorem cut_mem_corner : labelledFace g.op ∈ cubeFaces j pairCorner :=
  cubeFaces_mono j cornerBoundary_le hg

/-- Over both intervals of the time one end of the axis is missed. -/
theorem cut_avoid {i i' : Fin (j + 2)} (hi : (i : ℕ) = j) (hi' : (i' : ℕ) = j + 1)
    {x x' : Fin ((K i).len + 1)} (hx : ((g i).toOrderHom x : ℕ) = 1)
    (hx' : ((g i).toOrderHom x' : ℕ) = 3) {y y' : Fin ((K i').len + 1)}
    (hy : ((g i').toOrderHom y : ℕ) = 0) (hy' : ((g i').toOrderHom y' : ℕ) = 1) : False := by
  have h : ∀ (r : Fin 2) (i : Fin (j + 2)), (i : ℕ) = j + r → ∀ x : Fin ((K i).len + 1),
      ∃ a ∈ (lastFace j (labelledFace g.op)).1 r, (a : ℕ) = ((g i).toOrderHom x : ℕ) :=
    fun r i hr x ↦ DimensionOne.exists_mem_lastFace j _ i r hr _
      ((mem_labelledFace_iff g.op i _).2 ⟨x, rfl⟩)
  obtain ⟨a, ha, ea⟩ := h 0 i (by simpa using hi) x
  obtain ⟨a', ha', ea'⟩ := h 0 i (by simpa using hi) x'
  obtain ⟨b, hb, eb⟩ := h 1 i' (by simpa using hi') y
  obtain ⟨b', hb', eb'⟩ := h 1 i' (by simpa using hi') y'
  refine hg.2 ⟨?_, ?_, ?_⟩
  · rw [CobordismGeneral.Generation.lastFace_snd]
    exact zero_mem_labelledFace g.op
  · exact Finset.insert_subset ((Fin.ext (ea.trans hx) : a = 1) ▸ ha)
      (Finset.singleton_subset_iff.2 ((Fin.ext (ea'.trans hx') : a' = 3) ▸ ha'))
  · exact Finset.insert_subset ((Fin.ext (eb.trans hy) : b = 0) ▸ hb)
      (Finset.singleton_subset_iff.2 ((Fin.ext (eb'.trans hy') : b' = 1) ▸ hb'))

end Faces

section Points

variable {K : Fin (k + (n + 2)) → SimplexCategory} {g : K ⟶ cubePairIndex (k + n)}
  (hg : labelledFace g.op ∈ cubeFaces (k + n) cornerBoundary) {l : ℕ}
include hg

/-- **A box over a face of the boundary misses the origin.** -/
theorem cut_origin_notMem (s : ExtSimplex l) :
    ((0 : Fin (k + (n + 2)) → ℝ), s) ∉
      boxFamily fun i ↦ (cutIntervals (k + n) l i).reindex (g i).toOrderHom := by
  intro h
  have hc := cut_mem_corner hg
  let time : Fin (k + n + 2) := Fin.last (k + n + 1)
  let ax : Fin (k + n + 2) := (Fin.last (k + n)).castSucc
  obtain ⟨ht₀, ht₁⟩ := h time
  obtain ⟨hx₀, hx₁⟩ := h ax
  have ht : (time : ℕ) ≠ k + n := by simp [time]
  have hax : (ax : ℕ) = k + n := rfl
  change (if (time : ℕ) = k + n then _ else 4 * ((((g time).toOrderHom 0) : ℕ) : ℝ) - 3) < 0 at ht₀
  change 0 < (if (time : ℕ) = k + n then _
    else 4 * ((((g time).toOrderHom (Fin.last _)) : ℕ) : ℝ) - 1) at ht₁
  change (if (ax : ℕ) = k + n then cutLo ((g ax).toOrderHom 0) else _) < 0 at hx₀
  change 0 < (if (ax : ℕ) = k + n then cutHi ((g ax).toOrderHom (Fin.last _)) else _) at hx₁
  rw [if_neg ht] at ht₀ ht₁
  rw [if_pos hax] at hx₀ hx₁
  have h₀ : ((g time).toOrderHom 0 : ℕ) = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ((cut_values hc time 0).1 ht) with e | e
    · exact e
    · rw [e] at ht₀
      norm_num at ht₀
  have h₁ : ((g time).toOrderHom (Fin.last _) : ℕ) = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ((cut_values hc time (Fin.last _)).1 ht) with e | e
    · rw [e] at ht₁
      norm_num at ht₁
    · exact e
  have hne : ∀ x, ((g ax).toOrderHom x : ℕ) ≠ 2 := fun x e ↦ by
    have := cut_middle (i' := time) hc hax (by simp [time]) e 0
    omega
  have ha₀ : ((g ax).toOrderHom 0 : ℕ) = 1 := by
    obtain ⟨l₁, l₃⟩ := (cut_values hc ax 0).2 hax
    rcases (show ((g ax).toOrderHom 0 : ℕ) = 1 ∨ ((g ax).toOrderHom 0 : ℕ) = 3 by
      have := hne 0; omega) with e | e
    · exact e
    · rw [e] at hx₀
      norm_num [cutLo] at hx₀
  have ha₁ : ((g ax).toOrderHom (Fin.last _) : ℕ) = 3 := by
    obtain ⟨l₁, l₃⟩ := (cut_values hc ax (Fin.last _)).2 hax
    rcases (show ((g ax).toOrderHom (Fin.last _) : ℕ) = 1 ∨
      ((g ax).toOrderHom (Fin.last _) : ℕ) = 3 by have := hne (Fin.last _); omega) with e | e
    · rw [e] at hx₁
      norm_num [cutHi] at hx₁
    · exact e
  exact cut_avoid (i' := time) hg hax (by simp [time]) ha₀ ha₁ h₀ h₁

/-- **A point of a bowl in such a box lies over the upper interval of the time only.** -/
theorem cut_top_of_mem {X : Fin (k + (n + 1)) → ℝ} {h : ℝ} (hh : h = 4 * ∑ c, X c ^ 2)
    {s : ExtSimplex l}
    (hbox : (Fin.snoc X h, s) ∈
      boxFamily fun i ↦ (cutIntervals (k + n) l i).reindex (g i).toOrderHom)
    (y : Fin ((K (Fin.last (k + n + 1))).len + 1)) :
    ((g (Fin.last (k + n + 1))).toOrderHom y : ℕ) = 1 := by
  have hc := cut_mem_corner hg
  let time : Fin (k + n + 2) := Fin.last (k + n + 1)
  let ax : Fin (k + n + 2) := (Fin.last (k + n)).castSucc
  have ht : (time : ℕ) ≠ k + n := by simp [time]
  have hax : (ax : ℕ) = k + n := rfl
  refine le_antisymm ((cut_values hc time y).1 ht) (Nat.one_le_iff_ne_zero.2 fun hy ↦ ?_)
  have h₀ : ((g time).toOrderHom 0 : ℕ) = 0 :=
    Nat.le_zero.1 ((Fin.le_def.1 ((g time).toOrderHom.monotone (Fin.zero_le y))).trans hy.le)
  obtain ⟨-, ht₁⟩ := hbox time
  obtain ⟨hx₀, hx₁⟩ := hbox ax
  change (Fin.snoc X h : Fin (k + (n + 1) + 1) → ℝ) (Fin.last _) < (if (time : ℕ) = k + n then _
    else 4 * ((((g time).toOrderHom (Fin.last _)) : ℕ) : ℝ) - 1) at ht₁
  change (if (ax : ℕ) = k + n then cutLo ((g ax).toOrderHom 0) else _) <
    (Fin.snoc X h : Fin (k + (n + 1) + 1) → ℝ) (Fin.castSucc (Fin.last (k + n))) at hx₀
  change (Fin.snoc X h : Fin (k + (n + 1) + 1) → ℝ) (Fin.castSucc (Fin.last (k + n))) <
    (if (ax : ℕ) = k + n then cutHi ((g ax).toOrderHom (Fin.last _)) else _) at hx₁
  rw [if_neg ht, Fin.snoc_last] at ht₁
  rw [if_pos hax, Fin.snoc_castSucc] at hx₀ hx₁
  have hX := Finset.single_le_sum (f := fun c ↦ X c ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ (Fin.last (k + n)))
  have h₁ : ((g time).toOrderHom (Fin.last _) : ℕ) = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ((cut_values hc time (Fin.last _)).1 ht) with e | e
    · rw [e] at ht₁
      norm_num at ht₁
      nlinarith
    · exact e
  rw [h₁] at ht₁
  norm_num at ht₁
  have hlt : X (Fin.last (k + n)) ^ 2 < 1 := by linarith
  rw [sq_lt_one_iff_abs_lt_one, abs_lt] at hlt
  have hne : ∀ x, ((g ax).toOrderHom x : ℕ) ≠ 2 := fun x e ↦ by
    have := cut_middle (i' := time) hc hax (by simp [time]) e 0
    omega
  have ha₀ : ((g ax).toOrderHom 0 : ℕ) = 1 := by
    obtain ⟨l₁, l₃⟩ := (cut_values hc ax 0).2 hax
    rcases (show ((g ax).toOrderHom 0 : ℕ) = 1 ∨ ((g ax).toOrderHom 0 : ℕ) = 3 by
      have := hne 0; omega) with e | e
    · exact e
    · rw [e] at hx₀
      norm_num [cutLo] at hx₀
      linarith
  have ha₁ : ((g ax).toOrderHom (Fin.last _) : ℕ) = 3 := by
    obtain ⟨l₁, l₃⟩ := (cut_values hc ax (Fin.last _)).2 hax
    rcases (show ((g ax).toOrderHom (Fin.last _) : ℕ) = 1 ∨
      ((g ax).toOrderHom (Fin.last _) : ℕ) = 3 by have := hne (Fin.last _); omega) with e | e
    · rw [e] at hx₁
      norm_num [cutHi] at hx₁
      linarith
    · exact e
  exact cut_avoid (i' := time) hg hax (by simp [time]) ha₀ ha₁ h₀ h₁

end Points

/-! ### The caps on the corner and their boundary -/

variable {S : SSet.{0}} (ι : S ⟶ (rowFrameSet k (n + 1) p : SSet.{0}))

/-- The caps with the middle cut on the corner, as framed tangles. -/
abbrev cutTang : (shape (cubeFaces (k + n) pairCorner)).toDiagram ⋙ tensorRight S ⟶
    Tang 0 k (n + 1 + 1) :=
  (cutBowlFamily ι).toTang (J := cutIntervals (k + n)) (fun f i ↦ cutIntervals_spatial f i)
    (isPlacedOver_cutBowlFamily ι)

/-- **With any mark they are maps into the first step.** -/
def cutCorner (v : Mark k (n + 1)) :
    (shape (cubeFaces (k + n) pairCorner)).toDiagram ⋙ tensorRight S ⟶
      (markedPart k (n + 1) 1).toDiagram :=
  Sub.lift (cutTang ι ≫ constMark k (n + 1 + 1) v) (markedPart k (n + 1) 1) fun z ↦
    cutBowl_constMark_mem ι v z.2 _

/-- The caps on the boundary of the corner, as framed tangles. -/
abbrev cutBoundaryTang : (shape (cubeFaces (k + n) cornerBoundary)).toDiagram ⋙ tensorRight S ⟶
    Tang 0 k (n + 1 + 1) :=
  Functor.whiskerRight (shapeMap (cubeFaces_mono (k + n) cornerBoundary_le)) (tensorRight S) ≫
    cutTang ι

/-- **The boundary has no critical points of the last time.** -/
def regularCut : (shape (cubeFaces (k + n) cornerBoundary)).toDiagram ⋙ tensorRight S ⟶
    (regularSub 0 k (n + 1)).toDiagram :=
  Sub.lift (cutBoundaryTang ι) (regularSub 0 k (n + 1)) fun {K L} z ↦ by
    let v : Mark k (n + 1) := (0, ⟨1, Matrix.PosDef.one⟩, 0)
    have hm := cutBowl_constMark_mem_zero ι v z.2
      (isPlacedOver_cutBowlFamily ι ⟨z.1.1, cubeFaces_mono (k + n) cornerBoundary_le z.1.2⟩ z.2)
      fun s ↦ cut_origin_notMem (g := z.1.1.unop) z.1.2 s
    rw [markedSub_filtrationCondition_zero_baseMap] at hm
    have e := congrArg (fun χ : Tang 0 k (n + 1 + 1) ⟶ Tang 0 k (n + 1 + 1) ↦ (χ.app K).app L
      (((cutBoundaryTang ι).app K).app L z)) (constMark_forgetMarks k (n + 1 + 1) v)
    exact e ▸ hm

/-- A point of a face of the boundary lies over the upper interval of the time only. -/
theorem regularCut_top {K : (Fin (k + (n + 1 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : (((shape (cubeFaces (k + n) cornerBoundary)).toDiagram ⋙ tensorRight S).obj K).obj L)
    (hM : (((regularCut ι).app K).app L z).1.M.Nonempty)
    (y : Fin ((K.unop (Fin.last (k + n + 1))).len + 1)) :
    ((z.1.1.unop (Fin.last (k + n + 1))).toOrderHom y : ℕ) = 1 := by
  obtain ⟨q, hq⟩ := hM
  obtain ⟨hbox, τ, hτ⟩ := (Sheet.mem_carrier_iff _).1 hq
  refine cut_top_of_mem (K := fun i ↦ K.unop i) (g := z.1.1.unop) z.1.2
    (X := fun c ↦ q.2.1 c.castSucc) (h := q.2.1 (Fin.last _)) (s := q.2.2) ?_ ?_ y
  · rw [hτ]
    refine (Member.sheet_path_last _ _).trans ?_
    simp only [Member.sheet_path_castSucc]
    rfl
  · rw [show (Fin.snoc (fun c : Fin (k + (n + 1)) ↦ q.2.1 c.castSucc) (q.2.1 (Fin.last _)) :
        Fin (k + (n + 1) + 1) → ℝ) = q.2.1 from Fin.snoc_init_self _]
    exact hbox

/-- **Selections keep the middles of the boundary.** -/
theorem keepsMiddles_regularCut :
    KeepsMiddles (r := 0) (e := k) (n := n + 1) (regularCut ι) := by
  intro K K' L a z hM s
  have ht : ∀ y, ((z.1.1.unop (Fin.last (k + n + 1))).toOrderHom y : ℕ) = 1 :=
    regularCut_top ι z hM
  simp only [spanMiddle]
  show ((cutIntervals (k + n) L.unop.len _).a
      ((z.1.1.unop (Fin.last (k + n + 1))).toOrderHom ((a.unop _).toOrderHom 0)) s +
    (cutIntervals (k + n) L.unop.len _).b
      ((z.1.1.unop (Fin.last (k + n + 1))).toOrderHom ((a.unop _).toOrderHom (Fin.last _))) s) / 2 =
    ((cutIntervals (k + n) L.unop.len _).a
      ((z.1.1.unop (Fin.last (k + n + 1))).toOrderHom 0) s +
    (cutIntervals (k + n) L.unop.len _).b
      ((z.1.1.unop (Fin.last (k + n + 1))).toOrderHom (Fin.last _)) s) / 2
  simp only [Fin.ext ((ht _).trans (ht 0).symm)]

/-- **With a mark the boundary is that of the caps on the corner.** -/
theorem regularCut_corner (v : Mark k (n + 1)) :
    Functor.whiskerRight (shapeMap (cubeFaces_mono (k + n) cornerBoundary_le)) (tensorRight S) ≫
        cutCorner ι v =
      regularCut ι ≫ regularToBottom v ≫ Sub.homOfLE (monotone_markedPart (Nat.zero_le 1)) :=
  (cancel_mono (markedPart k (n + 1) 1).ι).1 rfl

end TangleGeneral.Higher

end
