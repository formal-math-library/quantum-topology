import Canon.Lemmas.Links2.RibbonSlices.Diagrams
import Canon.Lemmas.Links2.RibbonSlices.Drawings
import Canon.Published2.RibbonSlices.Slice

/-!
# Tests for slices of ribbon graphs

* Real examples: the drawings of a crossing, an inverse crossing, a minimum, a maximum and a coupon
  are elementary; with parallel strands on both sides they are slices.
* A composite is cut into the slices of its factors; for instance a minimum, a crossing and a
  maximum form a closed curve with one double point.
* Failing examples: a crossing is not the one with the other strand in front, a minimum has just one
  direction, and a coupon is neither upside down nor reflected.
* The rows in which the planes that bound a slice cut the graph; neighbouring slices fit together.
-/

namespace Published2.RibbonSlices.SliceTests

open CategoryTheory MonoidalCategory RibbonGraphB Set

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### Elementary pieces -/

/-- Real example. In the drawing of a crossing the strand that starts on the left is in front. -/
theorem isPiece_crossing (x y : C × Bool) :
    IsPiece (RibbonDiagramB.crossing (FreeMonoidalCategory.of x)
      (FreeMonoidalCategory.of y)).figure 0 1 (Piece.crossing x y true) :=
  isPiece_figure_crossing x y

/-- Real example. In the drawing of an inverse crossing the strand that starts on the left is
behind. -/
theorem isPiece_crossingInv (x y : C × Bool) :
    IsPiece (RibbonDiagramB.crossingInv (FreeMonoidalCategory.of x)
      (FreeMonoidalCategory.of y)).figure 0 1 (Piece.crossing y x false) :=
  isPiece_figure_crossingInv x y

/-- Failing example. The drawing of a crossing is not the crossing with the other strand in
front. -/
theorem not_isPiece_crossing_false (x y : C × Bool) :
    ¬ IsPiece (RibbonDiagramB.crossing (FreeMonoidalCategory.of x)
      (FreeMonoidalCategory.of y)).figure 0 1 (Piece.crossing x y false) := by
  rintro ⟨-, c, d, h1, h2, h3, hl, hm, rfl, -, z, hz, z', hz', ha, hy, hx, hs, -⟩
  have hzc := (ha z hz).2 (Or.inl rfl)
  have hzc' := (ha z' hz').2 (Or.inr rfl)
  have hc : c = 1 / 2 := by
    rcases lt_trichotomy c (1 / 2) with h | h | h
    · have := ((isRowAt_cross_below x y (1 / 2) 0 ⟨h1.le, h⟩).eq_of_snd_eq hz hz' hzc hzc' hy).1
      rw [this] at hx
      exact absurd hx (lt_irrefl _)
    · exact h
    · have := ((isRowAt_cross_above x y (1 / 2) 0 ⟨h, h3.le⟩).eq_of_snd_eq hz hz' hzc hzc' hy).1
      rw [this] at hx
      exact absurd hx (lt_irrefl _)
  subst hc
  have hz : z ∈ (crossFigure x y (1 / 2) 0).1 := hz
  have hz' : z' ∈ (crossFigure x y (1 / 2) 0).1 := hz'
  simp only [Bool.false_eq_true, if_false] at hx
  rcases of_mem_cross_half hz hzc with h | h <;> rcases of_mem_cross_half hz' hzc' with h' | h' <;>
    rw [h.1, h'.1] at hx
  · exact lt_irrefl _ hx
  · norm_num at hx
  · exact lt_asymm hs (h.2.1.trans h'.2.1)
  · exact lt_irrefl _ hx

/-- Real example. The drawing of a minimum that is directed upwards on its left side. -/
theorem isPiece_cup (V : C) : IsPiece (RibbonDiagramB.cup V).figure 0 1 (Piece.cup V true) :=
  isPiece_figure_cup V

/-- Real example. The drawing of a maximum that is directed upwards on its right side. -/
theorem isPiece_cap (V : C) : IsPiece (RibbonDiagramB.cap V).figure 0 1 (Piece.cap V false) :=
  isPiece_figure_cap V

/-- An upward strand and a downward strand of the same colour start together from a minimum. -/
theorem exists_isPiece_cup (V : C) : ∃ p : Piece C [] [(V, true), (V, false)],
    IsPiece (RibbonDiagramB.cup V).figure 0 1 p :=
  ⟨_, isPiece_figure_cup V⟩

/-- Failing example. A minimum that is directed upwards on its left side is not directed upwards on
its right side. -/
theorem not_isPiece_cup_false (V : C) :
    ¬ IsPiece (RibbonDiagramB.cup V).figure 0 1 (Piece.cup V false) := by
  rintro ⟨-, c, d, -, -, h, -, hm, -⟩
  obtain ⟨-, c', d', -, -, h', -, hm', -⟩ := isPiece_figure_cup V
  simpa using (hm 1 ⟨h, le_rfl⟩).unique (hm' 1 ⟨h', le_rfl⟩)

/-- Real example. The drawing of a coupon between two rows is the coupon coloured by the same
morphism, read between the two rows bracketed to the right. -/
theorem exists_isPiece_coupon {X Y : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) :
    ∃ g : tensorList ((RibbonDiagramB.ends X).map RibbonDiagramB.signedObj) ⟶
        tensorList ((RibbonDiagramB.ends Y).map RibbonDiagramB.signedObj),
      Arrow.mk g = Arrow.mk ((RibbonDiagramB.rowIso X).hom ≫ f ≫ (RibbonDiagramB.rowIso Y).inv) ∧
        IsPiece (RibbonDiagramB.coupon X Y f).figure 0 1 (Piece.coupon g) := by
  obtain ⟨g, hg⟩ : ∃ g : tensorList ((RibbonDiagramB.ends X).map RibbonDiagramB.signedObj) ⟶
      tensorList ((RibbonDiagramB.ends Y).map RibbonDiagramB.signedObj), Arrow.mk g =
        Arrow.mk ((RibbonDiagramB.rowIso X).hom ≫ f ≫ (RibbonDiagramB.rowIso Y).inv) := by
    rw [← endObjs_eq, ← endObjs_eq]
    exact ⟨_, rfl⟩
  exact ⟨g, hg, isPiece_figure_coupon f g hg⟩

/-- A single coupon without strands: the image of the square under `κ`. -/
def bare (κ : unitSquare → ℝ × ℝ × ℝ) {X Y : C} (f : X ⟶ Y) : Figure C :=
  (∅, {(κ, Arrow.mk f)})

/-- The endomorphisms of the empty row. -/
abbrev emptyRow (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] : C :=
  tensorList (([] : List (C × Bool)).map RibbonDiagramB.signedObj)

/-- Real example. A coupon without strands, with its bottom base below and its sides from left to
right. -/
theorem isPiece_bare (f : emptyRow C ⟶ emptyRow C) :
    IsPiece (bare (fun q => (0, q.1.1, 1 / 4 + q.1.2 / 2)) f) 0 1 (Piece.coupon f) := by
  refine ⟨fun z hz => absurd hz (notMem_empty z), 1 / 4, 3 / 4, by norm_num, by norm_num,
    by norm_num, fun h hh => isRowAt_nil (fun z hz => absurd hz (notMem_empty z)) ?_,
    fun h hh => isRowAt_nil (fun z hz => absurd hz (notMem_empty z)) ?_, by norm_num, _, rfl,
    fun k hk _ => hk, fun q => ⟨fun hq => ?_, fun hq => ?_⟩, fun q q' => ?_, fun q q' _ h => h,
    fun z hz => absurd hz (notMem_empty z)⟩
  · rintro _ rfl q hq
    have : 1 / 4 + q.1.2 / 2 = h := hq
    linarith [q.2.2.1, hh.2]
  · rintro _ rfl q hq
    have : 1 / 4 + q.1.2 / 2 = h := hq
    linarith [q.2.2.2, hh.1]
  · simp [hq]
  · norm_num [hq]
  · change 1 / 4 + q.1.2 / 2 < 1 / 4 + q'.1.2 / 2 ↔ _
    constructor <;> intro h <;> linarith

/-- Failing example. The same coupon upside down, with its bottom base above. -/
theorem not_isPiece_upsideDown (f : emptyRow C ⟶ emptyRow C) :
    ¬ IsPiece (bare (fun q => (0, 1 - q.1.1, 3 / 4 - q.1.2 / 2)) f) 0 1 (Piece.coupon f) := by
  rintro ⟨-, c, d, -, -, -, -, -, -, κ, hκ, -, -, h, -⟩
  obtain rfl := congrArg Prod.fst (mem_singleton_iff.1 hκ)
  have := (h ⟨(0, 1), by simp [unitSquare]⟩ ⟨(0, 0), by simp [unitSquare]⟩).1 (by norm_num)
  norm_num at this

/-- Failing example. The same coupon reflected, with its sides from right to left. -/
theorem not_isPiece_reflected (f : emptyRow C ⟶ emptyRow C) :
    ¬ IsPiece (bare (fun q => (0, 1 - q.1.1, 1 / 4 + q.1.2 / 2)) f) 0 1 (Piece.coupon f) := by
  rintro ⟨-, c, d, -, -, -, -, -, -, κ, hκ, -, -, -, h, -⟩
  obtain rfl := congrArg Prod.fst (mem_singleton_iff.1 hκ)
  have := h ⟨(0, 0), by simp [unitSquare]⟩ ⟨(1, 0), by simp [unitSquare]⟩ rfl (by norm_num)
  norm_num at this

/-! ### Slices -/

/-- Real example. An elementary ribbon graph with parallel strands on its left and on its right is a
slice. -/
theorem isSlice_tensor {A B : FreeMonoidalCategory (C × Bool)} {T : RibbonDiagramB C A B}
    (hT : RibbonDiagramB.IsDrawn T) {l m : List (C × Bool)} {p : Piece C l m}
    (hp : IsPiece T.figure 0 1 p) (X Y : FreeMonoidalCategory (C × Bool)) :
    IsSlice ((RibbonDiagramB.id X).tensor (T.tensor (RibbonDiagramB.id Y))).figure 0 1
      ⟨RibbonDiagramB.ends X, l, m, p, RibbonDiagramB.ends Y⟩ := by
  obtain ⟨F, hF⟩ := RibbonDiagramB.isDrawn_id (C := C) X
  obtain ⟨G, hG⟩ := hT
  obtain ⟨H, hH⟩ := RibbonDiagramB.isDrawn_id (C := C) Y
  obtain ⟨GH, hGH⟩ := G.exists_isTensor H
  obtain ⟨E, hE⟩ := F.exists_isTensor GH
  have e : E.figure = ((RibbonDiagramB.id X).tensor (T.tensor (RibbonDiagramB.id Y))).figure := by
    rw [show E.figure = _ from hE, show GH.figure = _ from hGH, hF, hG, hH]
    rfl
  rw [← e]
  refine isSlice_of_isTensor hGH hE ?_ (hG ▸ hp) ?_
  · rw [hF]
    exact isVertical_cylinder X
  · rw [hH]
    exact isVertical_cylinder Y

/-- Real example. A minimum alone is a slice without strands on its left and on its right. -/
theorem isSlice_cup (V : C) :
    IsSlice (RibbonDiagramB.cup V).figure 0 1 ⟨[], _, _, Piece.cup V true, []⟩ := by
  obtain ⟨F, hF⟩ := RibbonDiagramB.isDrawn_cup V
  rw [← hF]
  refine IsPiece.isSlice ?_ one_pos (snd_mem_of_figure F).1 (snd_mem_of_figure F).2
  rw [hF]
  exact isPiece_figure_cup V

/-- The planes that bound a slice cut the graph in the strands on the left, the row below or above
the elementary piece, and the strands on the right. -/
theorem isRowAt_slice {T : Figure C} {a b : ℝ} {s : Slice C} (h : IsSlice T a b s) :
    IsRowAt T a (s.left ++ s.source ++ s.right) ∧ IsRowAt T b (s.left ++ s.target ++ s.right) :=
  ⟨h.isRowAt_bottom, h.isRowAt_top⟩

/-! ### Lists of slices -/

/-- A composite is cut into the slices of the lower factor, followed by those of the upper one. -/
theorem isSliced_comp {X Y Z : FreeMonoidalCategory (C × Bool)} {S : RibbonDiagramB C X Y}
    {T : RibbonDiagramB C Y Z} (hS : RibbonDiagramB.IsDrawn S) (hT : RibbonDiagramB.IsDrawn T)
    {L L' : List (Slice C)} (h : IsSliced S.figure 0 1 L) (h' : IsSliced T.figure 0 1 L') :
    IsSliced (S.comp T).figure 0 1 (L ++ L') := by
  obtain ⟨F, hF⟩ := hS
  obtain ⟨G, hG⟩ := hT
  obtain ⟨H, hH⟩ := F.exists_isStack G
  have e : H.figure = (S.comp T).figure := by
    refine Prod.ext (hH.1.trans ?_) (hH.2.trans ?_) <;> rw [hF, hG] <;> rfl
  rw [← e]
  exact isSliced_of_isStack hH (hF ▸ h) (hG ▸ h')

/-- Real example. A minimum, a crossing and a maximum form a closed curve with one double point,
which horizontal planes cut into these three slices. -/
theorem isSliced_curl (V : C) :
    IsSliced ((RibbonDiagramB.cup V).comp ((RibbonDiagramB.crossing _ _).comp
        (RibbonDiagramB.cap V))).figure 0 1
      [⟨[], _, _, Piece.cup V true, []⟩,
        ⟨[], _, _, Piece.crossing (V, true) (V, false) true, []⟩,
        ⟨[], _, _, Piece.cap V false, []⟩] := by
  have h : ∀ {X Y : FreeMonoidalCategory (C × Bool)} {T : RibbonDiagramB C X Y},
      RibbonDiagramB.IsDrawn T → ∀ {l m : List (C × Bool)} {p : Piece C l m},
      IsPiece T.figure 0 1 p → IsSliced T.figure 0 1 [⟨[], l, m, p, []⟩] := by
    rintro X Y T ⟨F, hF⟩ l m p hp
    rw [← hF] at hp ⊢
    exact isSliced_of_isPiece hp
  have hcup := RibbonDiagramB.isDrawn_cup V
  have hcap := RibbonDiagramB.isDrawn_cap V
  have hcr := RibbonDiagramB.isDrawn_crossing (FreeMonoidalCategory.of (V, true))
    (FreeMonoidalCategory.of (V, false))
  exact isSliced_comp hcup (hcr.comp hcap) (h hcup (isPiece_figure_cup V))
    (isSliced_comp hcr hcap (h hcr (isPiece_figure_crossing _ _)) (h hcap (isPiece_figure_cap V)))

/-- Neighbouring slices fit together: the row above the lower one is the row below the upper one. -/
theorem slices_fit {T : Figure C} {a b : ℝ} {s s' : Slice C} {L : List (Slice C)}
    (h : IsSliced T a b (s :: s' :: L)) :
    s.left ++ s.target ++ s.right = s'.left ++ s'.source ++ s'.right := by
  obtain ⟨u, v, -, h1, u', v', ⟨w, h2⟩, h3, -⟩ := h
  exact (h1.isRowAt_top.unique (h2.2.1 v ⟨le_rfl, h2.1⟩)).trans
    ((h2.2.1 u' ⟨h2.1, le_rfl⟩).unique h3.isRowAt_bottom)

end Published2.RibbonSlices.SliceTests
