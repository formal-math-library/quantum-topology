import Canon.Lemmas.Links2.RibbonSlices.Drawings
import Canon.Published2.RibbonSlices.Level

/-!
# Tests for horizontal cuts of ribbon graphs

* Real examples: the drawing of a row of parallel strands, and every diagram of vertical ribbons, is
  vertical over its row.
* Vertical lines are vertical over the row in which a single plane cuts them, if they are flat.
* Values: an upward point on the left of a downward point; a crossing starts with the row `x, y`
  and ends with the row `y, x`.
* Failing examples: a plane through a coupon, a plane that touches a minimum, the plane through a
  crossing, a crossing, a twisted ribbon.
* The row of a plane is unique.
-/

namespace Published2.RibbonSlices.LevelTests

open CategoryTheory RibbonGraphB Set
open scoped ContDiff

universe v u

section

variable {C : Type u} [Category.{v} C]

/-! ### Planes -/

/-- Value. An upward point of colour `X` on the left of a downward point of colour `Y`. -/
theorem isRowAt_two_points (X Y : C) :
    IsRowAt (({((0, 0, 0), (0, 0, 1), (1, 0, 0), X), ((0, 1, 0), (0, 0, -1), (1, 0, 0), Y)}, ∅) :
      Figure C) 0 [(X, true), (Y, false)] := by
  refine ⟨⟨?_, fun κ hκ => hκ.elim, ?_⟩, [((0, 0), X, true), ((0, 1), Y, false)], rfl, by simp,
    fun p Z ε => ?_⟩
  · rintro z (rfl | rfl) - <;> simp
  · rintro z (rfl | rfl) z' (rfl | rfl) <;> simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h)
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨_, _, Or.inl rfl, by simp [outward]⟩
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨_, _, Or.inr rfl, by simp [outward]⟩
    · rintro ⟨τ, n, hz | hz, ho⟩
      · simp only [Prod.mk.injEq] at hz
        obtain ⟨⟨h1, h2, -⟩, rfl, -, rfl⟩ := hz
        refine Or.inl (Prod.ext (Prod.ext h1 h2) (Prod.ext rfl ?_))
        cases ε
        · norm_num [outward] at ho
        · rfl
      · simp only [mem_singleton_iff, Prod.mk.injEq] at hz
        obtain ⟨⟨h1, h2, -⟩, rfl, -, rfl⟩ := hz
        refine Or.inr (Prod.ext (Prod.ext h1 h2) (Prod.ext rfl ?_))
        cases ε
        · rfl
        · norm_num [outward] at ho

/-- The empty graph is cut in the empty row. -/
theorem isRowAt_bot (h : ℝ) : IsRowAt (⊥ : Figure C) h [] :=
  isRowAt_nil (fun _ hz => hz.elim) fun _ hκ => hκ.elim

/-- The empty graph is vertical between any two heights, over the empty row. -/
theorem isVertical_bot {a b : ℝ} (h : a ≤ b) : IsVertical (⊥ : Figure C) a b [] :=
  ⟨h, fun h _ => isRowAt_bot h, fun _ hz => hz.elim⟩

/-- Failing example. A straight vertical ribbon that is seen from its edge is not vertical in the
sense of the drawings. -/
theorem not_isVertical_edge (X : C) (w : List (C × Bool)) :
    ¬ IsVertical (({((0, 0, 0), (0, 0, 1), (0, 1, 0), X)}, ∅) : Figure C) 0 0 w := by
  intro h
  have := h.2.2 _ rfl ⟨le_rfl, le_rfl⟩
  simp at this

/-- The row of a plane is unique. -/
theorem isRowAt_unique {T : Figure C} {h : ℝ} {w w' : List (C × Bool)} (H : IsRowAt T h w)
    (H' : IsRowAt T h w') : w = w' :=
  H.unique H'

/-- Failing example. A plane that meets a coupon is not in general position. -/
theorem not_isRegularLevel_coupon (κ : unitSquare → ℝ × ℝ × ℝ) (f : Arrow C) (q : unitSquare) :
    ¬ IsRegularLevel ((∅, {(κ, f)}) : Figure C) (κ q).2.2 :=
  fun h => h.2.1 _ rfl q rfl

/-- Failing example. A plane in which one ribbon lies behind another is not in general position. -/
theorem not_isRegularLevel_behind (X Y : C) :
    ¬ IsRegularLevel (({((0, 0, 0), (0, 0, 1), (1, 0, 0), X), ((1, 0, 0), (0, 0, 1), (1, 0, 0), Y)},
      ∅) : Figure C) 0 := fun h => by
  simpa using congrArg Prod.fst (h.2.2 _ (Or.inl rfl) _ (Or.inr rfl) rfl rfl)

/-- Vertical lines between two heights, which no coupon meets, are vertical over a row exactly when
they are flat and the lowest plane cuts them in this row. -/
theorem isVertical_iff_of_lines {T : Figure C} {a b : ℝ} {w : List (C × Bool)} (hab : a ≤ b)
    (hT : ∀ z ∈ T.1, z.1.2.2 ∈ Icc a b → ∀ h ∈ Icc a b, ((z.1.1, z.1.2.1, h), z.2) ∈ T.1)
    (hc : ∀ κ ∈ T.2, ∀ q, (κ.1 q).2.2 ∉ Icc a b) :
    IsVertical T a b w ↔ IsRowAt T a w ∧
      ∀ z ∈ T.1, z.1.2.2 ∈ Icc a b → (z.1, z.2.1, (1, 0, 0), z.2.2.2) ∈ T.1 := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  refine ⟨fun H => ⟨H.2.1 a ha, H.2.2⟩, fun ⟨H, hf⟩ => ⟨hab, fun h hh => ?_, hf⟩⟩
  obtain ⟨hr, L, hw, hL, hm⟩ := H
  have key : ∀ x y z, ((x, y, h), z) ∈ T.1 ↔ ((x, y, a), z) ∈ T.1 := fun x y z =>
    ⟨fun hz => hT _ hz hh a ha, fun hz => hT _ hz ha h hh⟩
  refine ⟨⟨?_, fun κ hκ q hq => hc κ hκ q (by rwa [hq]), ?_⟩, L, hw, hL, fun p X ε => by
    simp only [hm, key]⟩
  · rintro ⟨⟨x, y, t⟩, z⟩ hz rfl
    exact hr.1 ((x, y, a), z) ((key x y z).1 hz) rfl
  · rintro ⟨⟨x, y, t⟩, z⟩ hz ⟨⟨x', y', t'⟩, z'⟩ hz' rfl he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain rfl : x = x' := congrArg Prod.fst
      (hr.2.2 _ ((key x y z).1 hz) _ ((key x' y z').1 hz') rfl rfl)
    rfl

end

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Failing example. The plane that touches a minimum is not in general position. -/
theorem not_isRegularLevel_cup (V : C) :
    ¬ IsRegularLevel (RibbonDiagramB.cup V).figure (1 / 2) := by
  have e : (RibbonDiagramB.cup V).figure = arcFigure true 0 (1 / 2, 1 / 2) (1, 0) (-1) V := by
    show Boundary.arcsFigure true 0
      (Boundary.point (1 / 2, 1 / 2) RibbonDiagramB.centre_mem_openSquare V true) = _
    rw [Boundary.arcsFigure_point]
    simp [outward]
  rw [e]
  intro h
  refine h.1 _ (mem_arcFigure_centre.2 ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos, 0,
    rfl⟩) ?_ ?_
  · norm_num [level, outward, arcHeight_half]
  · rw [deriv_arcHeight_half, mul_zero, neg_zero, mul_zero]

/-! ### Parallel strands -/

/-- Real example. The drawing of a row of parallel strands is vertical over the row. -/
theorem isVertical_figure_id (X : FreeMonoidalCategory (C × Bool)) :
    IsVertical (RibbonDiagramB.id X : RibbonDiagramB C X X).figure 0 1 (RibbonDiagramB.ends X) :=
  isVertical_cylinder X

/-- Every diagram of vertical ribbons in the cube over the points of a row is vertical over this
row. -/
theorem isVertical_of_isVertical {X : FreeMonoidalCategory (C × Bool)}
    {E : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary X)} (h : E.IsVertical) :
    IsVertical E.figure 0 1 (RibbonDiagramB.ends X) := by
  rw [show E.figure = _ from h]
  exact isVertical_cylinder X

/-- Value. A crossing of two strands starts with the row `x, y` and ends with the row `y, x`. -/
theorem isRowAt_figure_crossing (x y : C × Bool) :
    IsRowAt (RibbonDiagramB.crossing (FreeMonoidalCategory.of x)
        (FreeMonoidalCategory.of y)).figure 0 [x, y] ∧
      IsRowAt (RibbonDiagramB.crossing (FreeMonoidalCategory.of x)
        (FreeMonoidalCategory.of y)).figure 1 [y, x] := by
  obtain ⟨-, c, d, h1, -, h2, h3, h4, -⟩ := isPiece_figure_crossing x y
  exact ⟨h3 0 ⟨le_rfl, h1⟩, h4 1 ⟨h2, le_rfl⟩⟩

/-- Failing example. The plane through a crossing is not in general position. -/
theorem exists_not_isRegularLevel_crossing (x y : C × Bool) :
    ∃ c ∈ Ioo (0 : ℝ) 1, ¬ IsRegularLevel (RibbonDiagramB.crossing (FreeMonoidalCategory.of x)
      (FreeMonoidalCategory.of y)).figure c := by
  obtain ⟨-, c, d, h1, h2, h3, -, -, rfl, -, z, hz, z', hz', ha, hy, hx, -⟩ :=
    isPiece_figure_crossing x y
  have hc := (ha z hz).2 (Or.inl rfl)
  refine ⟨c, ⟨h1, h3⟩, fun h => ?_⟩
  rw [h.2.2 z hz z' hz' hc (Prod.ext hy (hc.trans ((ha z' hz').2 (Or.inr rfl)).symm))] at hx
  exact lt_irrefl _ hx

/-- Failing example. Crossing strands are not vertical. -/
theorem not_isVertical_figure_crossing (x y : C × Bool) (w : List (C × Bool)) :
    ¬ IsVertical (RibbonDiagramB.crossing (FreeMonoidalCategory.of x)
      (FreeMonoidalCategory.of y)).figure 0 1 w := by
  intro h
  obtain ⟨-, c, d, h1, h2, h3, -, -, rfl, -, z, hz, z', hz', ha, hy, hx, -⟩ :=
    isPiece_figure_crossing x y
  have := ((h.2.1 c ⟨h1.le, h3.le⟩).eq_of_snd_eq hz hz' ((ha z hz).2 (Or.inl rfl))
    ((ha z' hz').2 (Or.inr rfl)) hy).1
  rw [this] at hx
  exact lt_irrefl _ hx

/-- Failing example. A ribbon that makes a full turn is cut by each plane in one point, but it is
not vertical, because it is not flat. -/
theorem not_isVertical_figure_twist (a : C × Bool) :
    (∀ h ∈ Icc (0 : ℝ) 1,
      IsRowAt (RibbonDiagramB.twist (FreeMonoidalCategory.of a)).figure h [a]) ∧
    ∀ w, ¬ IsVertical (RibbonDiagramB.twist (FreeMonoidalCategory.of a)).figure 0 1 w := by
  have hpt : (RibbonDiagramB.point a).pts = {((1 / 2, 1 / 2), (1, 0), a.1, a.2)} := rfl
  refine ⟨fun h hh => isRowAt_tube a Block.contDiff_fullTurn hh, fun w h => ?_⟩
  obtain ⟨t, ht, hpos⟩ := Block.exists_fullTurn_lin_snd_pos
  obtain ⟨z, hz, h1, -⟩ := Boundary.exists_framing_mem_tubeFigure_centre hpt Block.contDiff_fullTurn
    Block.fullTurn_app_centre (t := t) ⟨ht.1, by linarith [ht.2]⟩
  have hf := h.2.2 z hz (by rw [h1]; exact ⟨ht.1, by linarith [ht.2]⟩)
  obtain ⟨t', -, y, hy, h2, h3⟩ := Boundary.framing_of_mem_tubeFigure_centre hpt
    Block.contDiff_fullTurn Block.fullTurn_app_centre hf
  rw [h1] at h2
  obtain rfl : t = t' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h2
  exact (mul_pos hy hpos).ne h3

end

end Published2.RibbonSlices.LevelTests
