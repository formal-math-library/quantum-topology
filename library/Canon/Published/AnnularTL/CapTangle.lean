/-
The annular diagrams that join two neighbouring inner points.
-/
import Canon.PlanarAlgebra.AnnularTL.Shaded
import Mathlib.Data.PNat.Basic

/-!
# The elementary caps of the annular Temperley–Lieb category

For `i = 0, …, p + 1` there is an annular diagram from `p + 2` inner points to `p` outer points in
which a curve joins the neighbouring inner points `i` and `i + 1`, and the other points are joined in
order. The diagrams with an even number of points have a shading.

## Main definitions

* `Published.AnnularTL.capDiagram p i`: the diagram with a cap at the point `i`.
* `Published.AnnularTL.shadedCap k i`: the same as a shaded diagram, for `p = 2 k`.
-/

namespace Published.AnnularTL

open _root_.AnnularTL

/-- The diagram in which a curve joins the inner points `0` and `1`, and the inner point `r + 2` is
joined to the outer point `r`. -/
def firstCap (p : ℕ) : Diagram (p + 2) p where
  arc
    | Sum.inl (q, ⟨0, _⟩) => Sum.inl (q, 1)
    | Sum.inl (q, ⟨1, _⟩) => Sum.inl (q, 0)
    | Sum.inl (q, ⟨r + 2, h⟩) => Sum.inr (q, ⟨r, by omega⟩)
    | Sum.inr (q, s) => Sum.inl (q, s.addNat 2)
  arc_arc := by
    rintro (⟨q, ⟨_ | _ | r, h⟩⟩ | ⟨q, s⟩) <;> rfl
  arc_ne := by
    rintro (⟨q, ⟨_ | _ | r, h⟩⟩ | ⟨q, s⟩) <;> simp
  arc_translate := by
    rintro c (⟨q, ⟨_ | _ | r, h⟩⟩ | ⟨q, s⟩) <;> rfl
  noncrossing := by
    rintro (⟨q, ⟨_ | _ | r, h⟩⟩ | ⟨q, s⟩) (⟨q', ⟨_ | _ | r', h'⟩⟩ | ⟨q', s'⟩) h₁ h₂ h₃ <;>
      simp only [Boundary.Before, Point.pos, Fin.val_zero, Fin.val_one] at h₁ h₂ h₃
    all_goals try omega
    push_cast at h₁ h₃
    rcases lt_trichotomy q q' with hq | rfl | hq <;> nlinarith
  loops := 0
  loops_eq_zero _ _ := rfl

/-- The diagram `D` with its inner circle turned by `a` marked points and its outer circle turned by
`b`: a curve at the inner point numbered `j` moves to the number `j + a`, and one at the outer point
numbered `j` moves to `j + b`. -/
def turn {n p : ℕ} (a b : ℤ) (D : Diagram n p) : Diagram n p :=
  ((D.shiftInner (-a)).adjoint.shiftInner (-b)).adjoint

/-- The annular diagram from `p + 2` inner points to `p` outer points in which a curve joins the
inner points `i` and `i + 1`.  The other points are joined in order: the inner point `0` to the outer
point `0` if the cap leaves it free, and otherwise each free inner point `j` to the outer point
numbered `j - 2`.

See more: jones-annular-structure-subfactors p.6
Convention: points are numbered from `0`; the number of points need not be even. -/
def capDiagram (p : ℕ) (i : Fin (p + 2)) : Diagram (p + 2) p :=
  turn i (if i = Fin.last (p + 1) then i - 2 else i) (firstCap p)

theorem arc_turn_inl {n p : ℕ} (a b : ℤ) (D : Diagram n p) (x : Point n) :
    (turn a b D).arc (Sum.inl x) = Sum.map (Point.shift a) (Point.shift b)
      (D.arc (Sum.inl (x.shift (-a)))) := by
  rcases h : D.arc (Sum.inl (x.shift (-a))) with y | y <;>
    simp [turn, Diagram.adjoint, Diagram.shiftInner, Boundary.shiftInner, h]

/-- A curve of a cap diagram that joins the two circles has ends of the same parity. -/
theorem even_pos_sub_pos {p : ℕ} {i : Fin (p + 2)} {a : Point (p + 2)} {b : Point p}
    (h : (capDiagram p i).arc (Sum.inl a) = Sum.inr b) : Even (a.pos - b.pos) := by
  rw [capDiagram, arc_turn_inl] at h
  have ha := Point.pos_shift (-(i : ℤ)) a
  generalize Point.shift (-(i : ℤ)) a = y at h ha
  obtain ⟨q, ⟨_ | _ | r, hr⟩⟩ := y
  · exact absurd h nofun
  · exact absurd h nofun
  · have hb := congrArg Point.pos (Sum.inr_injective h)
    rw [Point.pos_shift] at hb
    simp only [Point.pos] at ha hb ⊢
    split_ifs at hb
    · exact ⟨q + 2, by push_cast at ha ⊢; linarith⟩
    · exact ⟨q + 1, by push_cast at ha ⊢; linarith⟩

/-- The inner point two places after the beginning of the cap is joined to the outer circle. -/
theorem isLeft_arc_capDiagram {p : ℕ} (i : Fin (p + 2)) (hp : 2 < p + 2) :
    ((capDiagram p i).arc (Sum.inl (Point.shift i (0, ⟨2, hp⟩)))).isLeft = false := by
  rw [capDiagram, arc_turn_inl, Point.shift_shift, add_neg_cancel, Point.shift_zero]
  rfl

/-- The cap diagrams between boundaries with marked points have a shading. -/
theorem isShaded_capDiagram (k : ℕ+) (i : Fin (2 * k + 2)) :
    Diagram.IsShaded (.marked (k + 1)) (.marked k) (capDiagram (2 * k) i) := by
  refine ⟨fun a b h => ?_, fun h => ?_⟩
  · obtain ⟨c, hc⟩ := even_pos_sub_pos (p := 2 * k) (i := i) (a := a) (b := b) h
    change decide (Point.pos (n := 2 * k + 2) a % 2 ≠ 0) = decide (Point.pos (n := 2 * k) b % 2 ≠ 0)
    exact decide_eq_decide.2 (by omega)
  · have hk : 2 < 2 * (k : ℕ) + 2 := by have := k.pos; omega
    exact absurd ((h _).symm.trans (isLeft_arc_capDiagram i hk)) nofun

/-- The cap joins the inner points `i` and `i + 1` in every period. -/
theorem arc_capDiagram_cap {p : ℕ} (i : Fin (p + 2)) (q : ℤ) :
    (capDiagram p i).arc (Sum.inl (Point.shift i (q, 0))) = Sum.inl (Point.shift i (q, 1)) := by
  rw [capDiagram, arc_turn_inl, Point.shift_shift, add_neg_cancel, Point.shift_zero]
  rfl

/-- For two inner points and no outer one, the region of the cap diagram next to the outer circle is
unshaded for the cap over the interval from `0` to `1`, and shaded for the other one. -/
theorem isShaded_capDiagram_zero (s : Bool) :
    Diagram.IsShaded (.marked 1) (.empty s) (capDiagram 0 (if s then 1 else 0)) := by
  refine ⟨fun a b => (b.2 : Fin 0).elim0, fun _ i j h _ => ?_⟩
  change (decide (i % 2 ≠ 0) == s) = true
  have h' (q : ℤ) (c : Fin 2) (hc : (if s then 1 else 0) = c) :
      ¬(Point.pos (Point.shift c (q, (0 : Fin 2))) < i ∧
        i ≤ Point.pos (Point.shift c (q, (1 : Fin 2)))) := by
    subst hc
    exact h _ _ (arc_capDiagram_cap _ q)
  have h'' := h' ((i - 1) / 2) _ rfl
  rw [Point.pos_shift, Point.pos_shift] at h''
  cases s <;> simp [Point.pos] at h'' ⊢ <;> omega

/-- The elementary cap at the inner point `i` as a shaded annular diagram from `2 k + 2` inner points
to `2 k` outer points, for `k ≥ 1`.

See more: jones-annular-structure-subfactors p.6
Convention: points are numbered from `0`. -/
def shadedCap (k : ℕ+) (i : Fin (2 * k + 2)) : ShadedDiagram (.marked (k + 1)) (.marked k) :=
  ⟨capDiagram (2 * k) i, isShaded_capDiagram k i⟩

/-- The two caps on two inner points as shaded annular diagrams to a boundary without points: the
boundary is next to an unshaded region for the cap over the interval from `0` to `1`, and next to a
shaded region for the cap from `1` around the hole to `0`.

See more: jones-annular-structure-subfactors p.6 -/
def shadedCapTwo (s : Bool) : ShadedDiagram (.marked 1) (.empty s) :=
  ⟨capDiagram 0 (if s then 1 else 0), isShaded_capDiagram_zero s⟩

end Published.AnnularTL
