import Canon.Published.AnnularTL.CapTangle

/-!
# Tests of the elementary annular caps

* The cap joins the inner points `i` and `i + 1`, and `p` curves join the two circles.
* The first inner point is joined to the first outer one unless the cap takes it; then the third
  inner point is joined to the first outer one.
* All curves of a diagram with four inner and two outer points.
* The two caps on two inner points are different diagrams, and the shading tells them apart.
-/

namespace Published.AnnularTL

open _root_.AnnularTL

/-- A curve from the inner circle to the outer one, by the numbers of its ends. -/
theorem arc_capDiagram_eq_inr {p : ℕ} {i : Fin (p + 2)} {x : Point (p + 2)} {y : Point p} {q : ℤ}
    {r : ℕ} (hr : r < p) (hx : x.pos = q * (p + 2) + r + 2 + i)
    (hy : y.pos = q * p + r + if i = Fin.last (p + 1) then (i : ℤ) - 2 else i) :
    (capDiagram p i).arc (Sum.inl x) = Sum.inr y := by
  have h : x.shift (-i) = (q, ⟨r + 2, by omega⟩) := Point.pos_injective (by
    rw [Point.pos_shift, hx, Point.pos]
    push_cast
    ring)
  rw [capDiagram, arc_turn_inl, h]
  refine congrArg Sum.inr (Point.pos_injective ?_)
  rw [Point.pos_shift, hy, Point.pos]

/-- The cap joins the inner points `i` and `i + 1`. -/
theorem arc_capDiagram_self {p : ℕ} (i : Fin (p + 2)) :
    (capDiagram p i).arc (Sum.inl (0, i)) = Sum.inl (Point.shift 1 (0, i)) := by
  have h (c : Fin (p + 2)) (hc : (c : ℕ) ≤ 1) :
      Point.shift i ((0, c) : Point (p + 2)) = Point.shift c (0, i) :=
    Point.pos_injective (by rw [Point.pos_shift, Point.pos_shift, Point.pos, Point.pos]; ring)
  have h' := arc_capDiagram_cap i 0
  rw [h 0 (by simp), h 1 (by simp)] at h'
  simpa [Point.shift_zero] using h'

/-- The first inner point is joined to the first outer one whenever the cap leaves it free. -/
theorem arc_capDiagram_first {p : ℕ} {i : Fin (p + 2)} (hp : 0 < p) (h0 : i ≠ 0)
    (h1 : i ≠ Fin.last (p + 1)) :
    (capDiagram p i).arc (Sum.inl (0, 0)) = Sum.inr (0, ⟨0, hp⟩) := by
  have h0' : (i : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
  have h1' : (i : ℕ) ≠ p + 1 := fun h => h1 (Fin.ext h)
  have hi := i.isLt
  refine arc_capDiagram_eq_inr (q := -1) (r := p - i) (by omega) ?_ ?_
  · rw [Point.pos, Nat.cast_sub (by omega)]
    simp
    ring
  · rw [Point.pos, Nat.cast_sub (by omega), if_neg h1]
    simp
    ring

/-- If the cap takes the first inner point, the third one is joined to the first outer point. -/
theorem arc_capDiagram_third {p : ℕ} {i : Fin (p + 2)} (hp : 1 < p)
    (hi : i = 0 ∨ i = Fin.last (p + 1)) :
    (capDiagram p i).arc (Sum.inl (0, ⟨2, by omega⟩)) = Sum.inr (0, ⟨0, by omega⟩) := by
  rcases hi with rfl | rfl
  · exact arc_capDiagram_eq_inr (q := 0) (r := 0) (by omega) (by simp [Point.pos])
      (by rw [if_neg (Fin.last_pos).ne]; simp [Point.pos])
  · refine arc_capDiagram_eq_inr (q := -1) (r := 1) hp ?_ ?_
    · simp [Point.pos]
      ring
    · simp [Point.pos]
      ring

/-- All curves of the cap at the last of four inner points: it leads once around the hole. -/
theorem arc_capDiagram_two_three :
    (capDiagram 2 3).arc (Sum.inl (0, 3)) = Sum.inl (1, 0) ∧
      (capDiagram 2 3).arc (Sum.inl (0, 1)) = Sum.inr (-1, 1) ∧
      (capDiagram 2 3).arc (Sum.inl (0, 2)) = Sum.inr (0, 0) := by
  decide

/-- The two caps on two inner points are different. -/
theorem capDiagram_zero_ne : capDiagram 0 0 ≠ capDiagram 0 1 := fun h => by
  have h' := congrArg (fun D => D.arc (Sum.inl (0, 0))) h
  revert h'
  decide

/-- The cap over the interval from `0` to `1` on two inner points has no shading with a shaded region
at the outer circle. -/
theorem not_isShaded_capDiagram_zero :
    ¬Diagram.IsShaded (.marked 1) (.empty true) (capDiagram 0 0) := by
  intro h
  have h0 (q : ℤ) : (capDiagram 0 0).arc (Sum.inl (q, 0)) = Sum.inl (q, 1) := by
    simpa [Point.shift_zero] using arc_capDiagram_cap (p := 0) 0 q
  have h1 (q : ℤ) : (capDiagram 0 0).arc (Sum.inl (q, 1)) = Sum.inl (q, 0) := by
    rw [← h0, Diagram.arc_arc]
  have h2 (x y : Point 2) (hxy : (capDiagram 0 0).arc (Sum.inl x) = Sum.inl y) :
      ¬(x.pos < 0 ∧ 0 ≤ y.pos) := by
    obtain ⟨q, ⟨_ | _ | r, hr⟩⟩ := x
    · obtain rfl := Sum.inl_injective ((h0 q).symm.trans hxy)
      simp only [Point.pos, Fin.val_one]
      omega
    · obtain rfl := Sum.inl_injective ((h1 q).symm.trans hxy)
      simp only [Point.pos, Fin.val_zero]
      omega
    · omega
  have h' := h.2 (fun a => ?_) 0 0 h2 fun a => (a.2 : Fin 0).elim0
  · exact absurd h' (by decide)
  · rcases e : (capDiagram 0 0).arc (Sum.inl a) with y | y
    · exact congrArg Sum.isLeft e
    · exact y.2.elim0

/-- Every shaded cap from four inner points to two outer points has two curves between the circles, and
the cap is at the given point. -/
theorem arc_shadedCap_one (i : Fin 4) :
    Diagram.throughCount (n := 4) (p := 2) (shadedCap 1 i).1 = 2 ∧
      Diagram.arc (n := 4) (p := 2) (shadedCap 1 i).1 (Sum.inl (0, i)) =
        Sum.inl (if i = 3 then 1 else 0, i + 1) := by
  revert i
  decide

/-- The cap next to an unshaded outer region joins `0` to `1` directly, and the one next to a shaded
outer region joins `1` to the next lift of `0`. -/
theorem arc_shadedCapTwo :
    Diagram.arc (n := 2) (p := 0) (shadedCapTwo false).1 (Sum.inl (0, 0)) = Sum.inl (0, 1) ∧
      Diagram.arc (n := 2) (p := 0) (shadedCapTwo true).1 (Sum.inl (0, 1)) = Sum.inl (1, 0) := by
  decide

end Published.AnnularTL
