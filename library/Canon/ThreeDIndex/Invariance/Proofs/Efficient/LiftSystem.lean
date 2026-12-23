/-
Lifted tetrahedra with ideal vertices: labels, turning around an edge and angles.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Efficient.AngleSums
import Canon.ThreeDIndex.Invariance.Proofs.Efficient.Shape

/-!
# Systems of lifted tetrahedra

A lift system gives glued tetrahedra lifts with ideal vertices, glued as the tetrahedra are, of one
shape for each tetrahedron, that close up around every edge.  Turning around a lifted edge from a
lift multiplies the cross-ratio coordinate of the third vertex by the labels, so its argument is the
sum of the angles.

## Main definitions

* `SpineCalculus.LiftSystem`: lifts with ideal vertices.
* `SpineCalculus.LiftSystem.turn`, `SpineCalculus.LiftSystem.coord`,
  `SpineCalculus.LiftSystem.angle`: turning around an edge.

## Main results

* `SpineCalculus.LiftSystem.coord_eq_prod`: the coordinate is the product of the labels.
* `SpineCalculus.LiftSystem.coord_re`, `SpineCalculus.LiftSystem.coord_im`: its polar form.
* `SpineCalculus.LiftSystem.angle_period`: the angles around an edge, as a partial sum.
-/

noncomputable section

open Complex Hyperbolic Function TuraevViro TuraevViro.GluedTetrahedra
open scoped OnePoint

namespace SpineCalculus

/-- A standard ordering for each type of edge. -/
def typePerm : Fin 3 → Equiv.Perm (Fin 4) :=
  ![1, Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.swap 1 3 * Equiv.swap 2 3]

/-- An even ordering is the standard one of its type up to a double transposition. -/
theorem exists_typePerm_eq (π : Equiv.Perm (Fin 4)) (hπ : Equiv.Perm.sign π = 1) :
    (⇑π = ⇑(typePerm (leadingEdge π).parameterIndex)) ∨
      (⇑π = ⇑(typePerm (leadingEdge π).parameterIndex) ∘ ![1, 0, 3, 2]) ∨
      (⇑π = ⇑(typePerm (leadingEdge π).parameterIndex) ∘ ![2, 3, 0, 1]) ∨
      (⇑π = ⇑(typePerm (leadingEdge π).parameterIndex) ∘ ![3, 2, 1, 0]) := by
  revert hπ
  revert π
  decide +kernel

/-- The label depends only on the type of the edge. -/
theorem edgeShape_comp_eq_typePerm (p : Fin 4 → OnePoint ℂ) (π : Equiv.Perm (Fin 4))
    (hπ : Equiv.Perm.sign π = 1) :
    edgeShape (p ∘ π) = edgeShape (p ∘ typePerm (leadingEdge π).parameterIndex) := by
  obtain ⟨e1, e2, e3⟩ := edgeShape_comp_double (p ∘ typePerm (leadingEdge π).parameterIndex)
  rcases exists_typePerm_eq π hπ with e | e | e | e
  · rw [e]
  all_goals
    rw [e, ← Function.comp_assoc]
    assumption

/-- The cross-ratio coordinate is multiplicative in the pair of points. -/
theorem edgeShape_cocycle {a b x y z : OnePoint ℂ} (hay : a ≠ y) (hby : b ≠ y) :
    edgeShape ![a, b, x, y] * edgeShape ![a, b, y, z] = edgeShape ![a, b, x, z] := by
  have h1 : idealBracket a y ≠ 0 := fun h => hay (idealBracket_eq_zero_iff.1 h)
  have h2 : idealBracket b y ≠ 0 := fun h => hby (idealBracket_eq_zero_iff.1 h)
  simp only [edgeShape_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp

variable {M : Type*} [TopologicalSpace M]

/-- Lifts of the tetrahedra with ideal vertices: neighbours across the sides share vertices, the
lifts of one tetrahedron have one shape, every tetrahedron has a lift, and the lifts close up
around every edge. -/
structure LiftSystem (T : GluedTetrahedra M) (h : T.IsOrientedIdeal) where
  /-- The lifted tetrahedra. -/
  Lifted : Type*
  /-- The tetrahedron below a lift. -/
  tet : Lifted → T.Tet
  /-- The ideal vertices of a lift. -/
  vert : Lifted → Fin 4 → OnePoint ℂ
  /-- The lift beyond a side. -/
  nb : Lifted → Fin 4 → Lifted
  exists_lift : ∀ t, ∃ L, tet L = t
  tet_nb : ∀ L b, tet (nb L b) = (T.neighbourSide (tet L) b).1
  nb_nb : ∀ L b, nb (nb L b) (T.neighbourSide (tet L) b).2 = L
  vert_nb : ∀ L b a, a ≠ b → vert (nb L b) (T.gluingPerm (tet L) b a) = vert L a
  edgeShape_eq : ∀ L L', tet L = tet L' → ∀ π : Equiv.Perm (Fin 4),
    edgeShape (vert L ∘ π) = edgeShape (vert L' ∘ π)
  injective_vert : ∀ L, Injective (vert L)
  im_nonneg : ∀ L (π : Equiv.Perm (Fin 4)), Equiv.Perm.sign π = 1 →
    0 ≤ (edgeShape (vert L ∘ π)).im
  closing : ∀ L (π : {π : Equiv.Perm (Fin 4) // Equiv.Perm.sign π = 1}),
    ((fun x : Lifted × {π : Equiv.Perm (Fin 4) // Equiv.Perm.sign π = 1} =>
        (nb x.1 (x.2.1 2), (nextWedge h (tet x.1, x.2)).2))^[wedgePeriod h (tet L, π)] (L, π)).1 = L

namespace LiftSystem

variable {T : GluedTetrahedra M} {h : T.IsOrientedIdeal} (D : LiftSystem T h)

/-- A lift with an even ordering of its vertices. -/
abbrev LiftedWedge : Type _ :=
  D.Lifted × {π : Equiv.Perm (Fin 4) // Equiv.Perm.sign π = 1}

/-- The wedge below a lifted wedge. -/
def wedge (x : D.LiftedWedge) : T.Wedge :=
  (D.tet x.1, x.2)

/-- Turning around the edge of a lifted wedge, to the lift beyond the side opposite to its third
vertex. -/
def turn (x : D.LiftedWedge) : D.LiftedWedge :=
  (D.nb x.1 (x.2.1 2), (nextWedge h (D.wedge x)).2)

/-- The ordered vertices of a lifted wedge. -/
def points (x : D.LiftedWedge) : Fin 4 → OnePoint ℂ :=
  D.vert x.1 ∘ x.2.1

/-- Turning lies over the next wedge. -/
theorem wedge_turn (x : D.LiftedWedge) : D.wedge (D.turn x) = nextWedgePerm h (D.wedge x) :=
  Prod.ext (D.tet_nb _ _) rfl

/-- Repeated turning lies over the powers of the next wedge. -/
theorem wedge_turn_iterate (x : D.LiftedWedge) (i : ℕ) :
    D.wedge (D.turn^[i] x) = (nextWedgePerm h ^ i) (D.wedge x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply', wedge_turn, ih, pow_succ', Equiv.Perm.mul_apply]

/-- Turning around a whole edge returns. -/
theorem turn_iterate_period (x : D.LiftedWedge) :
    D.turn^[wedgePeriod h (D.wedge x)] x = x := by
  refine Prod.ext (D.closing x.1 x.2) ?_
  have := congrArg Prod.snd (D.wedge_turn_iterate x (wedgePeriod h (D.wedge x)))
  rwa [pow_wedgePeriod] at this

/-- Turning is injective. -/
theorem turn_injective : Injective D.turn := by
  intro x y hxy
  have hw : D.wedge x = D.wedge y := (nextWedgePerm h).injective (by
    rw [← wedge_turn, ← wedge_turn, hxy])
  have hπ : x.2 = y.2 := congrArg (fun w : T.Wedge => w.2) hw
  have hnb : D.nb x.1 (x.2.1 2) = D.nb y.1 (y.2.1 2) := congrArg Prod.fst hxy
  refine Prod.ext ?_ hπ
  rw [← D.nb_nb x.1 (x.2.1 2), ← D.nb_nb y.1 (y.2.1 2), hnb]
  exact congrArg (fun w : T.Wedge => D.nb _ (T.neighbourSide w.1 (w.2.1 2)).2) hw

/-- Turning keeps the two ends of the edge and passes the fourth vertex on as the third. -/
theorem points_turn (x : D.LiftedWedge) :
    D.points (D.turn x) 0 = D.points x 0 ∧ D.points (D.turn x) 1 = D.points x 1 ∧
      D.points (D.turn x) 2 = D.points x 3 := by
  simp only [points, turn, nextWedge, wedge, comp_apply, Equiv.Perm.mul_apply,
    show Equiv.swap (2 : Fin 4) 3 0 = 0 by decide, show Equiv.swap (2 : Fin 4) 3 1 = 1 by decide,
    show Equiv.swap (2 : Fin 4) 3 2 = 3 by decide]
  refine ⟨D.vert_nb _ _ _ ?_, D.vert_nb _ _ _ ?_, D.vert_nb _ _ _ ?_⟩ <;>
    exact x.2.1.injective.ne (by decide)

/-- The ends of the edge are kept by repeated turning. -/
theorem points_turn_iterate (x : D.LiftedWedge) (i : ℕ) :
    D.points (D.turn^[i] x) 0 = D.points x 0 ∧ D.points (D.turn^[i] x) 1 = D.points x 1 := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    rw [iterate_succ_apply']
    exact ⟨(D.points_turn _).1.trans ih.1, (D.points_turn _).2.1.trans ih.2⟩

/-- The ordered vertices are different. -/
theorem points_injective (x : D.LiftedWedge) : Injective (D.points x) :=
  (D.injective_vert _).comp x.2.1.injective

/-- A chosen lift of a tetrahedron. -/
def baseLift (t : T.Tet) : D.Lifted :=
  (D.exists_lift t).choose

/-- The label of a type of edges of a tetrahedron. -/
def shape (t : T.Tet) (j : Fin 3) : ℂ :=
  edgeShape (D.vert (D.baseLift t) ∘ typePerm j)

/-- The label at a lifted wedge is that of its tetrahedron and type. -/
theorem edgeShape_points (x : D.LiftedWedge) :
    edgeShape (D.points x) = D.shape (D.tet x.1) (wedgeType (D.wedge x)) := by
  rw [points, edgeShape_comp_eq_typePerm _ _ x.2.2]
  exact D.edgeShape_eq _ _ (D.exists_lift _).choose_spec.symm _

/-- The label has non-negative imaginary part and is not zero. -/
theorem shape_im_nonneg (t : T.Tet) (j : Fin 3) : 0 ≤ (D.shape t j).im ∧ D.shape t j ≠ 0 := by
  refine ⟨D.im_nonneg _ _ ?_, edgeShape_ne_zero ((D.injective_vert _).comp (typePerm j).injective)⟩
  revert j
  decide +kernel

/-- The angles of each tetrahedron sum to `π`. -/
theorem sum_arg_shape (t : T.Tet) : ∑ j, arg (D.shape t j) = Real.pi := by
  set p := D.vert (D.baseLift t)
  have hp : Injective p := D.injective_vert _
  have e1 : ⇑(typePerm 1) = ![0, 2, 3, 1] := by decide +kernel
  have e2 : ⇑(typePerm 2) = ![0, 3, 1, 2] := by decide +kernel
  have hsum : ∑ j, arg (D.shape t j) = arg (edgeShape p) + arg (edgeShape (p ∘ ![0, 2, 3, 1])) +
      arg (edgeShape (p ∘ ![0, 3, 1, 2])) := by
    rw [Fin.sum_univ_three, shape, shape, shape, e1, e2]
    rfl
  rw [hsum]
  exact arg_add_arg_add_arg (edgeShape_mul_mul hp) (D.shape_im_nonneg t 0).1
    (e1 ▸ (D.shape_im_nonneg t 1).1) (e2 ▸ (D.shape_im_nonneg t 2).1) (edgeShape_relation hp)

/-- The coordinate of a point with respect to the edge of a lifted wedge and its third vertex. -/
def coordOf (x : D.LiftedWedge) (p : OnePoint ℂ) : ℂ :=
  edgeShape ![D.points x 0, D.points x 1, D.points x 2, p]

/-- The coordinate of the third vertex after turning `i` times. -/
def coord (x : D.LiftedWedge) (i : ℕ) : ℂ :=
  D.coordOf x (D.points (D.turn^[i] x) 2)

/-- The sum of the first `i` angles around the edge. -/
def angle (x : D.LiftedWedge) (i : ℕ) : ℝ :=
  ∑ k ∈ Finset.range i, arg (edgeShape (D.points (D.turn^[k] x)))

/-- The coordinate after one more turn gains the label as a factor. -/
theorem coord_succ (x : D.LiftedWedge) (i : ℕ) :
    D.coord x (i + 1) = D.coord x i * edgeShape (D.points (D.turn^[i] x)) := by
  obtain ⟨h0, h1⟩ := D.points_turn_iterate x i
  have he : D.points (D.turn^[i] x) = ![D.points x 0, D.points x 1, D.points (D.turn^[i] x) 2,
      D.points (D.turn^[i] x) 3] := by
    funext j
    fin_cases j
    exacts [h0, h1, rfl, rfl]
  have hinj := D.points_injective (D.turn^[i] x)
  rw [coord, coord, coordOf, coordOf, iterate_succ_apply', (D.points_turn _).2.2]
  conv_rhs => arg 2; rw [he]
  refine (edgeShape_cocycle ?_ ?_).symm
  · exact h0 ▸ hinj.ne (by decide)
  · exact h1 ▸ hinj.ne (by decide)

/-- The coordinate starts at one. -/
theorem coord_zero (x : D.LiftedWedge) : D.coord x 0 = 1 := by
  have h02 : idealBracket (D.points x 0) (D.points x 2) ≠ 0 := fun e =>
    (D.points_injective x).ne (by decide : (0 : Fin 4) ≠ 2) (idealBracket_eq_zero_iff.1 e)
  have h12 : idealBracket (D.points x 1) (D.points x 2) ≠ 0 := fun e =>
    (D.points_injective x).ne (by decide : (1 : Fin 4) ≠ 2) (idealBracket_eq_zero_iff.1 e)
  simp only [coord, iterate_zero, id_eq, coordOf, edgeShape, shapeParameter,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp

/-- The coordinate is the product of the labels. -/
theorem coord_eq_prod (x : D.LiftedWedge) (i : ℕ) :
    D.coord x i = ∏ k ∈ Finset.range i, edgeShape (D.points (D.turn^[k] x)) := by
  induction i with
  | zero => simp [coord_zero]
  | succ i ih => rw [coord_succ, ih, Finset.prod_range_succ]

/-- The labels around a whole edge multiply to one. -/
theorem prod_period (x : D.LiftedWedge) :
    ∏ k ∈ Finset.range (wedgePeriod h (D.wedge x)), edgeShape (D.points (D.turn^[k] x)) = 1 := by
  rw [← coord_eq_prod, coord, turn_iterate_period]
  exact D.coord_zero x

/-- The labels of the tetrahedra around an edge multiply to one. -/
theorem prod_shape (w : T.Wedge) :
    ∏ k ∈ Finset.range (wedgePeriod h w),
      D.shape ((nextWedgePerm h ^ k) w).1 (wedgeType ((nextWedgePerm h ^ k) w)) = 1 := by
  obtain ⟨t, π⟩ := w
  obtain ⟨L, rfl⟩ := D.exists_lift t
  refine Eq.trans (Finset.prod_congr rfl fun k _ => ?_) (D.prod_period (L, π))
  rw [edgeShape_points]
  show _ = D.shape (D.wedge (D.turn^[k] (L, π))).1 _
  rw [D.wedge_turn_iterate]
  rfl

/-- The coordinate in polar form: its argument is the sum of the angles. -/
theorem coord_eq_exp (x : D.LiftedWedge) (i : ℕ) :
    D.coord x i = ‖D.coord x i‖ * exp (D.angle x i * Complex.I) := by
  induction i with
  | zero => simp [coord_zero, angle]
  | succ i ih =>
    rw [coord_succ, angle, Finset.sum_range_succ, norm_mul, ofReal_mul, ofReal_add, add_mul,
      exp_add]
    calc D.coord x i * edgeShape (D.points (D.turn^[i] x))
        = (‖D.coord x i‖ * exp (D.angle x i * Complex.I)) *
          (‖edgeShape (D.points (D.turn^[i] x))‖ *
            exp (arg (edgeShape (D.points (D.turn^[i] x))) * Complex.I)) := by
          rw [← ih, norm_mul_exp_arg_mul_I]
      _ = _ := by rw [angle]; ring

/-- The coordinates are not zero. -/
theorem norm_coord_pos (x : D.LiftedWedge) (i : ℕ) : 0 < ‖D.coord x i‖ := by
  rw [coord_eq_prod, norm_pos_iff]
  exact Finset.prod_ne_zero_iff.2 fun k _ => edgeShape_ne_zero (D.points_injective _)

/-- The imaginary part of a coordinate. -/
theorem coord_im (x : D.LiftedWedge) (i : ℕ) :
    (D.coord x i).im = ‖D.coord x i‖ * Real.sin (D.angle x i) := by
  conv_lhs => rw [D.coord_eq_exp x i]
  simp [exp_ofReal_mul_I_im]

/-- The real part of a coordinate. -/
theorem coord_re (x : D.LiftedWedge) (i : ℕ) :
    (D.coord x i).re = ‖D.coord x i‖ * Real.cos (D.angle x i) := by
  conv_lhs => rw [D.coord_eq_exp x i]
  simp [exp_ofReal_mul_I_re]

/-- The partial sums of the angles increase. -/
theorem angle_mono (x : D.LiftedWedge) {i j : ℕ} (hij : i ≤ j) : D.angle x i ≤ D.angle x j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) fun k _ _ =>
    arg_nonneg_iff.2 (D.im_nonneg _ _ (D.turn^[k] x).2.2)

/-- The partial sums of the angles are not negative. -/
theorem angle_nonneg (x : D.LiftedWedge) (i : ℕ) : 0 ≤ D.angle x i :=
  Finset.sum_nonneg fun k _ => arg_nonneg_iff.2 (D.im_nonneg _ _ (D.turn^[k] x).2.2)

/-- The angles around a whole edge, read in the tetrahedra. -/
theorem angle_period (x : D.LiftedWedge) :
    D.angle x (wedgePeriod h (D.wedge x)) =
      ∑ t, ∑ j, (T.edgeCount (edgeAtWedge (D.wedge x)) t j : ℝ) * arg (D.shape t j) := by
  rw [← sum_cycle_eq h (fun t j => arg (D.shape t j)), sum_wedgeCycle, angle]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [edgeShape_points, ← wedge_turn_iterate]
  rfl

end LiftSystem

end SpineCalculus

end
