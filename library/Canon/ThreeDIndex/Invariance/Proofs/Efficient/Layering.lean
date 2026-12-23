/-
Layered flat tetrahedra: the angles reach every tetrahedron.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Efficient.Criterion
import Canon.ThreeDIndex.Invariance.Proofs.Efficient.LiftSystem

/-!
# Layerings on a 2-cell between two cells

Lifts are laid on the exposed sides over a 2-cell `P ∩ P'`, starting from the solid lifts in `P`.
A stage records the lifts below, the exposed sides, that a fixed vertex `o` of `P` off the 2-cell
is on the inner side of each of them, and that backwards around each of their edges the lifts below
reach a positive angle.  A new flat lift then has angle `π` at the edge of its two bottom sides, so
the lifts around that edge are, apart from it, the ones between the two bottom sides: they are all
below.

## Main results

* `SpineCalculus.LiftSystem.IsStage.step`: laying a lift gives the next stage.
* `SpineCalculus.LiftSystem.IsStage.posEdge_of_step`: the edges of the new lift carry some
  positive angle.
* `SpineCalculus.LiftSystem.IsStage.forced_of_step`: the new lift is forced by those below it.
-/

noncomputable section

open Complex Hyperbolic Function TuraevViro TuraevViro.GluedTetrahedra
open scoped OnePoint

namespace SpineCalculus

/-- Two different cells are weakly separated by a linear form on Hermitian matrices that vanishes
at a vertex of the first exactly when it is one of the second, and the first is not inside the
second. -/
def CellsSeparated (C : Set (Set (OnePoint ℂ))) : Prop :=
  ∀ P ∈ C, ∀ Q ∈ C, P ≠ Q → ∃ L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ,
    (∀ p ∈ P, 0 ≤ L (idealPointMatrix p)) ∧
      (∀ p ∈ P, L (idealPointMatrix p) = 0 ↔ p ∈ Q) ∧ ∃ p ∈ P, p ∉ Q

/-- An even ordering with given last two entries. -/
theorem exists_even_ordering_last (a a' : Fin 4) (h : a ≠ a') :
    ∃ π : Equiv.Perm (Fin 4), Equiv.Perm.sign π = 1 ∧ π 2 = a ∧ π 3 = a' := by
  revert h
  revert a a'
  decide +kernel

/-- The label with negative imaginary part keeps it in every even ordering. -/
theorem im_edgeShape_comp_neg {p : Fin 4 → OnePoint ℂ} (hp : Injective p)
    (π : Equiv.Perm (Fin 4)) (hπ : Equiv.Perm.sign π = 1) (h : (edgeShape p).im < 0) :
    (edgeShape (p ∘ π)).im < 0 := by
  rcases lt_trichotomy (edgeShape (p ∘ π)).im 0 with h' | h' | h'
  · exact h'
  · exact absurd ((im_edgeShape_comp_eq_zero_iff hp π).1 h') h.ne
  · exact absurd ((im_edgeShape_comp_pos_iff hp π hπ).1 h') h.not_gt

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {h : T.IsOrientedIdeal}

namespace LiftSystem

variable (D : LiftSystem T h)

/-- Every lift is solid in one of the cells or lies over the intersection of two. -/
def IsPlaced (C : Set (Set (OnePoint ℂ))) : Prop :=
  ∀ L : D.Lifted, (∃ P ∈ C, Set.range (D.vert L) ⊆ P ∧ IsPositiveTetrahedron (D.vert L)) ∨
    ∃ P ∈ C, ∃ Q ∈ C, P ≠ Q ∧ Set.range (D.vert L) ⊆ P ∩ Q

/-- Some tetrahedron has a positive angle at the edge `e`. -/
def PosEdge (e : T.Edge) : Prop :=
  ∃ w : T.Wedge, edgeAtWedge w = e ∧ 0 < arg (D.shape w.1 (wedgeType w))

/-- The angles in units of `π`. -/
def unitAngle (t : T.Tet) (j : Fin 3) : ℝ :=
  arg (D.shape t j) / Real.pi

/-- A stage of a layering over `P ∩ P'`, with exposed sides `X` and lifts `B` below them. -/
structure IsStage (P P' : Set (OnePoint ℂ)) (o : OnePoint ℂ) (X : Set (D.Lifted × Fin 4))
    (B : Set D.Lifted) : Prop where
  solid : ∀ L, Set.range (D.vert L) ⊆ P → IsPositiveTetrahedron (D.vert L) → L ∈ B
  sub : ∀ L ∈ B, Set.range (D.vert L) ⊆ P
  below : ∀ s ∈ X, s.1 ∈ B
  side : ∀ s ∈ X, (∀ a, a ≠ s.2 → D.vert s.1 a ∈ P ∩ P') ∧
    0 < (edgeShape (update (D.vert s.1) s.2 o)).im
  back : ∀ x : D.LiftedWedge, (x.1, x.2.1 2) ∈ X → ∃ (d : D.LiftedWedge) (m : ℕ),
    D.turn^[m] d = x ∧ (∀ i ≤ m, (D.turn^[i] d).1 ∈ B) ∧ 0 < arg (edgeShape (D.points d))
  closed : ∀ L ∈ B, ∀ b, (∀ a, a ≠ b → D.vert L a ∈ P ∩ P') → D.nb L b ∈ B ∨ (L, b) ∈ X

/-- Every lifted wedge follows another, across the side opposite to its fourth vertex. -/
theorem exists_prev (x : D.LiftedWedge) :
    ∃ y, D.turn y = x ∧ y.1 = D.nb x.1 (x.2.1 3) ∧
      y.2.1 2 = (T.neighbourSide (D.tet x.1) (x.2.1 3)).2 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (wedgePeriod_pos h (D.wedge x)).ne'
  have hy : D.turn (D.turn^[n] x) = x := by
    rw [← iterate_succ_apply' D.turn n x, show n.succ = wedgePeriod h (D.wedge x) from hn.symm]
    exact D.turn_iterate_period x
  set y := D.turn^[n] x
  refine ⟨y, hy, ?_⟩
  have h3 := nextWedge_three h (D.wedge y)
  have hw : D.wedge x = nextWedgePerm h (D.wedge y) := by rw [← D.wedge_turn, hy]
  have hside : (D.tet x.1, x.2.1 3) = T.neighbourSide (D.tet y.1) (y.2.1 2) :=
    (congrArg (fun w : T.Wedge => (w.1, w.2.1 3)) hw).trans h3
  have hback : T.neighbourSide (D.tet x.1) (x.2.1 3) = (D.tet y.1, y.2.1 2) := by
    rw [show D.tet x.1 = (T.neighbourSide (D.tet y.1) (y.2.1 2)).1 from congrArg Prod.fst hside,
      show x.2.1 3 = (T.neighbourSide (D.tet y.1) (y.2.1 2)).2 from congrArg Prod.snd hside]
    exact T.neighbourSide_neighbourSide _ _
  refine ⟨?_, (congrArg Prod.snd hback).symm⟩
  rw [show x.2.1 3 = (T.neighbourSide (D.tet y.1) (y.2.1 2)).2 from congrArg Prod.snd hside,
    show x.1 = D.nb y.1 (y.2.1 2) from (congrArg Prod.fst hy).symm]
  exact (D.nb_nb _ _).symm

/-- The first point has coordinate one. -/
theorem coordOf_self (x : D.LiftedWedge) : D.coordOf x (D.points x 2) = 1 := D.coord_zero x

/-- The label of the side that a wedge enters, seen from a point. -/
theorem update_three_eq_coordOf (x : D.LiftedWedge) (p : OnePoint ℂ) :
    update (D.points x) 3 p = ![D.points x 0, D.points x 1, D.points x 2, p] := by
  funext j
  fin_cases j <;> simp

variable {D} {P P' : Set (OnePoint ℂ)} {C : Set (Set (OnePoint ℂ))} {o : OnePoint ℂ}
  {X : Set (D.Lifted × Fin 4)} {B : Set D.Lifted}

/-- Over a wedge whose first three points lie in `P ∩ P'`, the sign of the imaginary part of the
coordinate tells the sides of `P'` apart on `P`. -/
theorem im_coordOf_of_mem (hC : CellsSeparated C) (hP : P ∈ C) (hP' : P' ∈ C) (hne : P ≠ P')
    (ho : o ∈ P) (ho' : o ∉ P') (x : D.LiftedWedge) (hx : ∀ j, j ≠ 3 → D.points x j ∈ P ∩ P')
    {p : OnePoint ℂ} (hp : p ∈ P) (h0 : D.points x 0 ≠ p) (h1 : D.points x 1 ≠ p) :
    ((D.coordOf x p).im = 0 ↔ p ∈ P') ∧ 0 ≤ (D.coordOf x p).im * (D.coordOf x o).im := by
  obtain ⟨L, hpos, hzero, -⟩ := hC P hP P' hP' hne
  have hz : ∀ j, j ≠ 3 → L (idealPointMatrix (D.points x j)) = 0 := fun j hj =>
    (hzero _ (hx j hj).1).2 (hx j hj).2
  have hinj := D.points_injective x
  have hneo : ∀ j, j ≠ 3 → D.points x j ≠ o := fun j hj e => ho' (e ▸ (hx j hj).2)
  obtain ⟨β, hβ⟩ := exists_re_mul_eq_form L (x₀ := D.points x 2)
    (hinj.ne (show (0 : Fin 4) ≠ 1 by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
    (hz 0 (by decide)) (hz 1 (by decide))
  obtain ⟨s, hs, e⟩ := hβ (D.points x 2) (hinj.ne (by decide)) (hinj.ne (by decide))
  have hre : β.re = 0 := by
    rw [hz 2 (by decide), show edgeShape ![D.points x 0, D.points x 1, D.points x 2,
      D.points x 2] = 1 from D.coordOf_self x, mul_one] at e
    exact (mul_eq_zero.1 e.symm).resolve_left hs.ne'
  obtain ⟨so, hso, eo⟩ := hβ o (hneo 0 (by decide)) (hneo 1 (by decide))
  have hopos : 0 < L (idealPointMatrix o) :=
    lt_of_le_of_ne (hpos o ho) fun e' => ho' ((hzero o ho).1 e'.symm)
  rw [eo, mul_re, hre, zero_mul, zero_sub] at hopos
  obtain ⟨sp, hsp, ep⟩ := hβ p h0 h1
  rw [mul_re, hre, zero_mul, zero_sub] at ep
  have hk : β.im * (D.coordOf x o).im < 0 := by
    by_contra hge
    have := not_lt.1 hge
    change 0 < so * -(β.im * (D.coordOf x o).im) at hopos
    nlinarith
  have hβ0 : β.im ≠ 0 := fun e' => by simp [e'] at hk
  change L (idealPointMatrix p) = sp * -(β.im * (D.coordOf x p).im) at ep
  refine ⟨?_, ?_⟩
  · rw [← hzero p hp, ep]
    simp [hsp.ne', hβ0]
  · have h' := hpos p hp
    rw [ep] at h'
    have h'' : 0 ≤ -(β.im * (D.coordOf x p).im) := nonneg_of_mul_nonneg_right h' hsp
    by_contra hlt
    have hpq := not_le.1 hlt
    have hsq : 0 ≤ (β.im * (D.coordOf x p).im) * (β.im * (D.coordOf x o).im) :=
      mul_nonneg_of_nonpos_of_nonpos (neg_nonneg.1 h'') hk.le
    nlinarith [mul_pos (mul_self_pos.2 hβ0) (neg_pos.2 hpq)]

/-- No cell other than `P` contains the edge and a point of `P` off the plane through the edge and
two points of `P` on opposite sides of it. -/
theorem eq_of_crossing (hC : CellsSeparated C) (hP : P ∈ C) {Q : Set (OnePoint ℂ)} (hQ : Q ∈ C)
    (x : D.LiftedWedge) (hx : ∀ j, j ≠ 3 → D.points x j ∈ P) (h0 : D.points x 0 ∈ Q)
    (h1 : D.points x 1 ∈ Q) {p q : OnePoint ℂ} (hp : p ∈ P) (hp0 : D.points x 0 ≠ p)
    (hp1 : D.points x 1 ≠ p) (hpre : (D.coordOf x p).re < 0) (hpim : (D.coordOf x p).im = 0)
    (hq : q ∈ P) (hqQ : q ∈ Q) (hq0 : D.points x 0 ≠ q) (hq1 : D.points x 1 ≠ q)
    (hqim : (D.coordOf x q).im ≠ 0) : Q = P := by
  by_contra hne
  obtain ⟨L, hpos, hzero, r, hr, hr'⟩ := hC P hP Q hQ (Ne.symm hne)
  have hinj := D.points_injective x
  obtain ⟨β, hβ⟩ := exists_re_mul_eq_form L (x₀ := D.points x 2)
    (hinj.ne (show (0 : Fin 4) ≠ 1 by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
    ((hzero _ (hx 0 (by decide))).2 h0) ((hzero _ (hx 1 (by decide))).2 h1)
  obtain ⟨s, hs, e⟩ := hβ (D.points x 2) (hinj.ne (by decide)) (hinj.ne (by decide))
  rw [show edgeShape ![D.points x 0, D.points x 1, D.points x 2,
    D.points x 2] = 1 from D.coordOf_self x, mul_one] at e
  have hre1 : 0 ≤ β.re := nonneg_of_mul_nonneg_right (e ▸ hpos _ (hx 2 (by decide))) hs
  obtain ⟨sp, hsp, ep⟩ := hβ p hp0 hp1
  change L (idealPointMatrix p) = sp * (β * D.coordOf x p).re at ep
  rw [mul_re, hpim, mul_zero, sub_zero] at ep
  have hre2 : 0 ≤ β.re * (D.coordOf x p).re := nonneg_of_mul_nonneg_right (ep ▸ hpos p hp) hsp
  have hre : β.re = 0 := le_antisymm (by nlinarith) hre1
  obtain ⟨sq, hsq, eq⟩ := hβ q hq0 hq1
  rw [(hzero q hq).2 hqQ, mul_re, hre, zero_mul, zero_sub] at eq
  change 0 = sq * -(β.im * (D.coordOf x q).im) at eq
  have him : β.im = 0 := by
    simpa [hsq.ne', hqim] using eq.symm
  have hr0 : D.points x 0 ≠ r := fun e' => hr' (e' ▸ h0)
  have hr1 : D.points x 1 ≠ r := fun e' => hr' (e' ▸ h1)
  obtain ⟨sr, -, er⟩ := hβ r hr0 hr1
  rw [mul_re, hre, him, zero_mul, zero_mul, sub_zero, mul_zero] at er
  exact hr' ((hzero r hr).1 er)

/-- The lifts around the edge of the two bottom sides of a flat lift, apart from it, are below. -/
theorem IsStage.arc_mem (hst : D.IsStage P P' o X B) (hC : CellsSeparated C) (hP : P ∈ C)
    (hP' : P' ∈ C) (hne : P ≠ P') (hplaced : D.IsPlaced C) (ho : o ∈ P) (ho' : o ∉ P')
    (hsum : ∀ z : D.LiftedWedge, D.angle z (wedgePeriod h (D.wedge z)) = 2 * Real.pi)
    (x y : D.LiftedWedge) (hxF : Set.range (D.vert x.1) ⊆ P ∩ P')
    (hflat : arg (edgeShape (D.points x)) = Real.pi)
    (hs : ((D.turn x).1, (D.turn x).2.1 3) ∈ X) (hy : D.turn y = x)
    (hs' : (y.1, y.2.1 2) ∈ X) :
    ∀ i, i + 1 < wedgePeriod h (D.wedge (D.turn x)) → (D.turn^[i] (D.turn x)).1 ∈ B := by
  set z := D.turn x with hz
  set n := wedgePeriod h (D.wedge z) with hn
  have hper : D.turn^[n] z = z := D.turn_iterate_period z
  obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (wedgePeriod_pos h (D.wedge z)).ne'
  change n = n' + 1 at hn'
  have hxi : D.turn^[n'] z = x := by
    apply D.turn_injective
    rw [← iterate_succ_apply' D.turn n' z, show n'.succ = n from hn'.symm, hper]
  have hlast : D.angle z n' = Real.pi := by
    have := hsum z
    rw [← hn, hn', angle, Finset.sum_range_succ, hxi, hflat] at this
    change D.angle z n' + Real.pi = 2 * Real.pi at this
    linarith
  obtain ⟨n'', rfl⟩ : ∃ n'', n' = n'' + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun e => ?_
    rw [e, angle, Finset.sum_range_zero] at hlast
    exact Real.pi_pos.ne hlast
  have hyi : D.turn^[n''] z = y := by
    apply D.turn_injective
    rw [← iterate_succ_apply' D.turn n'' z, hy]
    exact hxi
  obtain ⟨d, m, hd, hchain, hdpos⟩ := hst.back y hs'
  intro i hi
  by_cases hm : n'' ≤ m
  · have e : D.turn^[m - n''] d = z := by
      apply D.turn_injective.iterate n''
      rw [← iterate_add_apply, Nat.add_sub_cancel' hm, hd, hyi]
    rw [← e, ← iterate_add_apply]
    exact hchain _ (by omega)
  -- `d` is the `k`-th lift, and the angles before it sum to less than `π`
  set k := n'' - m with hk
  have hkd : D.turn^[k] z = d := by
    apply D.turn_injective.iterate m
    rw [← iterate_add_apply, show m + k = n'' by omega, hd, hyi]
  have hklt : D.angle z k < Real.pi := by
    have h1 := D.angle_mono z (show k + 1 ≤ n'' + 1 by omega)
    rw [hlast, angle, Finset.sum_range_succ, hkd] at h1
    change D.angle z k + _ ≤ _ at h1
    linarith
  have hzside := hst.side _ hs
  have hzinj : Injective (update (D.vert z.1) (z.2.1 3) o) := by
    intro u v huv
    by_cases hu : u = z.2.1 3 <;> by_cases hv : v = z.2.1 3
    · exact hu.trans hv.symm
    · simp only [hu, update_self, update_of_ne hv] at huv
      exact absurd (huv ▸ (hzside.1 v hv).2) ho'
    · simp only [hv, update_self, update_of_ne hu] at huv
      exact absurd (huv.symm ▸ (hzside.1 u hu).2) ho'
    · simp only [update_of_ne hu, update_of_ne hv] at huv
      exact D.injective_vert _ huv
  have hzo : 0 < (D.coordOf z o).im := by
    rw [coordOf, ← D.update_three_eq_coordOf, points,
      ← update_comp_eq_of_injective _ z.2.1.injective]
    exact (im_edgeShape_comp_pos_iff hzinj _ z.2.2).2 hzside.2
  have hz3 : ∀ j, j ≠ 3 → D.points z j ∈ P ∩ P' := fun j hj =>
    hzside.1 _ (z.2.1.injective.ne hj)
  have hupto : ∀ j ≤ k, (D.turn^[j] z).1 ∈ B := by
    intro j
    induction j with
    | zero => exact fun _ => hst.below _ hs
    | succ j ih =>
      intro hj
      have hjB := ih (by omega)
      set w := D.turn^[j] z with hw
      set v := D.turn^[j + 1] z with hv
      have hvw : v = D.turn w := iterate_succ_apply' D.turn j z
      obtain ⟨hw0, hw1⟩ := D.points_turn_iterate z j
      obtain ⟨hv0, hv1⟩ := D.points_turn_iterate z (j + 1)
      have hv2 : D.points v 2 = D.points w 3 := by rw [hvw]; exact (D.points_turn w).2.2
      have hinjv := D.points_injective v
      have hqP : D.points v 2 ∈ P := hv2 ▸ hst.sub _ hjB ⟨_, rfl⟩
      have hq0 : D.points z 0 ≠ D.points v 2 := hv0 ▸ hinjv.ne (by decide)
      have hq1 : D.points z 1 ≠ D.points v 2 := hv1 ▸ hinjv.ne (by decide)
      have hθ : D.angle z (j + 1) < Real.pi := (D.angle_mono z hj).trans_lt hklt
      rcases (D.angle_nonneg z (j + 1)).eq_or_lt with h0 | h0
      · -- the side opposite to the third vertex of `w` lies over the 2-cell
        have him : (D.coordOf z (D.points v 2)).im = 0 := by
          show (D.coord z (j + 1)).im = 0
          rw [D.coord_im, ← h0, Real.sin_zero, mul_zero]
        have hre : 0 < (D.coord z (j + 1)).re := by
          rw [D.coord_re, ← h0, Real.cos_zero, mul_one]
          exact D.norm_coord_pos z _
        have hqP' := (im_coordOf_of_mem hC hP hP' hne ho ho' z hz3 hqP hq0 hq1).1.1 him
        have hside : ∀ a, a ≠ w.2.1 2 → D.vert w.1 a ∈ P ∩ P' := by
          intro a ha
          obtain ⟨l, rfl⟩ := w.2.1.surjective a
          fin_cases l
          · exact (show D.points w 0 ∈ _ from hw0 ▸ hz3 0 (by decide))
          · exact (show D.points w 1 ∈ _ from hw1 ▸ hz3 1 (by decide))
          · exact absurd rfl ha
          · exact (show D.points w 3 ∈ _ from hv2 ▸ ⟨hqP, hqP'⟩)
        refine (hst.closed _ hjB _ hside).elim (fun hh => by rwa [hvw]) fun hh => ?_
        have hfront : 0 < (edgeShape (update (D.points w) 2 o)).im := by
          have hinj' : Injective (update (D.vert w.1) (w.2.1 2) o) := by
            intro u u' huv
            by_cases hu : u = w.2.1 2 <;> by_cases hu' : u' = w.2.1 2
            · exact hu.trans hu'.symm
            · simp only [hu, update_self, update_of_ne hu'] at huv
              exact absurd (huv ▸ (hside u' hu').2) ho'
            · simp only [hu', update_self, update_of_ne hu] at huv
              exact absurd (huv.symm ▸ (hside u hu).2) ho'
            · simp only [update_of_ne hu, update_of_ne hu'] at huv
              exact D.injective_vert _ huv
          rw [points, ← update_comp_eq_of_injective _ w.2.1.injective]
          exact (im_edgeShape_comp_pos_iff hinj' _ w.2.2).2 (hst.side _ hh).2
        exfalso
        have hne' : ∀ l, o ≠ D.points w l ∨ l = 2 := fun l => by
          rcases eq_or_ne l 2 with hl | hl
          · exact Or.inr hl
          · exact Or.inl fun e => ho' (e ▸ (hside _ (w.2.1.injective.ne hl)).2)
        have hmul : D.coord z (j + 1) = D.coordOf z o * edgeShape (update (D.points w) 2 o) := by
          have hu : update (D.points w) 2 o = ![D.points z 0, D.points z 1, o, D.points v 2] := by
            funext l
            fin_cases l <;> simp [hw, hw0, hw1, hv2]
          rw [hu]
          exact (edgeShape_cocycle (hw0 ▸ ((hne' 0).resolve_right (by decide)).symm)
            (hw1 ▸ ((hne' 1).resolve_right (by decide)).symm)).symm
        have hcoord : (D.coord z (j + 1)).im = 0 := him
        rw [hmul, mul_im] at hcoord
        rw [hmul, mul_re] at hre
        set A := (D.coordOf z o).re
        set c := (edgeShape (update (D.points w) 2 o)).re
        set e := (edgeShape (update (D.points w) 2 o)).im
        set K := (D.coordOf z o).im
        have hkey : (A * c - K * e) * e = -(K * c ^ 2) - K * (e * e) := by
          linear_combination c * hcoord
        nlinarith [mul_pos hre hfront, mul_pos hzo (mul_pos hfront hfront),
          mul_nonneg hzo.le (sq_nonneg c)]
      · -- a third vertex off the plane keeps the lift in `P`
        have him : (D.coordOf z (D.points v 2)).im ≠ 0 := by
          show (D.coord z (j + 1)).im ≠ 0
          rw [D.coord_im]
          exact (mul_pos (D.norm_coord_pos z _) (Real.sin_pos_of_pos_of_lt_pi h0 hθ)).ne'
        have hp : D.coord z (n'' + 1) = D.coordOf z (D.points x 2) := by rw [coord, hxi]
        have hpre : (D.coordOf z (D.points x 2)).re < 0 := by
          rw [← hp, D.coord_re, hlast, Real.cos_pi, mul_neg_one, neg_lt_zero]
          exact D.norm_coord_pos z _
        have hpim : (D.coordOf z (D.points x 2)).im = 0 := by
          rw [← hp, D.coord_im, hlast, Real.sin_pi, mul_zero]
        obtain ⟨hx0, hx1⟩ := hxi ▸ D.points_turn_iterate z (n'' + 1)
        have hinjx := D.points_injective x
        have key : ∀ Q ∈ C, Set.range (D.vert v.1) ⊆ Q → Q = P := fun Q hQ hv' =>
          eq_of_crossing hC hP hQ z (fun l hl => (hz3 l hl).1) (hv0 ▸ hv' ⟨_, rfl⟩)
            (hv1 ▸ hv' ⟨_, rfl⟩) (hxF ⟨_, rfl⟩).1 (hx0 ▸ hinjx.ne (by decide))
            (hx1 ▸ hinjx.ne (by decide)) hpre hpim hqP (hv' ⟨_, rfl⟩) hq0 hq1 him
        rcases hplaced v.1 with ⟨Q, hQ, hv', hvpos⟩ | ⟨Q, hQ, Q', hQ', hQQ, hv'⟩
        · exact hst.solid _ (key Q hQ hv' ▸ hv') hvpos
        · exact absurd ((key Q hQ (hv'.trans Set.inter_subset_left)).trans
            (key Q' hQ' (hv'.trans Set.inter_subset_right)).symm) hQQ
  by_cases hik : i ≤ k
  · exact hupto i hik
  · rw [show D.turn^[i] z = D.turn^[i - k] d by
      rw [← hkd, ← iterate_add_apply, Nat.sub_add_cancel (not_le.1 hik).le]]
    exact hchain _ (by omega)

/-- The data of a lift laid on two exposed sides: the side of the new lift at `a` is glued to `s`,
that at `a'` to `s'`, and its vertices are in the 2-cell. -/
structure IsLaidOn (P P' : Set (OnePoint ℂ)) (X : Set (D.Lifted × Fin 4)) (L : D.Lifted)
    (a a' : Fin 4) (s s' : D.Lifted × Fin 4) : Prop where
  mem : s ∈ X
  mem' : s' ∈ X
  ne : a ≠ a'
  nb_eq : D.nb s.1 s.2 = L
  apex : (T.neighbourSide (D.tet s.1) s.2).2 = a
  nb_eq' : D.nb s'.1 s'.2 = L
  apex' : (T.neighbourSide (D.tet s'.1) s'.2).2 = a'
  range_sub : Set.range (D.vert L) ⊆ P ∩ P'

variable {L : D.Lifted} {a a' : Fin 4} {s s' : D.Lifted × Fin 4}

/-- Across the side at `a` lies `s`. -/
theorem IsLaidOn.nb_apex (hl : IsLaidOn P P' X L a a' s s') :
    D.nb L a = s.1 ∧ (T.neighbourSide (D.tet L) a).2 = s.2 := by
  rw [← hl.nb_eq, ← hl.apex]
  refine ⟨D.nb_nb _ _, ?_⟩
  rw [D.tet_nb, T.neighbourSide_neighbourSide]

/-- The sides at `a` and `a'` play the same part. -/
theorem IsLaidOn.symm (hl : IsLaidOn P P' X L a a' s s') : IsLaidOn P P' X L a' a s' s :=
  ⟨hl.mem', hl.mem, hl.ne.symm, hl.nb_eq', hl.apex', hl.nb_eq, hl.apex, hl.range_sub⟩

/-- The new lift has `o` behind the side glued to an exposed one. -/
theorem IsLaidOn.im_neg (hl : IsLaidOn P P' X L a a' s s') (hst : D.IsStage P P' o X B)
    (ho' : o ∉ P') : (edgeShape (update (D.vert L) a o)).im < 0 := by
  have hside := hst.side _ hl.mem
  set g := T.gluingPerm (D.tet s.1) s.2
  have hga : g s.2 = a := (T.gluingPerm_apply_self _ _).trans hl.apex
  have he : update (D.vert s.1) s.2 o = update (D.vert L) a o ∘ g := by
    funext u
    rcases eq_or_ne u s.2 with rfl | hu
    · simp [hga]
    · rw [update_of_ne hu, comp_apply, update_of_ne (hga ▸ g.injective.ne hu), ← hl.nb_eq]
      exact (D.vert_nb _ _ _ hu).symm
  have hinj : Injective (update (D.vert L) a o) := by
    intro u v huv
    by_cases hu : u = a <;> by_cases hv : v = a
    · exact hu.trans hv.symm
    · simp only [hu, update_self, update_of_ne hv] at huv
      exact absurd (huv ▸ (hl.range_sub ⟨v, rfl⟩).2) ho'
    · simp only [hv, update_self, update_of_ne hu] at huv
      exact absurd (huv.symm ▸ (hl.range_sub ⟨u, rfl⟩).2) ho'
    · simp only [update_of_ne hu, update_of_ne hv] at huv
      exact D.injective_vert _ huv
  have hp := (hinj.comp g.injective)
  have := im_edgeShape_comp_neg_iff hp g⁻¹
    (by rw [Equiv.Perm.sign_inv]; exact h.sign_gluingPerm _ _)
  rw [show (update (D.vert L) a o ∘ g) ∘ ⇑g⁻¹ = update (D.vert L) a o by
    funext u; simp] at this
  exact this.2 (he ▸ hside.2)

/-- The new lift at its bottom edge: it is flat, with angle `π` there, and `o` is in front of its
two other sides. -/
theorem IsLaidOn.exists_bottom (hl : IsLaidOn P P' X L a a' s s') (hst : D.IsStage P P' o X B)
    (hC : CellsSeparated C) (hP : P ∈ C) (hP' : P' ∈ C) (hne : P ≠ P') (ho : o ∈ P)
    (ho' : o ∉ P') :
    ∃ x : D.LiftedWedge, x.1 = L ∧ x.2.1 2 = a ∧ x.2.1 3 = a' ∧
      arg (edgeShape (D.points x)) = Real.pi ∧
      ∀ c, c ≠ a → c ≠ a' → 0 < (edgeShape (update (D.vert L) c o)).im := by
  obtain ⟨π, hπ, h2, h3⟩ := exists_even_ordering_last a a' hl.ne
  set x : D.LiftedWedge := (L, ⟨π, hπ⟩)
  have hnot : ∀ u, o ≠ D.vert L u := fun u e => ho' (e ▸ (hl.range_sub ⟨u, rfl⟩).2)
  have hinj : ∀ c, Injective (update (D.vert L) c o) := fun c u v huv => by
    by_cases hu : u = c <;> by_cases hv : v = c
    · exact hu.trans hv.symm
    · simp only [hu, update_self, update_of_ne hv] at huv
      exact absurd huv (hnot v)
    · simp only [hv, update_self, update_of_ne hu] at huv
      exact absurd huv.symm (hnot u)
    · simp only [update_of_ne hu, update_of_ne hv] at huv
      exact D.injective_vert _ huv
  have hp := D.points_injective x
  have hflat : (edgeShape (D.points x)).im = 0 := by
    have := (im_coordOf_of_mem hC hP hP' hne ho ho' x (fun j _ => hl.range_sub ⟨_, rfl⟩)
      (hl.range_sub ⟨π 3, rfl⟩).1 (hp.ne (show (0 : Fin 4) ≠ 3 by decide))
      (hp.ne (show (1 : Fin 4) ≠ 3 by decide))).1.2 (hl.range_sub ⟨π 3, rfl⟩).2
    rwa [coordOf, show ![D.points x 0, D.points x 1, D.points x 2, D.vert L (π 3)] = D.points x by
      funext j; fin_cases j <;> rfl] at this
  have hb : ∀ l, (l = 2 ∨ l = 3) → (edgeShape (update (D.points x) l o)).im < 0 := by
    intro l hl'
    rw [points, ← update_comp_eq_of_injective _ π.injective]
    refine im_edgeShape_comp_neg (hinj _) π hπ ?_
    rcases hl' with rfl | rfl
    · exact h2 ▸ hl.im_neg hst ho'
    · exact h3 ▸ hl.symm.im_neg hst ho'
  obtain ⟨hneg, htop3, htop2⟩ := update_im_pos_of_behind hp (fun i => hnot _) hflat
    (hb 2 (Or.inl rfl)) (hb 3 (Or.inr rfl))
  refine ⟨x, rfl, h2, h3, arg_eq_pi_iff.2 ⟨hneg, hflat⟩, fun c hca hca' => ?_⟩
  set k : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hk : ⇑k = ![2, 3, 0, 1] := by decide +kernel
  have hπk : Equiv.Perm.sign (π * k) = 1 := by
    rw [Equiv.Perm.sign_mul, hπ, one_mul]; decide
  have hc : ∀ l, 0 < (edgeShape (update (D.points x ∘ ![2, 3, 0, 1]) l o)).im →
      0 < (edgeShape (update (D.vert L) ((π * k) l) o)).im := by
    intro l hh
    rw [← hk, points, comp_assoc, ← Equiv.Perm.coe_mul,
      ← update_comp_eq_of_injective _ (π * k).injective] at hh
    exact (im_edgeShape_comp_pos_iff (hinj _) _ hπk).1 hh
  obtain ⟨l, rfl⟩ := π.surjective c
  rw [← h2] at hca
  rw [← h3] at hca'
  fin_cases l
  · simpa [k, Equiv.Perm.mul_apply, show Equiv.swap (0 : Fin 4) 2 (Equiv.swap 1 3 2) = 0 by decide]
      using hc 2 htop2
  · simpa [k, Equiv.Perm.mul_apply, show Equiv.swap (0 : Fin 4) 2 1 = 1 by decide] using hc 3 htop3
  · exact absurd rfl hca
  · exact absurd rfl hca'

/-- Laying a lift gives the next stage. -/
theorem IsStage.step (hst : D.IsStage P P' o X B) (hl : IsLaidOn P P' X L a a' s s')
    (hC : CellsSeparated C) (hP : P ∈ C) (hP' : P' ∈ C) (hne : P ≠ P') (ho : o ∈ P)
    (ho' : o ∉ P') :
    D.IsStage P P' o ((X \ {s, s'}) ∪ {x | x.1 = L ∧ x.2 ≠ a ∧ x.2 ≠ a'}) (insert L B) := by
  obtain ⟨x, hxL, hx2, hx3, hxπ, hfront⟩ := hl.exists_bottom hst hC hP hP' hne ho ho'
  refine ⟨fun M' h1 h2 => Or.inr (hst.solid M' h1 h2), ?_, ?_, ?_, ?_, ?_⟩
  · rintro M' (rfl | hM)
    · exact hl.range_sub.trans Set.inter_subset_left
    · exact hst.sub _ hM
  · rintro t (⟨ht, -⟩ | ⟨ht, -, -⟩)
    · exact Or.inr (hst.below _ ht)
    · exact Or.inl ht
  · rintro ⟨M', b⟩ (⟨ht, -⟩ | ⟨rfl, hta, hta'⟩)
    · exact hst.side _ ht
    · exact ⟨fun u _ => hl.range_sub ⟨u, rfl⟩, hfront _ hta hta'⟩
  · intro w hw
    rcases hw with ⟨ht, -⟩ | ⟨hw1, hw2, hw2'⟩
    · obtain ⟨d, m, hd, hch, hpos⟩ := hst.back w ht
      exact ⟨d, m, hd, fun i hi => Or.inr (hch i hi), hpos⟩
    · by_cases htop : w.2.1 3 ≠ a ∧ w.2.1 3 ≠ a'
      · refine ⟨w, 0, rfl, fun i hi => ?_, ?_⟩
        · obtain rfl := Nat.le_zero.1 hi
          exact Or.inl hw1
        · have ht : wedgeType (D.wedge w) = wedgeType (D.wedge x) := by
            have key : ∀ π π' : Equiv.Perm (Fin 4), π 2 ≠ π' 2 → π 2 ≠ π' 3 → π 3 ≠ π' 2 →
                π 3 ≠ π' 3 →
                (leadingEdge π).parameterIndex = (leadingEdge π').parameterIndex := by
              decide +kernel
            exact key _ _ (hx2.symm ▸ hw2) (hx3.symm ▸ hw2') (hx2.symm ▸ htop.1)
              (hx3.symm ▸ htop.2)
          rw [edgeShape_points, ht, show D.tet w.1 = D.tet x.1 by rw [hxL, show w.1 = L from hw1],
            ← edgeShape_points, hxπ]
          exact Real.pi_pos
      · obtain ⟨y, hy, hy1, hy2⟩ := D.exists_prev w
        have hyX : (y.1, y.2.1 2) ∈ X := by
          rw [show w.1 = L from hw1] at hy1 hy2
          rw [not_and_or, not_not, not_not] at htop
          rcases htop with e | e
          · rw [hy1, hy2, e, hl.nb_apex.1, hl.nb_apex.2]
            exact hl.mem
          · rw [hy1, hy2, e, hl.symm.nb_apex.1, hl.symm.nb_apex.2]
            exact hl.mem'
        obtain ⟨d, m, hd, hch, hpos⟩ := hst.back y hyX
        refine ⟨d, m + 1, by rw [iterate_succ_apply', hd, hy], fun i hi => ?_, hpos⟩
        rcases Nat.lt_or_ge i (m + 1) with hi' | hi'
        · exact Or.inr (hch i (by omega))
        · obtain rfl : i = m + 1 := le_antisymm hi hi'
          rw [iterate_succ_apply', hd, hy]
          exact Or.inl hw1
  · rintro M' (rfl | hM) b hb
    · by_cases hba : b = a
      · subst hba
        exact Or.inl (Or.inr (hl.nb_apex.1 ▸ hst.below _ hl.mem))
      · by_cases hba' : b = a'
        · subst hba'
          exact Or.inl (Or.inr (hl.symm.nb_apex.1 ▸ hst.below _ hl.mem'))
        · exact Or.inr (Or.inr ⟨rfl, hba, hba'⟩)
    · rcases hst.closed _ hM b hb with hh | hh
      · exact Or.inl (Or.inr hh)
      · by_cases hss : (M', b) ∈ ({s, s'} : Set (D.Lifted × Fin 4))
        · rcases hss with e | e
          · refine Or.inl (Or.inl ?_)
            rw [← hl.nb_eq, ← e]
          · refine Or.inl (Or.inl ?_)
            rw [← hl.nb_eq', ← (e : (M', b) = s')]
        · exact Or.inr (Or.inl ⟨hh, hss⟩)

/-- The edges of a new lift carry positive angles. -/
theorem IsStage.posEdge_of_step (hst : D.IsStage P P' o X B)
    (hl : IsLaidOn P P' X L a a' s s') (hC : CellsSeparated C) (hP : P ∈ C) (hP' : P' ∈ C)
    (hne : P ≠ P') (ho : o ∈ P) (ho' : o ∉ P') (w : D.LiftedWedge) (hw : w.1 = L) :
    D.PosEdge (edgeAtWedge (D.wedge w)) := by
  obtain ⟨x, hxL, hx2, hx3, hxπ, -⟩ := hl.exists_bottom hst hC hP hP' hne ho ho'
  by_cases hbot : edgeAtWedge (D.wedge w) = edgeAtWedge (D.wedge x)
  · refine ⟨D.wedge x, hbot.symm, ?_⟩
    show 0 < arg (D.shape (D.tet x.1) (wedgeType (D.wedge x)))
    rw [← edgeShape_points, hxπ]
    exact Real.pi_pos
  have key : ∀ π ρ : Equiv.Perm (Fin 4), Equiv.Perm.sign π = 1 → Equiv.Perm.sign ρ = 1 →
      leadingEdge π = leadingEdge ρ ∨
      ∃ τ : Equiv.Perm (Fin 4), Equiv.Perm.sign τ = 1 ∧ leadingEdge τ = leadingEdge π ∧
        τ 2 ≠ ρ 2 ∧ τ 2 ≠ ρ 3 := by
    decide +kernel
  obtain ⟨τ, hτ, hlead, hτ2, hτ2'⟩ : ∃ τ : Equiv.Perm (Fin 4), Equiv.Perm.sign τ = 1 ∧
      leadingEdge τ = leadingEdge w.2.1 ∧ τ 2 ≠ x.2.1 2 ∧ τ 2 ≠ x.2.1 3 := by
    refine (key w.2.1 x.2.1 w.2.2 x.2.2).resolve_left fun e => hbot ?_
    show T.edge (D.tet w.1) (leadingEdge w.2.1) = T.edge (D.tet x.1) (leadingEdge x.2.1)
    rw [hw, hxL, e]
  have hst' := hst.step hl hC hP hP' hne ho ho'
  obtain ⟨d, m, hd, -, hpos⟩ := hst'.back (L, ⟨τ, hτ⟩)
    (Or.inr ⟨rfl, hx2 ▸ hτ2, hx3 ▸ hτ2'⟩)
  refine ⟨D.wedge d, ?_, ?_⟩
  · have hsame : (nextWedgePerm h).SameCycle (D.wedge d) (D.wedge (L, ⟨τ, hτ⟩)) :=
      ⟨(m : ℤ), by rw [zpow_natCast, ← wedge_turn_iterate, hd]⟩
    rw [← edgeAtWedge_eq_of_sameCycle h hsame]
    show T.edge (D.tet L) (leadingEdge τ) = T.edge (D.tet w.1) (leadingEdge w.2.1)
    rw [hlead, hw]
  · show 0 < arg (D.shape (D.tet d.1) (wedgeType (D.wedge d)))
    rwa [← edgeShape_points]

/-- A new lift is forced when all the lifts below are. -/
theorem IsStage.forced_of_step (hst : D.IsStage P P' o X B)
    (hl : IsLaidOn P P' X L a a' s s') (hC : CellsSeparated C) (hP : P ∈ C) (hP' : P' ∈ C)
    (hne : P ≠ P') (ho : o ∈ P) (ho' : o ∉ P') (hplaced : D.IsPlaced C)
    (hsum : ∀ z : D.LiftedWedge, D.angle z (wedgePeriod h (D.wedge z)) = 2 * Real.pi)
    (hB : ∀ M' ∈ B, Forced h D.unitAngle (D.tet M')) : Forced h D.unitAngle (D.tet L) := by
  obtain ⟨x, hxL, hx2, hx3, hxπ, -⟩ := hl.exists_bottom hst hC hP hP' hne ho ho'
  subst hxL
  obtain ⟨y, hy, hy1, hy2⟩ := D.exists_prev x
  have hsX : ((D.turn x).1, (D.turn x).2.1 3) ∈ X := by
    rw [show (D.turn x).2.1 3 = (T.neighbourSide (D.tet x.1) (x.2.1 2)).2 from
      congrArg Prod.snd (nextWedge_three h (D.wedge x)),
      show (D.turn x).1 = D.nb x.1 (x.2.1 2) from rfl, hx2, hl.nb_apex.1, hl.nb_apex.2]
    exact hl.mem
  have hyX : (y.1, y.2.1 2) ∈ X := by
    rw [hy1, hy2, hx3, hl.symm.nb_apex.1, hl.symm.nb_apex.2]
    exact hl.mem'
  have harc := hst.arc_mem hC hP hP' hne hplaced ho ho' hsum x y hl.range_sub hxπ hsX hy hyX
  refine Forced.step (D.wedge x) ?_ fun w' hw' hne' => ?_
  · show 0 < arg (D.shape (D.tet x.1) (wedgeType (D.wedge x))) / Real.pi
    rw [← edgeShape_points, hxπ]
    exact div_pos Real.pi_pos Real.pi_pos
  · set z := D.turn x with hz
    have hxz : (nextWedgePerm h).SameCycle (D.wedge x) (D.wedge z) :=
      ⟨1, by rw [zpow_one, wedge_turn]⟩
    classical
    have hmem : w' ∈ wedgeCycle h (D.wedge z) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hxz.symm.trans hw'⟩
    rw [wedgeCycle_eq_image, Finset.mem_image] at hmem
    obtain ⟨i, hi, rfl⟩ := hmem
    rw [Finset.mem_range] at hi
    rw [← wedge_turn_iterate]
    refine hB _ (harc i (lt_of_le_of_ne hi fun e => hne' ?_))
    rw [← wedge_turn_iterate]
    refine congrArg D.wedge (D.turn_injective ?_)
    rw [← iterate_succ_apply' D.turn i z, show i.succ = _ from e, turn_iterate_period]

end LiftSystem

end SpineCalculus

end
