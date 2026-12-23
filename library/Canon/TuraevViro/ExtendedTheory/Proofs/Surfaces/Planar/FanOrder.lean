/-
The order of the edges around a vertex of a straight triangulated surface in the plane.
-/
import Canon.TuraevViro.Extended.DiscClosure
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.StraightCoherence
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The rotation of a straight surface

When the positive triangles of a straight triangulated surface in the plane are the
counterclockwise ones, the rotation of its closure turns every edge at a vertex to the next one
counterclockwise, outside the corner of a disc.  So along the rotation, started after that
corner, the angle grows.

## Main definitions

* `TuraevViro.Surfaces.turn z`: the angle of `z` counterclockwise from `1`, in `[0, 2π)`.
* `TuraevViro.Surfaces.chord p d`: the vector of a dart.

## Main results

* `TuraevViro.Surfaces.IsStraight.area_rot_pos`: a step of the rotation turns left by less
  than `π`.
* `TuraevViro.Surfaces.IsStraight.turn_iterate_lt`: along the rotation the angle grows.
-/

open Function Set AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped ComplexConjugate

noncomputable section

namespace TuraevViro.Surfaces

/-- The angle of `z` counterclockwise from the positive axis, in `[0, 2π)`. -/
def turn (z : ℂ) : ℝ := Real.pi - Complex.arg (-conj z)

/-- The angle lies in `[0, 2π)`. -/
theorem turn_mem (z : ℂ) : turn z ∈ Ico (0 : ℝ) (2 * Real.pi) := by
  have h1 := Complex.arg_le_pi (-conj z)
  have h2 := Complex.neg_pi_lt_arg (-conj z)
  unfold turn
  constructor <;> linarith

/-- The real part read from the angle. -/
theorem norm_mul_cos_turn (z : ℂ) : ‖z‖ * Real.cos (turn z) = z.re := by
  rw [turn, Real.cos_pi_sub, mul_neg, ← Complex.norm_conj z, ← norm_neg (conj z),
    Complex.norm_mul_cos_arg]
  simp

/-- The imaginary part read from the angle. -/
theorem norm_mul_sin_turn (z : ℂ) : ‖z‖ * Real.sin (turn z) = z.im := by
  rw [turn, Real.sin_pi_sub, ← Complex.norm_conj z, ← norm_neg (conj z),
    Complex.norm_mul_sin_arg]
  simp

/-- The positive axis has angle zero. -/
theorem turn_one : turn 1 = 0 := by simp [turn]

/-- The angle of a positive multiple is the same. -/
theorem turn_mul_of_pos {r : ℝ} (hr : 0 < r) (z : ℂ) : turn (r * z) = turn z := by
  rw [turn, turn, map_mul, Complex.conj_ofReal, ← mul_neg, Complex.arg_real_mul _ hr]

/-- When `v` lies less than half a turn to the left of `u` and its angle is no larger, the
positive axis lies between them. -/
theorem im_neg_of_turn_le {u v : ℂ} (hpos : 0 < (conj u * v).im) (hle : turn v ≤ turn u) :
    u.im < 0 ∧ (0 < v.im ∨ v.im = 0 ∧ 0 < v.re) := by
  have hu : u ≠ 0 := fun e => by simp [e] at hpos
  have hv : v ≠ 0 := fun e => by simp [e] at hpos
  have hu' := norm_pos_iff.2 hu
  have hv' := norm_pos_iff.2 hv
  have hsin : 0 < Real.sin (turn v - turn u) := by
    have : (conj u * v).im = ‖u‖ * ‖v‖ * Real.sin (turn v - turn u) := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Real.sin_sub,
        ← norm_mul_cos_turn u, ← norm_mul_cos_turn v, ← norm_mul_sin_turn u, ← norm_mul_sin_turn v]
      ring
    rw [this] at hpos
    exact pos_of_mul_pos_right hpos (by positivity)
  obtain ⟨hu0, hu1⟩ := turn_mem u
  obtain ⟨hv0, hv1⟩ := turn_mem v
  have hlt : turn v - turn u < -Real.pi := by
    by_contra hge
    linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.2 hle) (not_lt.1 hge)]
  refine ⟨?_, ?_⟩
  · rw [← norm_mul_sin_turn]
    refine mul_neg_of_pos_of_neg hu' ?_
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  · rcases eq_or_lt_of_le hv0 with h0 | h0
    · right
      rw [← norm_mul_sin_turn, ← norm_mul_cos_turn, ← h0]
      simpa using hv
    · left
      rw [← norm_mul_sin_turn]
      exact mul_pos hv' (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith))

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
  {p : Fin T.numVertices → ℂ}

/-- The vector of a dart. -/
def chord (p : Fin T.numVertices → ℂ) (d : T.complex.toPreAbstractSimplicialComplex.Dart) : ℂ :=
  p d.1.2 - p d.1.1

/-- The rotation keeps the vertex. -/
theorem fst_rot {ι : Type} {P : Set (Fin 3 → Fin T.numVertices)} {m : ι → Fin T.numVertices}
    (D : DiscClosure T.complex.toPreAbstractSimplicialComplex P m)
    (d : T.complex.toPreAbstractSimplicialComplex.Dart) : (D.rot d).1.1 = d.1.1 :=
  (D.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))

namespace IsStraight

variable (h : IsStraight T p)
include h

/-- No edge is a point. -/
theorem chord_ne_zero (d : T.complex.toPreAbstractSimplicialComplex.Dart) : chord p d ≠ 0 :=
  fun e => by
    obtain ⟨c, hca, hcb, hc⟩ := h.exists_triangle_of_edge d.2.1 d.2.2
    refine h.area_ne_zero d.2.1 hca.symm hcb.symm hc ?_
    rw [area, show p d.1.2 - p d.1.1 = chord p d from rfl, e]
    simp

/-- A further edge at a corner of a triangle does not point into the triangle, nor along one of
its sides. -/
theorem not_mem_sector {w x z u : Fin T.numVertices} (hf : {w, x, z} ∈ T.faces)
    (hwu : {w, u} ∈ T.faces) (hux : u ≠ x) (hwx : w ≠ x) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 ≤ β) : p u - p w ≠ α • (p x - p w) + β • (p z - p w) := fun he => by
  set t : ℝ := 1 / (α + β + 1) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t * (α + β + 1) = 1 := by rw [ht, one_div, inv_mul_cancel₀ (by positivity)]
  have hu' : {w, u, u} ∈ T.faces := by simpa using hwu
  have key := h.eq_of_sum_eq hu' hf
    (mem_face_three (a := w) (b := u) (c := u) (x := 1 - t) (y := t) (z := 0)
      (by nlinarith) ht0.le le_rfl (by ring))
    (mem_face_three (a := w) (b := x) (c := z) (x := 1 - t * α - t * β) (y := t * α) (z := t * β)
      (by nlinarith) (by positivity) (by positivity) (by ring))
    (by
      rw [sum_eq_three, sum_eq_three, show p u = p w + (α • (p x - p w) + β • (p z - p w)) by
        rw [← he]; ring]
      simp only [Complex.real_smul]
      push_cast
      ring)
  have hx := congrFun key x
  simp [hux.symm, hwx.symm] at hx
  rcases eq_or_ne x z with rfl | hxz
  · simp at hx
    nlinarith
  · simp [hxz] at hx
    rcases hx with hx | hx <;> linarith

variable {ι : Type} {P : Set (Fin 3 → Fin T.numVertices)} {m : ι → Fin T.numVertices}
  (D : DiscClosure T.complex.toPreAbstractSimplicialComplex P m)
  (hP : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ T.faces →
    (![a, b, c] ∈ P ↔ 0 < area p a b c))
include hP

/-- At the corner of a triangle the rotation turns to the next side counterclockwise. -/
theorem area_rot_pos {d : T.complex.toPreAbstractSimplicialComplex.Dart}
    {t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle} (hd : D.face d = Sum.inl t) :
    0 < area p d.1.1 d.1.2 (D.rot d).1.2 ∧ {d.1.1, d.1.2, (D.rot d).1.2} ∈ T.faces := by
  classical
  set pos := decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P) with hdec
  obtain ⟨i, rfl⟩ : ∃ i, d = t.side pos i := by
    obtain ⟨k, rfl⟩ := ((D.face_eq_iff _ _).1 ((D.face_side t).trans hd.symm)).exists_nat_pow_eq
    clear hd
    induction k with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨i, hi⟩ := ih
      exact ⟨i + 1, by rw [pow_succ', Equiv.Perm.mul_apply, hi, D.next_side]⟩
  have hnext := D.next_side t (i + 2)
  rw [add_assoc, show (2 : Fin 3) + 1 = 0 from rfl, add_zero, Equiv.Perm.mul_apply,
    Equiv.Perm.inv_eq_iff_eq, ← hdec] at hnext
  rw [← hnext, Dart.flip_apply]
  clear hnext hd
  obtain ⟨⟨a, b, c⟩, hab, hbc, hf⟩ := t
  simp only at hab hbc hdec
  have hac := hab.trans hbc
  have hiff := hP a b c hab.ne hac.ne hbc.ne hf
  have hz := h.area_ne_zero hab.ne hac.ne hbc.ne hf
  have r1 := area_rotate p a b c
  have r2 := area_rotate p b c a
  have s1 := area_swap p a b c
  have r3 := area_rotate p a c b
  have r4 := area_rotate p c b a
  have f1 : {b, c, a} ∈ T.faces := by rwa [Finset.pair_comm c a, Finset.insert_comm b a]
  have f2 : {c, a, b} ∈ T.faces := by rwa [Finset.insert_comm c a, Finset.pair_comm c b]
  by_cases hpos : ![a, b, c] ∈ P
  · have ha := hiff.1 hpos
    rw [show pos = true from hdec.trans (decide_eq_true hpos)]
    fin_cases i
    exacts [⟨ha, hf⟩, ⟨r1.symm ▸ ha, f1⟩, ⟨(r2.trans r1).symm ▸ ha, f2⟩]
  · have ha : area p a b c < 0 := hz.lt_or_gt.resolve_right fun h0 => hpos (hiff.2 h0)
    rw [show pos = false from hdec.trans (decide_eq_false hpos)]
    fin_cases i
    · exact ⟨show 0 < area p c b a by linarith, show {c, b, a} ∈ T.faces by
        rwa [Finset.pair_comm]⟩
    · exact ⟨show 0 < area p b a c by linarith, show {b, a, c} ∈ T.faces by
        rwa [Finset.pair_comm]⟩
    · exact ⟨show 0 < area p a c b by linarith, show {a, c, b} ∈ T.faces by
        rwa [Finset.pair_comm]⟩

/-- A step of the rotation off a disc and short of the reference dart increases the angle. -/
theorem turn_lt_turn_rot {d₀ d : T.complex.toPreAbstractSimplicialComplex.Dart}
    (hw : d.1.1 = d₀.1.1) {t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle}
    (hd : D.face d = Sum.inl t) (hne : D.rot d ≠ d₀) :
    turn (chord p d / chord p d₀) < turn (chord p (D.rot d) / chord p d₀) := by
  by_contra hle
  obtain ⟨harea, hf⟩ := h.area_rot_pos D hP hd
  have hrw : (D.rot d).1.1 = d.1.1 := fst_rot D d
  have hC := h.chord_ne_zero d₀
  set C := chord p d₀ with hCdef
  set u := chord p d / C with hu
  set v := chord p (D.rot d) / C with hv
  have hcross : (conj (chord p d) * chord p (D.rot d)).im = area p d.1.1 d.1.2 (D.rot d).1.2 := by
    rw [chord, chord, hrw, area]
  have hscale : (conj u * v).im = area p d.1.1 d.1.2 (D.rot d).1.2 / Complex.normSq C := by
    rw [← hcross, hu, hv, map_div₀, div_mul_div_comm, ← Complex.normSq_eq_conj_mul_self,
      Complex.div_ofReal_im]
  have hpos : 0 < (conj u * v).im := by
    rw [hscale]; exact div_pos harea (Complex.normSq_pos.2 hC)
  obtain ⟨hu0, hv0⟩ := im_neg_of_turn_le hpos (not_lt.1 hle)
  have hd0 : d.1.2 ≠ d₀.1.2 := fun e => by
    have : d = d₀ := Subtype.ext (Prod.ext hw e)
    subst this
    rw [show u = 1 from div_self hC] at hu0
    simp at hu0
  have hr0 : (D.rot d).1.2 ≠ d₀.1.2 := fun e =>
    hne (Subtype.ext (Prod.ext (hrw.trans hw) e))
  have hwu : {d.1.1, d₀.1.2} ∈ T.faces := hw ▸ d₀.2.2
  rcases hv0 with hv0 | ⟨hvi, hvr⟩
  · -- the reference dart points into the triangle
    set k := (conj u * v).im
    refine h.not_mem_sector (α := v.im / k) (β := -u.im / k) hf hwu hd0.symm d.2.1
      (div_pos hv0 hpos) (div_nonneg (by linarith) hpos.le) ?_
    have e1 : p d₀.1.2 - p d.1.1 = C := by rw [hCdef, chord, hw]
    have e2 : p d.1.2 - p d.1.1 = u * C := by
      rw [hu, div_mul_cancel₀ _ hC]; rfl
    have e3 : p (D.rot d).1.2 - p d.1.1 = v * C := by
      rw [hv, div_mul_cancel₀ _ hC, chord, hrw]
    have hlin : (1 : ℂ) = (v.im / k : ℝ) * u + (-u.im / k : ℝ) * v := by
      refine Complex.ext ?_ ?_ <;>
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im] <;>
        field_simp <;>
        simp only [k, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring
    rw [e1, e2, e3, Complex.real_smul, Complex.real_smul]
    linear_combination C * hlin
  · -- the reference dart points along the second side
    refine h.not_mem_sector (α := 1 / v.re) (β := 0) (x := (D.rot d).1.2) (z := d.1.2)
      (by rwa [Finset.pair_comm]) hwu hr0.symm (hrw ▸ (D.rot d).2.1) (one_div_pos.2 hvr)
      le_rfl ?_
    have e1 : p d₀.1.2 - p d.1.1 = C := by rw [hCdef, chord, hw]
    have e3 : p (D.rot d).1.2 - p d.1.1 = v * C := by
      rw [hv, div_mul_cancel₀ _ hC, chord, hrw]
    have hvv : v = (v.re : ℂ) := Complex.ext (by simp) (by simp [hvi])
    rw [e1, e3, zero_smul, add_zero, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      ← mul_assoc, one_div, ← hvv, inv_mul_cancel₀ (fun e => by simp [e] at hvr), one_mul]

/-- Along the rotation from a dart that follows the corner of the disc at its vertex, if one is
there, the angle from it grows. -/
theorem turn_iterate_lt {d₀ : T.complex.toPreAbstractSimplicialComplex.Dart}
    (hgap : ∀ d j, d.1.1 = d₀.1.1 → D.face d = Sum.inr j → D.rot d = d₀) {a b : ℕ} (hab : a < b)
    (hb : b < minimalPeriod D.rot d₀) :
    turn (chord p ((⇑D.rot)^[a] d₀) / chord p d₀) <
      turn (chord p ((⇑D.rot)^[b] d₀) / chord p d₀) := by
  induction b with
  | zero => exact absurd hab (Nat.not_lt_zero a)
  | succ b ih =>
    have hne : (⇑D.rot)^[b + 1] d₀ ≠ d₀ := fun e =>
      (Nat.le_of_dvd b.succ_pos (IsPeriodicPt.minimalPeriod_dvd e)).not_gt hb
    have hw : ((⇑D.rot)^[b] d₀).1.1 = d₀.1.1 := by
      clear ih hne hb hab
      induction b with
      | zero => rfl
      | succ b ih => rw [Function.iterate_succ_apply']; exact (fst_rot D _).trans ih
    rw [Function.iterate_succ_apply'] at hne ⊢
    have hstep : turn (chord p ((⇑D.rot)^[b] d₀) / chord p d₀) <
        turn (chord p (D.rot ((⇑D.rot)^[b] d₀)) / chord p d₀) := by
      rcases hf : D.face ((⇑D.rot)^[b] d₀) with t | j
      · exact h.turn_lt_turn_rot D hP hw hf hne
      · exact absurd (hgap _ j hw hf) hne
    rcases (Nat.lt_succ_iff.1 hab).lt_or_eq with hlt | rfl
    · exact (ih hlt (Nat.lt_of_succ_lt hb)).trans hstep
    · exact hstep

/-- The corner of a disc has the largest angle from the dart after it. -/
theorem turn_le_gap {g d : T.complex.toPreAbstractSimplicialComplex.Dart} {j : ι}
    (hg : D.face g = Sum.inr j) (hw : d.1.1 = g.1.1) :
    turn (chord p d / chord p (D.rot g)) ≤ turn (chord p g / chord p (D.rot g)) := by
  have hgap : ∀ e i, e.1.1 = (D.rot g).1.1 → D.face e = Sum.inr i → D.rot e = D.rot g :=
    fun e i he hi => by rw [D.disc_vertex_inj e g i j hi hg (he.trans (fst_rot D g))]
  obtain ⟨q, hq, rfl⟩ : ∃ q < minimalPeriod D.rot (D.rot g), (⇑D.rot)^[q] (D.rot g) = d := by
    obtain ⟨k, hk⟩ :=
      ((D.vert_eq_iff _ _).1 ((fst_rot D g).trans hw.symm)).exists_nat_pow_eq
    refine ⟨k % minimalPeriod D.rot (D.rot g), Nat.mod_lt _ ?_, ?_⟩
    · exact D.rot.injective.mem_periodicPts (D.rot g) |> minimalPeriod_pos_of_mem_periodicPts
    · rw [iterate_mod_minimalPeriod_eq, ← hk, Equiv.Perm.coe_pow]
  have hpos : 0 < minimalPeriod D.rot (D.rot g) := lt_of_le_of_lt q.zero_le hq
  have hlast : (⇑D.rot)^[minimalPeriod D.rot (D.rot g) - 1] (D.rot g) = g := by
    refine D.rot.injective ?_
    rw [← Function.iterate_succ_apply' D.rot, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos,
      iterate_minimalPeriod]
  rcases (Nat.le_sub_one_of_lt hq).lt_or_eq with hlt | rfl
  · exact (h.turn_iterate_lt D hP hgap hlt (Nat.sub_lt hpos one_pos)).le.trans_eq (by rw [hlast])
  · rw [hlast]

end IsStraight

end TuraevViro.Surfaces
