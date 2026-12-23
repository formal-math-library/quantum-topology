/-
The cyclic order of the edges at a vertex of a straight surface in the plane.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.FanOrder
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The cyclic order read from angles

The rotation of a straight surface with counterclockwise positive triangles meets the edges at a
vertex in the order of their angles from any one of them.  So the next edge of a given kind is
the one of least angle, and of two sides of the disc at a vertex the one that follows the
surface is told by any edge between them.

## Main results

* `TuraevViro.Surfaces.eventually_turn_lt`: for short steps the order of the tangents.
* `TuraevViro.Surfaces.turn_div`: the angle of a quotient.
* `TuraevViro.Surfaces.IsStraight.turn_iterate_lt_of_dart`: the order from any dart.
* `TuraevViro.Surfaces.IsStraight.exists_next_of_turn_le`: the next dart of a kind.
* `TuraevViro.Surfaces.IsStraight.rot_eq_of_turn_lt`: which side of the disc comes first.
-/

open Function Set Filter AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped Topology ComplexConjugate

noncomputable section

namespace TuraevViro.Surfaces

/-- The angle read from a polar form. -/
theorem turn_polar {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ico (0 : ℝ) (2 * Real.pi)) :
    turn ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
  rw [turn_mul_of_pos hr, turn,
    show -conj (Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp (((Real.pi - θ : ℝ) : ℂ) * Complex.I) by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
      show ((Real.pi - θ : ℝ) : ℂ) * Complex.I =
        (Real.pi : ℂ) * Complex.I + -((θ : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul],
    Complex.arg_exp_mul_I,
    (toIocMod_eq_self _).2 ⟨by linarith [hθ.2], by linarith [hθ.1]⟩]
  ring

/-- The polar form with the angle. -/
theorem norm_mul_exp_turn (z : ℂ) :
    (‖z‖ : ℂ) * Complex.exp ((turn z : ℂ) * Complex.I) = z := by
  refine Complex.ext ?_ ?_
  · simpa [Complex.exp_ofReal_mul_I_re] using norm_mul_cos_turn z
  · simpa [Complex.exp_ofReal_mul_I_im] using norm_mul_sin_turn z

/-- The angle of a quotient is the difference of the angles, brought into `[0, 2π)`. -/
theorem turn_div {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    turn (u / v) =
      if turn v ≤ turn u then turn u - turn v else turn u - turn v + 2 * Real.pi := by
  have hr : 0 < ‖u‖ / ‖v‖ := div_pos (norm_pos_iff.2 hu) (norm_pos_iff.2 hv)
  obtain ⟨hu0, hu1⟩ := turn_mem u
  obtain ⟨hv0, hv1⟩ := turn_mem v
  have he : u / v = ((‖u‖ / ‖v‖ : ℝ) : ℂ) *
      Complex.exp (((turn u - turn v : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← norm_mul_exp_turn u, ← norm_mul_exp_turn v]
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_div, div_mul_div_comm]
  split_ifs with h
  · rw [he, turn_polar hr ⟨by linarith, by linarith⟩]
  · rw [he, show Complex.exp (((turn u - turn v : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((turn u - turn v + 2 * Real.pi : ℝ) : ℂ) * Complex.I) by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add,
        show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; rfl,
        Complex.exp_two_pi_mul_I, mul_one],
      turn_polar hr ⟨by linarith, by linarith [not_le.1 h]⟩]

/-- The unit has angle zero and nothing has a smaller one. -/
theorem turn_div_self {u : ℂ} (hu : u ≠ 0) : turn (u / u) = 0 := by rw [div_self hu, turn_one]

/-- The angle from the edge at `w` towards `u` to that towards `x`. -/
def turnFrom (w u x : ℂ) : ℝ := turn ((x - w) / (u - w))

/-- Differences over steps `1 / N` after a point tend to the derivative. -/
theorem tendsto_step_after {f : ℝ → ℂ} {D : ℂ} {x : ℝ} (h : HasDerivAt f D x) :
    Tendsto (fun N : ℕ => (N : ℂ) * (f (x + 1 / N) - f x)) atTop (𝓝 D) := by
  have ht : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat 1,
      (eventually_gt_atTop 0).mono fun N hN => by
        show (0 : ℝ) < 1 / N
        positivity⟩
  refine (h.tendsto_slope_zero_right.comp ht).congr fun N => ?_
  simp [Complex.real_smul]

/-- Differences over steps `1 / N` before a point tend to the opposite derivative. -/
theorem tendsto_step_before {f : ℝ → ℂ} {D : ℂ} {x : ℝ} (h : HasDerivAt f D x) :
    Tendsto (fun N : ℕ => (N : ℂ) * (f (x - 1 / N) - f x)) atTop (𝓝 (-D)) := by
  have h' : HasDerivAt (fun t => f (2 * x - t)) (-D) x := by
    refine HasDerivAt.comp_const_sub (2 * x) x ?_
    rwa [show 2 * x - x = x by ring]
  refine (tendsto_step_after h').congr fun N => ?_
  rw [show 2 * x - (x + 1 / N) = x - 1 / N by ring, show 2 * x - x = x by ring]

/-- A number above the axis has a positive angle, less than that of one to its left. -/
theorem eventually_turn_lt {l : Filter ℕ} {z w : ℕ → ℂ} {Z W : ℂ} (hz : Tendsto z l (𝓝 Z))
    (hw : Tendsto w l (𝓝 W)) (hZ : 0 < Z.im) (hW : 0 < (conj Z * W).im) :
    ∀ᶠ N in l, 0 < turn (z N) ∧ turn (z N) < turn (w N) := by
  have h1 : ∀ᶠ N in l, 0 < (z N).im :=
    ((Complex.continuous_im.tendsto _).comp hz).eventually_const_lt hZ
  have h2 : ∀ᶠ N in l, 0 < (conj (z N) * w N).im :=
    ((Complex.continuous_im.tendsto _).comp
      (((Complex.continuous_conj.tendsto _).comp hz).mul hw)).eventually_const_lt hW
  filter_upwards [h1, h2] with N hN hN'
  refine ⟨lt_of_le_of_ne (turn_mem _).1 fun e => ?_, lt_of_not_ge fun hle => ?_⟩
  · have := norm_mul_sin_turn (z N)
    rw [← e, Real.sin_zero, mul_zero] at this
    exact hN.ne this
  · exact hN.not_gt (im_neg_of_turn_le hN' hle).1

/-- The angle between two edges from one point tends to that between the tangents. -/
theorem tendsto_step_div {a b : ℕ → ℂ} {A B : ℂ}
    (ha : Tendsto (fun N : ℕ => (N : ℂ) * a N) atTop (𝓝 A))
    (hb : Tendsto (fun N : ℕ => (N : ℂ) * b N) atTop (𝓝 B)) (hB : B ≠ 0) :
    Tendsto (fun N : ℕ => a N / b N) atTop (𝓝 (A / B)) :=
  (ha.div hb hB).congr' ((eventually_gt_atTop 0).mono fun _ hN =>
    mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hN.ne'))

namespace IsStraight

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {p : Fin T.numVertices → ℂ}
  {ι : Type} {P : Set (Fin 3 → Fin T.numVertices)} {m : ι → Fin T.numVertices}

/-- The iterates of the rotation keep the vertex. -/
theorem fst_iterate_rot (D : DiscClosure T.complex.toPreAbstractSimplicialComplex P m)
    (d : T.complex.toPreAbstractSimplicialComplex.Dart) (k : ℕ) :
    ((⇑D.rot)^[k] d).1.1 = d.1.1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact (fst_rot D _).trans ih

/-- The vertices are at distinct points. -/
theorem vertex_injective (h : IsStraight T p) : Injective p := fun a b hab => by
  have key := h.eq_of_sum_eq (T.singleton_mem a) (T.singleton_mem b)
    (single_mem_closedFace (Finset.mem_singleton_self a))
    (single_mem_closedFace (Finset.mem_singleton_self b))
    (by simp [Pi.single_apply, ite_smul, hab])
  have := congrFun key a
  simpa [Pi.single_apply, eq_comm] using this

variable (h : IsStraight T p) (D : DiscClosure T.complex.toPreAbstractSimplicialComplex P m)
  (hP : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ T.faces →
    (![a, b, c] ∈ P ↔ 0 < area p a b c))
include h hP

/-- **The order from any dart.**  Along the rotation from a dart the angle from it grows. -/
theorem turn_iterate_lt_of_dart (d : T.complex.toPreAbstractSimplicialComplex.Dart) {a b : ℕ}
    (hab : a < b) (hb : b < minimalPeriod D.rot d) :
    turn (chord p ((⇑D.rot)^[a] d) / chord p d) <
      turn (chord p ((⇑D.rot)^[b] d) / chord p d) := by
  classical
  obtain ⟨d₀, hd₀, hgap⟩ : ∃ d₀, d₀.1.1 = d.1.1 ∧
      ∀ e j, e.1.1 = d₀.1.1 → D.face e = Sum.inr j → D.rot e = d₀ := by
    by_cases hex : ∃ g j, g.1.1 = d.1.1 ∧ D.face g = Sum.inr j
    · obtain ⟨g, j, hg, hj⟩ := hex
      exact ⟨D.rot g, (fst_rot D g).trans hg, fun e i he hi => by
        rw [D.disc_vertex_inj e g i j hi hj (he.trans (fst_rot D g))]⟩
    · exact ⟨d, rfl, fun e j he hj => absurd ⟨e, j, he, hj⟩ hex⟩
  have hper : d₀ ∈ periodicPts D.rot := D.rot.injective.mem_periodicPts d₀
  obtain ⟨k, hk⟩ := ((D.vert_eq_iff _ _).1 hd₀).exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow] at hk
  set P₀ := minimalPeriod D.rot d₀ with hP₀
  have hP0 : 0 < P₀ := minimalPeriod_pos_of_mem_periodicPts hper
  set q := k % P₀
  have hq : q < P₀ := Nat.mod_lt _ hP0
  obtain rfl : (⇑D.rot)^[q] d₀ = d := by rw [iterate_mod_minimalPeriod_eq, hk]
  rw [minimalPeriod_apply_iterate hper q] at hb
  set C := chord p d₀
  have hC : C ≠ 0 := h.chord_ne_zero d₀
  have hmono : ∀ {i i'}, i < i' → i' < P₀ →
      turn (chord p ((⇑D.rot)^[i] d₀) / C) < turn (chord p ((⇑D.rot)^[i'] d₀) / C) :=
    fun hii hi' => h.turn_iterate_lt D hP hgap hii hi'
  have hne : ∀ i, chord p ((⇑D.rot)^[i] d₀) / C ≠ 0 := fun i =>
    div_ne_zero (h.chord_ne_zero _) hC
  -- the angle from the dart at the place `q`
  have key : ∀ i < P₀, turn (chord p ((⇑D.rot)^[i] ((⇑D.rot)^[q] d₀)) /
        chord p ((⇑D.rot)^[q] d₀)) =
      if i + q < P₀ then turn (chord p ((⇑D.rot)^[i + q] d₀) / C) -
          turn (chord p ((⇑D.rot)^[q] d₀) / C)
        else turn (chord p ((⇑D.rot)^[i + q - P₀] d₀) / C) -
          turn (chord p ((⇑D.rot)^[q] d₀) / C) + 2 * Real.pi := by
    intro i hi
    rw [← Function.iterate_add_apply, ← div_div_div_cancel_right₀ hC,
      turn_div (hne _) (hne _)]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso
      rw [← Nat.sub_add_cancel (not_lt.1 h2), Function.iterate_add_apply,
        iterate_minimalPeriod] at h1
      exact h1.not_gt (hmono (by omega) hq)
    · exfalso
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [zero_add] at h1
        exact h1 le_rfl
      · exact h1 (hmono (by omega) h2).le
    · conv_lhs => rw [← Nat.sub_add_cancel (not_lt.1 h2), Function.iterate_add_apply,
        iterate_minimalPeriod]
  rw [key a (hab.trans hb), key b hb]
  have hbound : ∀ i, 0 ≤ turn (chord p ((⇑D.rot)^[i] d₀) / C) ∧
      turn (chord p ((⇑D.rot)^[i] d₀) / C) < 2 * Real.pi := fun i => turn_mem _
  split_ifs with h1 h2 h2
  · linarith [hmono (show a + q < b + q by omega) h2]
  · linarith [(hbound (a + q)).2, (hbound (b + q - P₀)).1]
  · omega
  · linarith [hmono (show a + q - P₀ < b + q - P₀ by omega) (by omega)]

/-- **The next dart of a kind.**  If no dart of the kind `Z` at the vertex of `d` has a smaller
angle from `d` than `d'`, then the rotation from `d` meets `d'` before any other one of `Z`. -/
theorem exists_next_of_turn_le {d d' : T.complex.toPreAbstractSimplicialComplex.Dart}
    (hw : d'.1.1 = d.1.1) (hne : d' ≠ d) {Z : Set T.complex.toPreAbstractSimplicialComplex.Dart}
    (hZ : ∀ e ∈ Z, e.1.1 = d.1.1 → e ≠ d →
      turn (chord p d' / chord p d) ≤ turn (chord p e / chord p d)) :
    ∃ n, (⇑D.rot)^[n + 1] d = d' ∧ ∀ i < n, (⇑D.rot)^[i + 1] d ∉ Z := by
  obtain ⟨k, hk⟩ := ((D.vert_eq_iff _ _).1 hw.symm).exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow, ← iterate_mod_minimalPeriod_eq] at hk
  have hpos : 0 < minimalPeriod D.rot d :=
    minimalPeriod_pos_of_mem_periodicPts (D.rot.injective.mem_periodicPts d)
  obtain ⟨n, hn⟩ : ∃ n, k % minimalPeriod D.rot d = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun e => hne (by rw [← hk, e, Function.iterate_zero_apply])
  have hlt : n + 1 < minimalPeriod D.rot d := hn ▸ Nat.mod_lt _ hpos
  rw [hn] at hk
  refine ⟨n, hk, fun i hi hmem => ?_⟩
  have hid : (⇑D.rot)^[i + 1] d ≠ d := fun e => by
    have := Nat.le_of_dvd i.succ_pos (IsPeriodicPt.minimalPeriod_dvd e)
    omega
  have hle := hZ _ hmem (fst_iterate_rot D d _) hid
  rw [← hk] at hle
  exact hle.not_gt (h.turn_iterate_lt_of_dart D hP d (by omega) hlt)

/-- **The sides of a disc at a vertex.**  Of two darts which are the last and the first one
before and after the corner of the disc, `u` is the first one if some dart at the vertex has a
smaller angle from it than `v`. -/
theorem rot_eq_of_turn_lt {g u v a : T.complex.toPreAbstractSimplicialComplex.Dart} {j : ι}
    (hg : D.face g = Sum.inr j) (hu : u = g ∨ u = D.rot g) (hv : v = g ∨ v = D.rot g)
    (huv : u ≠ v) (ha : a.1.1 = g.1.1) (hau : a ≠ u)
    (hlt : turn (chord p a / chord p u) < turn (chord p v / chord p u)) :
    v = g ∧ u = D.rot g := by
  rcases hu with rfl | rfl
  · obtain rfl := hv.resolve_left (Ne.symm huv)
    exfalso
    have hC := h.chord_ne_zero (D.rot u)
    have hne : ∀ e : T.complex.toPreAbstractSimplicialComplex.Dart,
        chord p e / chord p (D.rot u) ≠ 0 := fun e => div_ne_zero (h.chord_ne_zero e) hC
    have hle := h.turn_le_gap D hP hg ha
    rw [← div_div_div_cancel_right₀ hC (chord p a) (chord p u),
      ← div_div_div_cancel_right₀ hC (chord p (D.rot u)) (chord p u), turn_div (hne _) (hne _),
      turn_div (hne _) (hne _), turn_div_self hC] at hlt
    obtain ⟨ha0, -⟩ := turn_mem (chord p a / chord p (D.rot u))
    split_ifs at hlt with h1 h2 h2
    · linarith
    · obtain ⟨k, hk⟩ := ((D.vert_eq_iff _ _).1 ha.symm).exists_nat_pow_eq
      rw [Equiv.Perm.coe_pow, ← iterate_mod_minimalPeriod_eq] at hk
      have hpos : 0 < minimalPeriod D.rot u :=
        minimalPeriod_pos_of_mem_periodicPts (D.rot.injective.mem_periodicPts u)
      set i := k % minimalPeriod D.rot u
      have hi : i < minimalPeriod D.rot u := Nat.mod_lt _ hpos
      have hi0 : 0 < i := Nat.pos_of_ne_zero fun e => hau (by
        rw [← hk, e, Function.iterate_zero_apply])
      have hpos' := h.turn_iterate_lt_of_dart D hP u hi0 hi
      rw [Function.iterate_zero_apply, turn_div_self (h.chord_ne_zero u), hk,
        ← div_div_div_cancel_right₀ hC (chord p a) (chord p u), turn_div (hne _) (hne _)] at hpos'
      split_ifs at hpos'; linarith
    · linarith
    · linarith
  · exact ⟨hv.resolve_right (Ne.symm huv), rfl⟩

end IsStraight

end TuraevViro.Surfaces
