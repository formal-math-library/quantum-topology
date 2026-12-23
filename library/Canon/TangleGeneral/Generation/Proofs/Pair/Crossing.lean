import Canon.Lemmas.IsotopyExtension.Ambient
import Canon.Lemmas.TangleGeneral.PairCrossing
import Canon.Lemmas.TangleGeneral.SmoothGraph
import Canon.TangleGeneral.Generation.Proofs.Pair.Form

/-!
# The outer crossings of a pair arc

A pair arc whose height is a pair profile crosses the middle levels between the bottom and the
gap and between the gap and the top once each, at times which are smooth in the parameter and
commute with pulling back. The domain of an arc may be cut to the times of bounded size.

## Main definitions

* `TangleGeneral.Generation.PairArc.leftMark`, `rightMark`: the times of the crossings.
* `TangleGeneral.Generation.PairArc.restrict`: the arc on shorter times.

## Main results

* `TangleGeneral.Generation.PairArc.leftMark_spec`, `rightMark_spec`,
  `height_lt_iff_lt_leftMark`, `lt_height_iff_rightMark_lt`.
* `TangleGeneral.Generation.PairArc.isSmooth_leftMark`, `isSmooth_rightMark`.
-/

open Set Filter HigherBord
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Generation.PairArc

variable {k l m : ℕ} (A : PairArc k l)

/-- The time before `0` at which the height is half way between the bottom and the gap. -/
def leftMark (bot lo : ExtSimplex l → ℝ) (s : ExtSimplex l) : ℝ :=
  Function.invFunOn (A.height s) (A.times s ∩ Iio 0) ((bot s + lo s) / 2)

/-- The time after `0` at which the height is half way between the gap and the top. -/
def rightMark (hi top : ExtSimplex l → ℝ) (s : ExtSimplex l) : ℝ :=
  Function.invFunOn (A.height s) (A.times s ∩ Ioi 0) ((hi s + top s) / 2)

section Profile

variable {bot lo hi top : ExtSimplex l → ℝ}
  (hp : ∀ s, IsPairProfile (A.times s) (bot s) (lo s) (hi s) (top s) (A.height s))
include hp

/-- **The left crossing.** It is a time before `0` at the middle level. -/
theorem leftMark_spec (hbl : ∀ s, bot s < lo s) (s : ExtSimplex l) :
    A.leftMark bot lo s ∈ A.times s ∧ A.leftMark bot lo s < 0 ∧
      A.height s (A.leftMark bot lo s) = (bot s + lo s) / 2 := by
  obtain ⟨u, hu, hu0, hu'⟩ := (hp s).exists_eq_left (A.ordConnected s)
    (A.zero_mem s) (y := (bot s + lo s) / 2) (by linarith [hbl s]) (by linarith [hbl s])
  have hex : ∃ a ∈ A.times s ∩ Iio 0, A.height s a = (bot s + lo s) / 2 := ⟨u, ⟨hu, hu0⟩, hu'⟩
  exact ⟨(Function.invFunOn_mem hex).1, (Function.invFunOn_mem hex).2, Function.invFunOn_eq hex⟩

/-- **The right crossing.** It is a time after `0` at the middle level. -/
theorem rightMark_spec (hht : ∀ s, hi s < top s) (s : ExtSimplex l) :
    A.rightMark hi top s ∈ A.times s ∧ 0 < A.rightMark hi top s ∧
      A.height s (A.rightMark hi top s) = (hi s + top s) / 2 := by
  obtain ⟨u, hu, hu0, hu'⟩ := (hp s).exists_eq_right (A.ordConnected s)
    (A.zero_mem s) (y := (hi s + top s) / 2) (by linarith [hht s]) (by linarith [hht s])
  have hex : ∃ a ∈ A.times s ∩ Ioi 0, A.height s a = (hi s + top s) / 2 := ⟨u, ⟨hu, hu0⟩, hu'⟩
  exact ⟨(Function.invFunOn_mem hex).1, (Function.invFunOn_mem hex).2, Function.invFunOn_eq hex⟩

/-- The height is below the left middle level exactly before the left crossing. -/
theorem height_lt_iff_lt_leftMark (hbl : ∀ s, bot s < lo s) {s : ExtSimplex l} {v : ℝ}
    (hv : v ∈ A.times s) : A.height s v < (bot s + lo s) / 2 ↔ v < A.leftMark bot lo s := by
  obtain ⟨hu, -, hu'⟩ := A.leftMark_spec hp hbl s
  have hle : A.height s (A.leftMark bot lo s) ≤ lo s := by linarith [hbl s]
  rw [← hu']
  exact (hp s).lt_iff_lt_of_le (A.isOpen_times s) (A.ordConnected s) (A.zero_mem s) hu hle hv

/-- The height is above the right middle level exactly after the right crossing. -/
theorem lt_height_iff_rightMark_lt (hht : ∀ s, hi s < top s) {s : ExtSimplex l} {v : ℝ}
    (hv : v ∈ A.times s) : (hi s + top s) / 2 < A.height s v ↔ A.rightMark hi top s < v := by
  obtain ⟨hu, -, hu'⟩ := A.rightMark_spec hp hht s
  have hge : hi s ≤ A.height s (A.rightMark hi top s) := by linarith [hht s]
  rw [← hu']
  exact (hp s).lt_iff_lt_of_ge (A.isOpen_times s) (A.ordConnected s) (A.zero_mem s) hu hge hv

/-- The left crossing is the only time at its level. -/
theorem eq_leftMark (hbl : ∀ s, bot s < lo s) {s : ExtSimplex l} {v : ℝ} (hv : v ∈ A.times s)
    (e : A.height s v = (bot s + lo s) / 2) : v = A.leftMark bot lo s := by
  obtain ⟨hu, -, hu'⟩ := A.leftMark_spec hp hbl s
  exact (hp s).eq_of_eq_of_le (A.isOpen_times s) (A.ordConnected s) (A.zero_mem s) hu
    (by linarith [hbl s]) hv (e.trans hu'.symm)

/-- The right crossing is the only time at its level. -/
theorem eq_rightMark (hht : ∀ s, hi s < top s) {s : ExtSimplex l} {v : ℝ} (hv : v ∈ A.times s)
    (e : A.height s v = (hi s + top s) / 2) : v = A.rightMark hi top s := by
  obtain ⟨hu, -, hu'⟩ := A.rightMark_spec hp hht s
  exact (hp s).eq_of_eq_of_ge (A.isOpen_times s) (A.ordConnected s) (A.zero_mem s) hu
    (by linarith [hht s]) hv (e.trans hu'.symm)

/-- The height rises at the left crossing. -/
theorem deriv_height_leftMark_pos (hbl : ∀ s, bot s < lo s) (s : ExtSimplex l) :
    0 < deriv (A.height s) (A.leftMark bot lo s) := by
  obtain ⟨hu, -, hu'⟩ := A.leftMark_spec hp hbl s
  exact (hp s).deriv_pos_of_le (A.isOpen_times s) (A.ordConnected s) (A.zero_mem s) hu
    (by linarith [hbl s])

/-- The height rises at the right crossing. -/
theorem deriv_height_rightMark_pos (hht : ∀ s, hi s < top s) (s : ExtSimplex l) :
    0 < deriv (A.height s) (A.rightMark hi top s) := by
  obtain ⟨hu, -, hu'⟩ := A.rightMark_spec hp hht s
  exact (hp s).deriv_pos_of_ge (A.isOpen_times s) (A.ordConnected s) (A.zero_mem s) hu
    (by linarith [hht s])

end Profile

/-- A time at a smooth level at which the height is not stationary, and which is the only one
there, depends smoothly on the parameter. -/
theorem isSmooth_of_height_eq {y τ : ExtSimplex l → ℝ} (hy : ExtSimplex.IsSmooth y)
    (hmem : ∀ s, τ s ∈ A.times s) (he : ∀ s, A.height s (τ s) = y s)
    (hd : ∀ s, deriv (A.height s) (τ s) ≠ 0)
    (huniq : ∀ s, ∀ v ∈ A.times s, A.height s v = y s → v = τ s) : ExtSimplex.IsSmooth τ := by
  obtain ⟨Y, hY, hYy⟩ := hy
  let f : ℝ × (Fin (l + 1) → ℝ) → ℝ := fun q ↦ A.path q (Fin.last k) - Y q.2
  have hf : ContDiffOn ℝ ∞ f A.domain :=
    (contDiffOn_pi.1 A.smooth _).sub (hY.comp contDiff_snd).contDiffOn
  let T : (Fin (l + 1) → ℝ) → Set ℝ := fun x ↦ {c | ∀ s : ExtSimplex l, s.1 = x → c = τ s}
  have hT : ∀ x, Convex ℝ (T x) := fun x c hc c' hc' a b _ _ hab s hs ↦ by
    rw [hc s hs, hc' s hs, Convex.combo_self hab]
  obtain ⟨g, hg, hgT⟩ := IsotopyExtension.exists_contDiff_forall_mem_convex_of_local hT fun x ↦ by
    by_cases hx : ∑ j, x j = 1
    · have hd' : fderiv ℝ f (τ ⟨x, hx⟩, x) (1, 0) ≠ 0 := by
        have h := (((hf.differentiableOn (by simp) _ (hmem ⟨x, hx⟩)).differentiableAt
          (A.isOpen_domain.mem_nhds (hmem ⟨x, hx⟩)))).hasFDerivAt.comp_hasDerivAt (τ ⟨x, hx⟩)
            ((hasDerivAt_id (τ ⟨x, hx⟩)).prodMk (hasDerivAt_const (τ ⟨x, hx⟩) x))
        have h' : HasDerivAt (A.height ⟨x, hx⟩)
            (fderiv ℝ f (τ ⟨x, hx⟩, x) (1, 0)) (τ ⟨x, hx⟩) :=
          (h.add_const (Y x)).congr_of_eventuallyEq
            (Eventually.of_forall fun v ↦ (sub_add_cancel _ (Y x)).symm)
        exact h'.deriv ▸ hd ⟨x, hx⟩
      obtain ⟨θ, η, c, -, hη, hc, -, hcθ, hiff⟩ := exists_smoothZeroGraph A.isOpen_domain hf
        (b := (τ ⟨x, hx⟩, x)) (hmem ⟨x, hx⟩) (sub_eq_zero.2 ((he _).trans (hYy _).symm)) hd'
      refine ⟨_, Metric.ball_mem_nhds x hη, c, hc, fun y hy s hs ↦ huniq s _ ?_ ?_⟩
      · exact hs.symm ▸ (hiff y hy _ (hcθ y hy)).1
      · subst hs
        exact (sub_eq_zero.1 ((hiff _ hy _ (hcθ _ hy)).2.2 rfl)).trans (hYy s)
    · refine ⟨{y | ∑ j, y j ≠ 1}, (isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds hx,
        fun _ ↦ 0, contDiffOn_const, fun y hy s hs ↦ ?_⟩
      exact absurd (hs ▸ s.2) hy
  exact ⟨g, hg, fun s ↦ hgT s.1 s rfl⟩

/-- The middle of two smooth levels is smooth. -/
theorem isSmooth_midlevel {a b : ExtSimplex l → ℝ} (ha : ExtSimplex.IsSmooth a)
    (hb : ExtSimplex.IsSmooth b) : ExtSimplex.IsSmooth fun s ↦ (a s + b s) / 2 := by
  obtain ⟨G, hG, hGa⟩ := ha
  obtain ⟨H, hH, hHb⟩ := hb
  exact ⟨fun x ↦ (G x + H x) / 2, (hG.add hH).div_const 2, fun s ↦ by simp only [hGa, hHb]⟩

section Smooth

variable {bot lo hi top : ExtSimplex l → ℝ}
  (hp : ∀ s, IsPairProfile (A.times s) (bot s) (lo s) (hi s) (top s) (A.height s))
include hp

/-- The left crossing is smooth. -/
theorem isSmooth_leftMark (hb : ExtSimplex.IsSmooth bot) (hl : ExtSimplex.IsSmooth lo)
    (hbl : ∀ s, bot s < lo s) : ExtSimplex.IsSmooth (A.leftMark bot lo) :=
  A.isSmooth_of_height_eq (isSmooth_midlevel hb hl) (fun s ↦ (A.leftMark_spec hp hbl s).1)
    (fun s ↦ (A.leftMark_spec hp hbl s).2.2)
    (fun s ↦ (A.deriv_height_leftMark_pos hp hbl s).ne') fun _ _ hv e ↦ A.eq_leftMark hp hbl hv e

/-- The right crossing is smooth. -/
theorem isSmooth_rightMark (hh : ExtSimplex.IsSmooth hi) (ht : ExtSimplex.IsSmooth top)
    (hht : ∀ s, hi s < top s) : ExtSimplex.IsSmooth (A.rightMark hi top) :=
  A.isSmooth_of_height_eq (isSmooth_midlevel hh ht) (fun s ↦ (A.rightMark_spec hp hht s).1)
    (fun s ↦ (A.rightMark_spec hp hht s).2.2)
    (fun s ↦ (A.deriv_height_rightMark_pos hp hht s).ne') fun _ _ hv e ↦
      A.eq_rightMark hp hht hv e

end Smooth

/-- **The arc on the times of size below `R`.** -/
def restrict (R : (Fin (l + 1) → ℝ) → ℝ) (hR : Continuous R)
    (hpos : ∀ s : ExtSimplex l, 0 < R s.1) : PairArc k l where
  domain := A.domain ∩ {q | |q.1| < R q.2}
  path := A.path
  isOpen_domain := A.isOpen_domain.inter
    (isOpen_lt (continuous_fst.abs) (hR.comp continuous_snd))
  zero_mem s := ⟨A.zero_mem s, show |(0 : ℝ)| < R s.1 by rw [abs_zero]; exact hpos s⟩
  ordConnected s := ⟨fun u hu v hv z hz ↦
    ⟨(A.ordConnected s).out hu.1 hv.1 hz, abs_lt.2
      ⟨(abs_lt.1 hu.2).1.trans_le hz.1, hz.2.trans_lt (abs_lt.1 hv.2).2⟩⟩⟩
  bounded s₀ := (A.bounded s₀).imp fun _ h ↦ h.mono fun _ hs v hv ↦ hs v hv.1
  smooth := A.smooth.mono inter_subset_left
  speed s v hv := A.speed s v hv.1
  forward s := (A.forward s).imp fun _ hξ v hv ↦ hξ v hv.1

variable (R : (Fin (l + 1) → ℝ) → ℝ) (hR : Continuous R) (hpos : ∀ s : ExtSimplex l, 0 < R s.1)

end TangleGeneral.Generation.PairArc
