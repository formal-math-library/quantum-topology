/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.Induction.SliceSquarefree
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Twist

/-!
# The branches of a staircase over the other axis

Over the axis `y` the branches `x = y ^ N` of a staircase are the graphs of powers, so they form a
root system with trivial monodromy.  Multiplying by the variable raises the exponents by one.

## Main definitions

* `SkeinStructure.PlaneCurve.powerSystem`: the roots `T ^ k i` over `T`.

## Main results

* `SkeinStructure.PlaneCurve.RootSystem.HasBraid.powerSystem_succ`: raising the exponents by one
  adds a full twist.
* `SkeinStructure.PlaneCurve.eventually_germFun_mul_staircase_eq_zero`: the zeros of a germ times a
  staircase.
-/

open Filter
open scoped Topology
open Braid

noncomputable section

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve (convergentSeries)

/-- The roots `T ^ k i` over `T`, for distinct exponents. -/
def powerSystem {j : ℕ} (k : Fin j → ℕ) (hk : Function.Injective k) : RootSystem j where
  N := 1
  N_pos := one_pos
  root i T := T ^ k i
  perm := 1
  analyticAt _ := analyticAt_id.pow _
  shift i := Eventually.of_forall fun T => by simp
  distinct i i' h := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with T hT0 hT e
    have e' := congrArg (‖·‖) e
    simp only [norm_pow] at e'
    exact h (hk (pow_right_injective₀ (norm_pos_iff.2 hT0) (mem_ball_zero_iff.1 hT).ne e'))

/-- The system of powers is centred. -/
theorem isCentred_powerSystem {j : ℕ} {k : Fin j → ℕ} (hk : Function.Injective k)
    (hpos : ∀ i, 0 < k i) : (powerSystem k hk).IsCentred :=
  fun i => zero_pow (hpos i).ne'

/-- **Raising the exponents by one adds a full twist.** -/
theorem RootSystem.HasBraid.powerSystem_succ {j : ℕ} {k k' : Fin j → ℕ}
    {hk : Function.Injective k} {hk' : Function.Injective k'} (e : ∀ i, k' i = k i + 1)
    {γ : BraidGroup j} (h : (powerSystem k hk).HasBraid γ) :
    (powerSystem k' hk').HasBraid (garside j ^ 2 * γ) := by
  have h' := h.twist
  refine h'.mono fun r hr => ?_
  have eq : (powerSystem k hk).twist.loop r = (powerSystem k' hk').loop r := by
    funext i θ
    simp [RootSystem.loop, RootSystem.param, RootSystem.twist, powerSystem, e, pow_succ']
  rwa [← eq]

/-- The depths of a staircase are more than twice the degree before it. -/
theorem IsStaircase.two_mul_lt : ∀ {n : ℕ} {Ns : List ℕ}, IsStaircase n Ns → ∀ m ∈ Ns, 2 * n < m
  | _, [], _ => by simp
  | _, N :: t, ⟨hN, _, ht⟩ => by
      rintro m (_ | ⟨_, hm⟩)
      · exact hN
      · have := ht.two_mul_lt m hm
        omega

/-- The depths of a staircase are distinct. -/
theorem IsStaircase.nodup : ∀ {n : ℕ} {Ns : List ℕ}, IsStaircase n Ns → Ns.Nodup
  | _, [], _ => List.nodup_nil
  | _, N :: t, ⟨_, _, ht⟩ => List.nodup_cons.2
      ⟨fun hmem => by have := ht.two_mul_lt N hmem; omega, ht.nodup⟩

/-- The depths of a staircase as exponents. -/
theorem IsStaircase.get_injective {n : ℕ} {Ns : List ℕ} (h : IsStaircase n Ns) :
    Function.Injective Ns.get :=
  List.nodup_iff_injective_get.1 h.nodup

/-- The zeros near the origin of a germ times the branches `y ^ N = x`. -/
theorem eventually_germFun_mul_staircase_eq_zero (g : convergentSeries) (Ns : List ℕ) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 0, germFun (g *
        (Ns.map fun N => _root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0).prod) p = 0 ↔
      germFun g p = 0 ∨ ∃ N ∈ Ns, p.2 ^ N = p.1 := by
  induction Ns generalizing g with
  | nil => simp
  | cons N t ih =>
    filter_upwards [ih (g * (_root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0)),
      eventually_germFun_mul g (_root_.PlaneCurve.X 1 ^ N - _root_.PlaneCurve.X 0),
      eventually_germFun_branch N] with p h h1 h2
    rw [List.map_cons, List.prod_cons, ← mul_assoc, h, h1, Pi.mul_apply, h2, mul_eq_zero,
      sub_eq_zero]
    simp [or_assoc]

end SkeinStructure.PlaneCurve
