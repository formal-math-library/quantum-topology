/-
Angle sums around edges from the product of the labels and a count.
-/
import Canon.Lemmas.SpineCalculus.EdgeWedges
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Angle sums around edges

If labels with non-negative imaginary part multiply to `1` around every
edge and some label there is not positive real, the angles around every edge sum to at least `2π`.
With torus cusps there are as many edges as tetrahedra, so when the angles of each tetrahedron sum
to `π` every edge has exactly `2π`.

## Main results

* `SpineCalculus.sum_arg_eq_two_pi`: the angles around every edge sum to `2π`.
-/

noncomputable section

open Finset TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- If labels with non-negative imaginary part multiply to `1` along every cycle of wedges, some
label of which has positive angle, and the angles of each tetrahedron sum to `π`, then with torus
cusps the angles around every edge sum to `2π`. -/
theorem sum_arg_eq_two_pi (hT : T.IsTorusCusped) (z : T.Tet → Fin 3 → ℂ)
    (hz : ∀ t j, 0 ≤ (z t j).im) (hz0 : ∀ t j, z t j ≠ 0)
    (htet : ∀ t, ∑ j, Complex.arg (z t j) = Real.pi)
    (hprod : ∀ w : T.Wedge,
      ∏ i ∈ range (wedgePeriod hT.1 w),
        z ((nextWedgePerm hT.1 ^ i) w).1 (wedgeType ((nextWedgePerm hT.1 ^ i) w)) = 1)
    (hpos : ∀ w : T.Wedge, ∃ w', (nextWedgePerm hT.1).SameCycle w w' ∧
      0 < Complex.arg (z w'.1 (wedgeType w'))) (e : T.Edge) :
    ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * Complex.arg (z t j) = 2 * Real.pi := by
  classical
  set f : T.Edge → ℝ := fun e => ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * Complex.arg (z t j) with hf
  have hπ := Real.pi_pos
  have hge : ∀ e, 2 * Real.pi ≤ f e := by
    intro e
    obtain ⟨v, rfl⟩ := CuspVertex.edge_surjective e
    obtain ⟨x, rfl⟩ := Quot.mk_surjective v
    obtain ⟨w, rfl⟩ := (Wedge.corner_bijective T).2 x
    have hfe : f (edgeAtWedge w) = ∑ i ∈ range (wedgePeriod hT.1 w), Complex.arg
        (z ((nextWedgePerm hT.1 ^ i) w).1 (wedgeType ((nextWedgePerm hT.1 ^ i) w))) := by
      simp only [hf]
      rw [← sum_cycle_eq hT.1 (fun t j => Complex.arg (z t j)) w, sum_wedgeCycle]
    have h0 : 0 < f (edgeAtWedge w) := by
      simp only [hf]
      rw [← sum_cycle_eq hT.1 (fun t j => Complex.arg (z t j)) w]
      obtain ⟨w', hw', hp⟩ := hpos w
      exact sum_pos' (fun _ _ => Complex.arg_nonneg_iff.2 (hz _ _))
        ⟨w', mem_filter.2 ⟨mem_univ _, hw'⟩, hp⟩
    have hang : ((f (edgeAtWedge w) : ℝ) : Real.Angle) = ((0 : ℝ) : Real.Angle) := by
      rw [hfe]
      have : ∀ n, ((∑ i ∈ range n, Complex.arg
          (z ((nextWedgePerm hT.1 ^ i) w).1 (wedgeType ((nextWedgePerm hT.1 ^ i) w))) : ℝ) :
            Real.Angle) = (Complex.arg (∏ i ∈ range n,
          z ((nextWedgePerm hT.1 ^ i) w).1 (wedgeType ((nextWedgePerm hT.1 ^ i) w))) : ℝ) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [sum_range_succ, prod_range_succ, Real.Angle.coe_add, ih,
            Complex.arg_mul_coe_angle (prod_ne_zero_iff.2 fun i _ => hz0 _ _) (hz0 _ _)]
      rw [this, hprod, Complex.arg_one]
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
    have hn' : (1 : ℤ) ≤ n := by
      by_contra hlt
      have : (n : ℝ) ≤ 0 := by exact_mod_cast (by omega : n ≤ 0)
      nlinarith
    have hn'' : (1 : ℝ) ≤ n := by exact_mod_cast hn'
    show 2 * Real.pi ≤ f (edgeAtWedge w)
    nlinarith
  have htot : ∑ e, f e = 2 * Real.pi * Fintype.card T.Edge := by
    simp only [hf]
    rw [sum_comm]
    simp only [sum_comm (s := (univ : Finset T.Edge)) (t := (univ : Finset (Fin 3))), ← sum_mul,
      ← Nat.cast_sum, T.sum_edgeCount, Nat.cast_ofNat, ← mul_sum, htet, sum_const, card_univ,
      hT.card_edge_eq_card_tet, nsmul_eq_mul]
    ring
  refine le_antisymm ?_ (hge e)
  by_contra hlt
  have : ∑ _e : T.Edge, 2 * Real.pi < ∑ e, f e :=
    sum_lt_sum (fun e _ => hge e) ⟨e, mem_univ e, not_le.1 hlt⟩
  rw [htot, sum_const, card_univ, nsmul_eq_mul] at this
  linarith

end SpineCalculus

end
