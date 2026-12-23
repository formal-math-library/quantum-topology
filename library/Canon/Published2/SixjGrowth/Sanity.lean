/-
Tests for `Canon.Published2.SixjGrowth`: the growth rate of the terms for the Borromean rings.
-/
import Canon.Lemmas.VolumeConjecture.BorromeanGrowth
import Canon.Published2.SixjGrowth
import Canon.Published3.VolumeConjecture.SixJGrowth.Sanity

/-!
# Tests for the growth rate of the Borromean rings

At `q = exp(2πi/r)`, `r` odd, the function is the growth rate of the terms of the coloured Jones
polynomial of the Borromean rings, as the source introduces it (`tendsto_log_borromeanTerm`). Three
times its least value is minus the volume of the regular ideal octahedron, and it has the periods of
the Lobachevsky function.
-/

namespace Published2.SixjGrowth.Sanity

open Filter Hyperbolic Real Topology VolumeConjecture Published3.SixJGrowthSanity

/-- **The Borromean rings.** For colours `k` and an index `j` with the angles `α` and `θ`, the term
with index `j` of Habiro's sum for the coloured Jones polynomial, up to the factor `1 / {1}`, has
the growth rate `-(f(α 0, θ) + f(α 1, θ) + f(α 2, θ))`. -/
theorem tendsto_log_borromeanTerm {k : ℕ → Fin 3 → ℕ} {j : ℕ → ℕ} {α : Fin 3 → ℝ} {θ : ℝ}
    (hk : ∀ i, Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * k m i) atTop (𝓝 (α i)))
    (hj : Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * j m) atTop (𝓝 θ))
    (h : ∀ᶠ m in atTop, ∀ i, j m < k m i ∧ k m i ≤ m) :
    Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * log
      ((∏ i, absFactorial (2 * m + 1) (k m i + j m) /
        absFactorial (2 * m + 1) (k m i - (j m + 1))) *
        (absFactorial (2 * m + 1) (j m) / absFactorial (2 * m + 1) (2 * j m + 1)) ^ 2)) atTop
      (𝓝 (-∑ i, borromeanRate (α i) θ)) := by
  have hj1 : Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * (j m + 1 : ℕ)) atTop (𝓝 θ) :=
    tendsto_mul_of_abs_sub_le (C := 1) (Eventually.of_forall fun m => by simp) hj
  have hj2 : Tendsto (fun m : ℕ => 2 * π / (2 * m + 1 : ℕ) * (2 * j m + 1 : ℕ)) atTop
      (𝓝 (2 * θ)) := by
    refine ((hj.add hj1).congr fun m => ?_).trans (le_of_eq (by rw [two_mul]))
    push_cast
    ring
  have e1 : ∀ i, _ := fun i => tendsto_log_absFactorial (n := fun m => k m i + j m)
    (h.mono fun m hm => by have := hm i; omega) (((hk i).add hj).congr fun m => by push_cast; ring)
  have e2 : ∀ i, _ := fun i => tendsto_log_absFactorial (n := fun m => k m i - (j m + 1))
    (h.mono fun m hm => by have := hm i; omega)
    (tendsto_tsub (h.mono fun m hm => (hm i).1) (hk i) hj1)
  have e3 := tendsto_log_absFactorial (h.mono fun m hm => by have := hm 0; omega) hj
  have e4 := tendsto_log_absFactorial (h.mono fun m hm => by have := hm 0; omega) hj2
  refine (((tendsto_finsetSum Finset.univ fun i _ => (e1 i).sub (e2 i)).add
    ((e3.sub e4).const_mul 2)).congr' ?_).trans (le_of_eq (congrArg 𝓝 ?_))
  · filter_upwards [h] with m hm
    have p1 : ∀ i, 0 < absFactorial (2 * m + 1) (k m i + j m) :=
      fun i => absFactorial_pos (by have := hm i; omega)
    have p2 : ∀ i, 0 < absFactorial (2 * m + 1) (k m i - (j m + 1)) :=
      fun i => absFactorial_pos (by have := hm i; omega)
    have p3 : 0 < absFactorial (2 * m + 1) (j m) := absFactorial_pos (by have := hm 0; omega)
    have p4 : 0 < absFactorial (2 * m + 1) (2 * j m + 1) :=
      absFactorial_pos (by have := hm 0; omega)
    have q := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => div_pos (p1 i) (p2 i)
    rw [log_mul q.ne' (by positivity), log_prod fun i _ => (div_pos (p1 i) (p2 i)).ne', log_pow,
      log_div p3.ne' p4.ne', mul_add, Finset.mul_sum]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) (by push_cast; ring)
    rw [log_div (p1 i).ne' (p2 i).ne', mul_sub]
  · simp only [borromeanRate, Fin.sum_univ_three]
    ring

/-- The rate of the Borromean rings is even and has the period `π` in the first angle. -/
theorem borromeanRate_pi_sub (α θ : ℝ) : borromeanRate (π - α) θ = borromeanRate α θ := by
  rw [borromeanRate, borromeanRate, show π - α + θ = -(α - θ) + π by ring,
    show π - α - θ = -(α + θ) + π by ring, lobachevsky_add_pi, lobachevsky_add_pi, lobachevsky_neg,
    lobachevsky_neg]
  ring

/-- The rate of the Borromean rings has the period `π` in both angles. -/
theorem periodic_borromeanRate (α θ : ℝ) :
    borromeanRate (α + π) θ = borromeanRate α θ ∧ borromeanRate α (θ + π) = borromeanRate α θ := by
  simp only [borromeanRate]
  rw [show α + π + θ = α + θ + π by ring, show α + π - θ = α - θ + π by ring, ← add_assoc,
    show 2 * (θ + π) = 2 * θ + π + π by ring, show α - (θ + π) = α - θ - π by ring]
  simp only [lobachevsky_add_pi]
  rw [← lobachevsky_add_pi (α - θ - π), sub_add_cancel]
  exact ⟨trivial, rfl⟩

/-- A value of the rate of the Borromean rings. -/
theorem borromeanRate_zero_three_pi_div_four :
    borromeanRate 0 (3 * π / 4) = -(8 / 3) * lobachevsky (π / 4) := by
  have h1 : lobachevsky (2 * (3 * π / 4)) = 0 := by
    rw [show 2 * (3 * π / 4) = π / 2 + π by ring, lobachevsky_add_pi, lobachevsky_pi_div_two]
  have h2 : lobachevsky (3 * π / 4) = -lobachevsky (π / 4) := by
    rw [← lobachevsky_pi_sub]; ring_nf
  simp only [borromeanRate, zero_add, zero_sub, lobachevsky_neg, h1, h2]
  ring

/-- **The least value of the rate of the Borromean rings** is `-8/3 Λ(π/4)`, attained at
`(0, 3π/4)`: three times its negative is the volume `8 Λ(π/4)` of the regular ideal octahedron. -/
theorem isLeast_borromeanRate :
    IsLeast (Set.range fun p : ℝ × ℝ => borromeanRate p.1 p.2)
      (-(8 / 3) * lobachevsky (π / 4)) := by
  have hpi := pi_pos
  refine ⟨⟨(0, 3 * π / 4), borromeanRate_zero_three_pi_div_four⟩, ?_⟩
  · rintro _ ⟨⟨α, θ⟩, rfl⟩
    -- both angles may be taken between `0` and `π`, and the first one up to `π / 2`
    obtain ⟨x, hx, hxθ⟩ := Function.Periodic.exists_mem_Ico₀
      (f := borromeanRate α) (fun t => (periodic_borromeanRate α t).2) hpi θ
    obtain ⟨y, hy, hyα⟩ := Function.Periodic.exists_mem_Ico₀
      (f := fun a => borromeanRate a x) (fun t => (periodic_borromeanRate t x).1) hpi α
    simp only at hxθ hyα ⊢
    rw [hxθ, hyα]
    obtain ⟨a, ha0, ha1, ha⟩ : ∃ a, 0 ≤ a ∧ a ≤ π / 2 ∧ borromeanRate y x = borromeanRate a x := by
      rcases le_total y (π / 2) with h | h
      · exact ⟨y, hy.1, h, rfl⟩
      · exact ⟨π - y, by linarith [hy.2], by linarith, (borromeanRate_pi_sub y x).symm⟩
    have key : ∀ b, x ≤ b → b ≤ π → -(8 / 3) * lobachevsky (π / 4) ≤ borromeanRate b x := by
      intro b hb hb'
      have := borromean_phase_le (y := fun _ => b) hx.1 (fun _ => hb) fun _ => hb'
      rw [Fin.sum_univ_three, show b - x = -(x - b) by ring] at this
      rw [borromeanRate, show b - x = -(x - b) by ring]
      linarith
    rw [ha]
    rcases le_total x (π / 2) with h | h
    · rw [← borromeanRate_pi_sub]
      exact key _ (by linarith) (by linarith)
    · refine (key π hx.2.le le_rfl).trans ?_
      have := lobachevsky_add_sub_pair_le (a := π - x) (s := a) (by linarith [hx.2]) (by linarith)
        (by linarith [hx.2]) ha1
      rw [lobachevsky_pi_sub, show π - x + a = π - (x - a) by ring,
        show π - x - a = π - (a + x) by ring, lobachevsky_pi_sub, lobachevsky_pi_sub,
        show x - a = -(a - x) by ring, lobachevsky_neg] at this
      rw [borromeanRate, borromeanRate, add_comm π x, lobachevsky_add_pi, lobachevsky_pi_sub]
      linarith

end Published2.SixjGrowth.Sanity
