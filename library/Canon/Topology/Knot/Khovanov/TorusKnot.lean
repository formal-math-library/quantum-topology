import Canon.Topology.Knot.Khovanov.Cobordism
import Canon.Topology.Knot.Khovanov.Diagram
import Canon.Topology.Knot.Concordance.Basic
import Canon.Topology.Knot.Polynomial.Jones

open Real

namespace Khovanov.PlaneDiagram

noncomputable def torusLink (p q : ℕ) [NeZero p] : PlaneDiagram :=
  let A : Fin (p.gcd q) → ℝ → ℝ := fun i t => (4 * (i : ℕ) + 1) / (4 * p) - (q / p.gcd q : ℕ) * t
  let f : Fin (p.gcd q) → ℝ → (ℝ × ℝ) × ℝ := fun i t =>
    (((2 + cos (2 * π * A i t)) * cos (2 * π * ((p / p.gcd q : ℕ) * t)),
      (2 + cos (2 * π * A i t)) * sin (2 * π * ((p / p.gcd q : ℕ) * t))), sin (2 * π * A i t))
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hd : 0 < p.gcd q := Nat.gcd_pos_of_pos_left q hp
  have hP : (0 : ℝ) < (p / p.gcd q : ℕ) := Nat.cast_pos.2 (Nat.div_pos (Nat.gcd_le_left q hp) hd)
  have hpinv : (p : ℝ) * (p : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.2 hp.ne')
  have hpP : (p : ℝ) = (p.gcd q : ℕ) * ((p / p.gcd q : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)]
  have parity : ∀ N : ℤ, (2 * (N : ℝ) + 1) ≠ 0 := fun N h => by
    have : 2 * N + 1 = 0 := by exact_mod_cast h
    omega
  have polar : ∀ a b φ ψ : ℝ, (2 + cos a) * cos φ = (2 + cos b) * cos ψ →
      (2 + cos a) * sin φ = (2 + cos b) * sin ψ →
        cos a = cos b ∧ cos φ = cos ψ ∧ sin φ = sin ψ := by
    intro a b φ ψ h1 h2
    have ha : 0 < 2 + cos a := by linarith [neg_one_le_cos a]
    have hb : 0 < 2 + cos b := by linarith [neg_one_le_cos b]
    have e : 2 + cos a = 2 + cos b := (pow_left_inj₀ ha.le hb.le two_ne_zero).1 (by
      linear_combination (-(2 + cos a) ^ 2) * sin_sq_add_cos_sq φ +
        (2 + cos b) ^ 2 * sin_sq_add_cos_sq ψ + ((2 + cos a) * cos φ + (2 + cos b) * cos ψ) * h1 +
        ((2 + cos a) * sin φ + (2 + cos b) * sin ψ) * h2)
    exact ⟨by linarith, mul_left_cancel₀ ha.ne' (by rw [h1, e]),
      mul_left_cancel₀ ha.ne' (by rw [h2, e])⟩
  have circ : ∀ x y : ℝ, cos (2 * π * x) = cos (2 * π * y) → sin (2 * π * x) = sin (2 * π * y) →
      ∃ k : ℤ, y = x + k := by
    intro x y hc hs
    obtain ⟨k, hk⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.1 (Angle.cos_sin_inj hc hs)
    refine ⟨-k, sub_eq_zero.1 ((mul_eq_zero.1 (?_ : 2 * π * (y - (x + ((-k : ℤ) : ℝ))) = 0))
      |>.resolve_left (by positivity))⟩
    push_cast
    linear_combination -hk
  have anti : ∀ x y : ℝ, cos (2 * π * x) = cos (2 * π * y) → sin (2 * π * x) ≠ sin (2 * π * y) →
      ∃ k : ℤ, x + y = k := by
    intro x y hc hs
    rcases Angle.cos_eq_iff_eq_or_eq_neg.1 (by rw [Angle.cos_coe, Angle.cos_coe]; exact hc :
        Angle.cos (2 * π * x : ℝ) = Angle.cos (2 * π * y : ℝ)) with h | h
    · exact (hs (by rw [← Angle.sin_coe, ← Angle.sin_coe, h])).elim
    · obtain ⟨k, hk⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.1 (h.trans (Angle.coe_neg _).symm)
      refine ⟨k, sub_eq_zero.1 ((mul_eq_zero.1 (?_ : 2 * π * (x + y - k) = 0)).resolve_left
        (by positivity))⟩
      linear_combination hk
  have arith : ∀ (d P Q i j : ℕ) (m n : ℤ), i < d → j < d → P.Coprime Q →
      ((j : ℝ) - i = d * (Q * m + P * n)) → i = j ∧ (P : ℤ) ∣ m := by
    intro d P Q i j m n hi hj hc h
    have hz : (j : ℤ) - i = d * (Q * m + P * n) := by exact_mod_cast h
    have h0 := Int.eq_zero_of_abs_lt_dvd ⟨_, hz⟩ (abs_sub_lt_iff.2 ⟨by omega, by omega⟩)
    have h1 : (Q : ℤ) * m + P * n = 0 := (mul_eq_zero.1 (hz.symm.trans h0)).resolve_left (by omega)
    exact ⟨by omega, (Nat.isCoprime_iff_coprime.2 hc).dvd_of_dvd_mul_left ⟨-n, by
      linear_combination h1⟩⟩
  have reduce : ∀ (L : ℕ) (M : ℤ) (s : ℝ), 0 < L → (L : ℝ) * s = M →
      ∃ r : Fin L, ∃ k : ℤ, ((r : ℕ) : ℝ) / L = s - k * 1 := by
    intro L M s hL hs
    have hL' : (0 : ℤ) < L := by exact_mod_cast hL
    refine ⟨⟨(M % L).toNat, by have := Int.emod_lt_of_pos M hL'; omega⟩, M / L, ?_⟩
    have h1 : (((M % L).toNat : ℕ) : ℝ) = ((M % L : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg M hL'.ne')
    have h2 : ((M % L : ℤ) : ℝ) + L * ((M / L : ℤ) : ℝ) = M := by
      exact_mod_cast Int.emod_add_mul_ediv M L
    rw [div_eq_iff (Nat.cast_pos.2 hL).ne', show (((M % L).toNat : ℕ) : ℝ) = _ from h1]
    linear_combination h2 - hs
  have per : ∀ i, Function.Periodic (f i) 1 := by
    intro i t
    have e1 : ∀ c : ℝ, 2 * π * (c - (q / p.gcd q : ℕ) * (t + 1)) =
        2 * π * (c - (q / p.gcd q : ℕ) * t) - (q / p.gcd q : ℕ) * (2 * π) := fun c => by ring
    have e2 : 2 * π * ((p / p.gcd q : ℕ) * (t + 1)) =
        2 * π * ((p / p.gcd q : ℕ) * t) + (p / p.gcd q : ℕ) * (2 * π) := by ring
    simp only [f, A, e1, e2, cos_sub_nat_mul_two_pi, sin_sub_nat_mul_two_pi,
      cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]
  have vel : ∀ (i : Fin (p.gcd q)) (t : ℝ), HasDerivAt (fun t => (f i t).1)
      (2 * π * (q / p.gcd q : ℕ) * sin (2 * π * A i t) * cos (2 * π * ((p / p.gcd q : ℕ) * t)) -
          (2 + cos (2 * π * A i t)) * (2 * π * (p / p.gcd q : ℕ)) *
            sin (2 * π * ((p / p.gcd q : ℕ) * t)),
        2 * π * (q / p.gcd q : ℕ) * sin (2 * π * A i t) * sin (2 * π * ((p / p.gcd q : ℕ) * t)) +
          (2 + cos (2 * π * A i t)) * (2 * π * (p / p.gcd q : ℕ)) *
            cos (2 * π * ((p / p.gcd q : ℕ) * t))) t := by
    intro i t
    have ha := (((((hasDerivAt_id' (x := t)).const_mul ((q / p.gcd q : ℕ) : ℝ)).const_sub
      ((4 * ((i : ℕ) : ℝ) + 1) / (4 * p))).const_mul (2 * π)).cos).const_add 2
    have hb := ((hasDerivAt_id' (x := t)).const_mul ((p / p.gcd q : ℕ) : ℝ)).const_mul (2 * π)
    refine ((ha.mul hb.cos).prodMk (ha.mul hb.sin)).congr_deriv ?_
    simp only [A, Prod.mk.injEq]
    constructor <;> ring
  have core : ∀ (i j : Fin (p.gcd q)) (s t : ℝ), (f i s).1 = (f j t).1 → f i s ≠ f j t →
      ∃ N : ℤ, 4 * (p : ℝ) * (q / p.gcd q : ℕ) * s = 2 * N + 1 := by
    intro i j s t h hne
    simp only [f, ne_eq, Prod.mk.injEq] at h hne
    obtain ⟨hca, hcφ, hsφ⟩ := polar _ _ _ _ h.1 h.2
    obtain ⟨m, hm⟩ := circ _ _ hcφ hsφ
    obtain ⟨k, hk⟩ := anti _ _ hca fun e => hne ⟨h, e⟩
    simp only [A] at hk
    refine ⟨(i : ℕ) + (j : ℕ) - (p.gcd q : ℕ) * (q / p.gcd q : ℕ) * m - p * k, ?_⟩
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    linear_combination (-2 * (p : ℝ)) * hk + (2 * (((i : ℕ) : ℝ) + (j : ℕ)) + 1) * hpinv -
      2 * ((p.gcd q : ℕ) : ℝ) * ((q / p.gcd q : ℕ) : ℝ) * hm -
      2 * ((q / p.gcd q : ℕ) : ℝ) * (t - s) * hpP
  { n := p.gcd q
    toFun := f
    smooth := fun i => by simp only [f, A]; fun_prop
    periodic := per
    eq := fun i j s t h => by
      simp only [f, Prod.mk.injEq] at h
      obtain ⟨hca, hcφ, hsφ⟩ := polar _ _ _ _ h.1.1 h.1.2
      obtain ⟨n, hn⟩ := circ _ _ hca h.2
      obtain ⟨m, hm⟩ := circ _ _ hcφ hsφ
      simp only [A] at hn
      obtain ⟨hij, k, rfl⟩ := arith _ _ _ _ _ m n i.isLt j.isLt (Nat.coprime_div_gcd_div_gcd hd)
        (by linear_combination (p : ℝ) * hn - (((j : ℕ) : ℝ) - (i : ℕ)) * hpinv +
          ((p.gcd q : ℕ) : ℝ) * ((q / p.gcd q : ℕ) : ℝ) * hm +
          (((q / p.gcd q : ℕ) : ℝ) * (t - s) + n) * hpP)
      refine ⟨Fin.ext hij, k, sub_eq_zero.1 ((mul_eq_zero.1 (?_ :
        ((p / p.gcd q : ℕ) : ℝ) * (t - (s + k)) = 0)).resolve_left hP.ne')⟩
      rw [Int.cast_mul, Int.cast_natCast] at hm
      linear_combination hm
    deriv_ne_zero := fun i t => by
      rw [(vel i t).deriv]
      intro h
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
      have hρ : 0 < 2 + cos (2 * π * A i t) := by linarith [neg_one_le_cos (2 * π * A i t)]
      refine (mul_pos hρ (mul_pos (by positivity : (0 : ℝ) < 2 * π) hP)).ne' ?_
      linear_combination (-sin (2 * π * ((p / p.gcd q : ℕ) * t))) * h1 +
        cos (2 * π * ((p / p.gcd q : ℕ) * t)) * h2 - (2 + cos (2 * π * A i t)) *
          (2 * π * (p / p.gcd q : ℕ)) * sin_sq_add_cos_sq (2 * π * ((p / p.gcd q : ℕ) * t))
    no_triple := fun i j k s t u h h' => by
      simp only [f, Prod.mk.injEq] at h h' ⊢
      obtain ⟨hc1, -, -⟩ := polar _ _ _ _ h.1 h.2
      obtain ⟨hc2, -, -⟩ := polar _ _ _ _ h'.1 h'.2
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [sin_sq, sin_sq, hc1] :
        sin (2 * π * A i s) ^ 2 = sin (2 * π * A j t) ^ 2) with e1 | e1
      · exact Or.inl ⟨h, e1⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [sin_sq, sin_sq, hc2] :
        sin (2 * π * A i s) ^ 2 = sin (2 * π * A k u) ^ 2) with e2 | e2
      · exact Or.inr (Or.inl ⟨h', e2⟩)
      · exact Or.inr (Or.inr ⟨⟨h.1.symm.trans h'.1, h.2.symm.trans h'.2⟩, by linarith⟩)
    transverse := fun i j s t h hne => by
      obtain ⟨N, hN⟩ := core i j s t h hne
      have hQ : ((q / p.gcd q : ℕ) : ℝ) ≠ 0 := fun h0 => parity N (by
        rw [← hN, h0, mul_zero, zero_mul])
      simp only [f, ne_eq, Prod.mk.injEq] at h hne
      obtain ⟨hca, hcφ, hsφ⟩ := polar _ _ _ _ h.1 h.2
      have hS : sin (2 * π * A i s) - sin (2 * π * A j t) ≠ 0 := sub_ne_zero.2 fun e => hne ⟨h, e⟩
      have hρ : 0 < 2 + cos (2 * π * A i s) := by linarith [neg_one_le_cos (2 * π * A i s)]
      have det : ∀ ρ w u S T c s : ℝ, (u * S * c - ρ * w * s) * (u * T * s + ρ * w * c) -
          (u * S * s + ρ * w * c) * (u * T * c - ρ * w * s) =
            ρ * w * u * (S - T) * (c ^ 2 + s ^ 2) := fun _ _ _ _ _ _ _ => by ring
      rw [(vel i s).deriv, (vel j t).deriv]; dsimp only
      rw [← hca, ← hcφ, ← hsφ, det, cos_sq_add_sin_sq, mul_one]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hρ.ne' (mul_ne_zero (by positivity) hP.ne'))
        (mul_ne_zero (by positivity) hQ)) hS
    finite := by
      refine (Set.finite_range fun x : Fin (p.gcd q) × Fin (4 * p * (q / p.gcd q)) =>
        (f x.1 ((x.2 : ℕ) / (4 * p * (q / p.gcd q) : ℕ))).1).subset ?_
      rintro x ⟨i, j, s, t, hs, ht, hne⟩
      obtain ⟨N, hN⟩ := core i j s t (hs.trans ht.symm) hne
      have hQ : q / p.gcd q ≠ 0 := fun h0 => parity N (by
        rw [← hN, h0, Nat.cast_zero, mul_zero, zero_mul])
      obtain ⟨r, k, hr⟩ := reduce _ (2 * N + 1) s
        (Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero four_ne_zero hp.ne') hQ))
        (by rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, hN]; norm_cast)
      exact ⟨(i, r), by dsimp only; rw [hr, (per i).sub_int_mul_eq, hs]⟩ }

end Khovanov.PlaneDiagram
