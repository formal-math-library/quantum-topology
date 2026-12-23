import Canon.Other.Proofs.Lemmas.QuantumInvariant.HabiroRing.TwistRootOfUnity

/-!
# The twisted Kirby colour on the cyclotomic basis

Write `s_k` for the function `n ↦ [n + k + 1, 2k + 1] {k}!` of a colour `n`, the value on it of
Habiro's basis element `P'_k`. For a primitive `4r`-th root of unity and `2k + 1 < r` the Kirby
colour with a twist of one sign pairs with `s_k` to the coefficient of the twist element at
`P'_k`, times the value of the colour on the curled unknot: `v ^ (k(k+3)/2)` for the negative
twist and `(-1) ^ k v ^ (-k(k+3)/2)` for the positive one (Habiro's Lemma 11.2).

Both sides are linear in the function of the colour. On `{(2j+1) x}` they agree by the identity
of the twist element, and `s_k` is a combination of these; the elements `P_n` with `n ≤ k` see
only the values of `s_k` at colours `m ≤ n + 1`, all of which vanish but one.
-/

noncomputable section

open Finset

namespace Canon

section Ring

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- `(v ^ d + v ^ (-d)) {c} = {c + d} + {c - d}`. -/
lemma zpow_add_zpow_mul_qBrace (d c : ℤ) :
    (((v ^ d : Rˣ) : R) + ((v ^ (-d) : Rˣ) : R)) * qBrace v c =
      qBrace v (c + d) + qBrace v (c - d) := by
  simp only [qBrace, add_mul, mul_sub, ← Units.val_mul, ← zpow_add]
  ring_nf

/-- A product of `n` factors `v ^ (d x) + v ^ (-d x) - c_p` times `{e x}` is `{(e + n d) x}` up to
the functions `{(e + j d) x}` with `j < n`, when `{(e - d) x}` is a multiple of `{e x}`. -/
lemma prod_mul_qBrace_sub_mem_span (d e : ℤ) (c : ℕ → R)
    (h0 : (fun x : ℤ => qBrace v ((e - d) * x)) ∈
      Submodule.span R {fun x : ℤ => qBrace v (e * x)}) :
    ∀ n : ℕ, (fun x : ℤ =>
      (∏ p ∈ range n, (((v ^ (d * x) : Rˣ) : R) + ((v ^ (-(d * x)) : Rˣ) : R) - c p)) *
        qBrace v (e * x) - qBrace v ((e + n * d) * x)) ∈
      Submodule.span R (Set.range fun (j : Fin n) (x : ℤ) => qBrace v ((e + j * d) * x)) := by
  intro n
  induction n with
  | zero =>
    convert Submodule.zero_mem _ using 1
    funext x
    simp
  | succ n ih =>
    set g : ℤ → ℤ → R := fun j x => qBrace v ((e + j * d) * x) with hg
    set W : Submodule R (ℤ → R) := Submodule.span R (Set.range fun j : Fin (n + 1) => g j)
    set Y : ℤ → R := fun x => ((v ^ (d * x) : Rˣ) : R) + ((v ^ (-(d * x)) : Rˣ) : R) - c n
    have hY : ∀ j : ℤ, Y * g j = g (j + 1) + g (j - 1) - c n • g j := fun j => funext fun x => by
      simp only [Y, hg, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        sub_mul, zpow_add_zpow_mul_qBrace]
      ring_nf
    have hmem : ∀ j : ℤ, -1 ≤ j → j ≤ n → g j ∈ W := by
      intro j h1 h2
      rcases h1.eq_or_lt with rfl | h1
      · have hone : g (-1) ∈ Submodule.span R {g 0} := by
          simpa [hg, ← sub_eq_add_neg] using h0
        refine Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_) hone
        exact Submodule.subset_span ⟨0, rfl⟩
      · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j by omega)
        exact Submodule.subset_span ⟨⟨i, by omega⟩, rfl⟩
    have hmul : Submodule.span R (Set.range fun j : Fin n => g j) ≤
        W.comap (LinearMap.mulLeft R Y) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      have hj := j.2
      simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, hY]
      exact sub_mem (add_mem (hmem _ (by omega) (by omega)) (hmem _ (by omega) (by omega)))
        (W.smul_mem _ (hmem _ (by omega) (by omega)))
    convert add_mem (Submodule.mem_comap.1 (hmul ih)) 
      (sub_mem (hmem ((n : ℤ) - 1) (by omega) (by omega))
      (W.smul_mem (c n) (hmem (n : ℤ) (by omega) le_rfl))) using 1
    funext x
    have := congrFun (hY n) x
    simp only [hg, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [LinearMap.mulLeft_apply, hg, Pi.mul_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, prod_range_succ, Y] at this ⊢
    push_cast
    linear_combination this

/-- `Pₙ` as a functional on functions of a colour: its value on the function `{x y}` of `x` is
`{y}` times the value of `Pₙ` at `y`, and on a function which vanishes at `1, …, n` it is the
value at `n + 1`. -/
lemma exists_habiroP_functional (n : ℕ) :
    ∃ L : (ℤ → R) →ₗ[R] R,
      (∀ y : ℤ, L (fun x => qBrace v (x * y)) =
        qBrace v y * (habiroP v n).eval (((v ^ y : Rˣ) : R) + ((v ^ (-y) : Rˣ) : R))) ∧
      ∀ f : ℤ → R, (∀ m : ℕ, m < n → f (m + 1) = 0) → L f = f (n + 1) := by
  have h := prod_mul_qBrace_sub_mem_span v 1 1
    (fun p => ((v ^ (2 * (p : ℤ) + 1) : Rˣ) : R) + ((v ^ (-(2 * (p : ℤ) + 1)) : Rˣ) : R))
    (by convert Submodule.zero_mem _ using 1; funext x; simp) n
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 h
  refine ⟨LinearMap.proj ((n : ℤ) + 1) + ∑ j : Fin n, b j • LinearMap.proj ((j : ℤ) + 1),
    fun y => ?_, fun f hf => ?_⟩
  · have := congrFun hb y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, mul_one] at this
    simp only [habiroP, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, LinearMap.add_apply, LinearMap.proj_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [eq_sub_iff_add_eq] at this
    simp only [add_comm (1 : ℤ)] at this
    rw [mul_comm (qBrace v y), ← this, add_comm]
  · simp [hf _ (Fin.is_lt _)]

/-- The product `{x + k} ⋯ {x - k}` as a function of `x` is a combination of the `{(2j+1) x}`
with `j ≤ k`. -/
lemma qBraceProd_mem_span (k : ℕ) :
    (fun x : ℤ => qBraceProd v (x + k) (2 * k + 1)) ∈
      Submodule.span R (Set.range fun (j : Fin (k + 1)) (x : ℤ) =>
        qBrace v ((2 * (j : ℤ) + 1) * x)) := by
  have hprod : ∀ (k : ℕ) (x : ℤ),
      (∏ p ∈ range k, (((v ^ (2 * x) : Rˣ) : R) + ((v ^ (-(2 * x)) : Rˣ) : R) -
        (((v ^ (2 * (p : ℤ) + 2) : Rˣ) : R) + ((v ^ (-(2 * (p : ℤ) + 2)) : Rˣ) : R)))) *
        qBrace v (1 * x) = qBraceProd v (x + k) (2 * k + 1) := by
    intro k x
    induction k with
    | zero => simp [qBraceProd]
    | succ k ih =>
      rw [prod_range_succ, mul_right_comm, ih, show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring,
        qBraceProd_succ v _ (2 * k + 1 + 1), qBraceProd_succ' v _ (2 * k + 1)]
      push_cast
      rw [show x + ((k : ℤ) + 1) - 1 = x + k by ring,
        show x + ((k : ℤ) + 1) - (2 * k + 1 + 1) = x - (k + 1) by ring]
      simp only [qBrace, mul_sub, sub_mul, mul_add, mul_assoc]
      ring_nf
      simp only [mul_assoc, ← Units.val_mul, ← zpow_add]
      ring_nf
  have h := prod_mul_qBrace_sub_mem_span v 2 1
    (fun p => ((v ^ (2 * (p : ℤ) + 2) : Rˣ) : R) + ((v ^ (-(2 * (p : ℤ) + 2)) : Rˣ) : R))
    (Submodule.mem_span_singleton.2 ⟨-1, funext fun x => by simp [qBrace]⟩) k
  simp only [hprod] at h
  have hk : (fun x : ℤ => qBrace v ((1 + (k : ℤ) * 2) * x)) ∈ Submodule.span R
      (Set.range fun (j : Fin (k + 1)) (x : ℤ) => qBrace v ((2 * (j : ℤ) + 1) * x)) :=
    Submodule.subset_span ⟨Fin.last k, funext fun x => by simp only [Fin.val_last]; ring_nf⟩
  have hle : Submodule.span R (Set.range fun (j : Fin k) (x : ℤ) =>
      qBrace v ((1 + (j : ℤ) * 2) * x)) ≤ Submodule.span R
      (Set.range fun (j : Fin (k + 1)) (x : ℤ) => qBrace v ((2 * (j : ℤ) + 1) * x)) :=
    Submodule.span_mono <| by
      rintro _ ⟨j, rfl⟩
      exact ⟨j.castSucc, funext fun x => by simp only [Fin.val_castSucc]; ring_nf⟩
  convert add_mem hk (hle h) using 1
  funext x
  simp

end Ring

variable {r : ℕ} {z : ℂˣ}

lemma qBrace_ne_zero_of_lt (hz : IsPrimitiveRoot (z : ℂ) (4 * r)) {i : ℕ} (h0 : 0 < i)
    (hi : i < r) : qBrace (z ^ 2) i ≠ 0 := by
  have h2 := primitiveRoot_sq hz (by omega)
  rw [qBrace, sub_ne_zero, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
    ne_eq, ← div_eq_one_iff_eq (zpow_ne_zero _ (z ^ 2).ne_zero),
    ← zpow_sub₀ (z ^ 2).ne_zero, h2.zpow_eq_one_iff_dvd]
  intro h
  have := Int.le_of_dvd (by omega) h
  omega

/-- For `2k + 1 < r` the Kirby colour with a negative twist takes `s_k` to `v ^ (k(k+3)/2)` times
its value on the curled unknot. -/
theorem sum_kirby_cyclotomic (hz : IsPrimitiveRoot (z : ℂ) (4 * r)) (k : ℕ) (hk : 2 * k + 1 < r) :
    ∑ i ∈ range (r - 1), qNat (z ^ 2) (i + 1) *
        (qBinom (z ^ 2) (i + k + 1) (2 * k + 1) * qBraceProd (z ^ 2) k k) *
        (z : ℂ) ^ (1 - ((i : ℤ) + 1) ^ 2) =
      ((z ^ 2 : ℂˣ) : ℂ) ^ twistExponent k *
        ∑ i ∈ range (r - 1), qNat (z ^ 2) (i + 1) ^ 2 * (z : ℂ) ^ (1 - ((i : ℤ) + 1) ^ 2) := by
  have hr : 2 ≤ r := by omega
  set v : ℂˣ := z ^ 2 with hv
  set C := ∑ i ∈ range (r - 1), qNat v (i + 1) ^ 2 * (z : ℂ) ^ (1 - ((i : ℤ) + 1) ^ 2) with hC
  set c : ℕ → ℂ := fun n => (v : ℂ) ^ twistExponent n / qBraceProd v n n
  choose L hL hLtop using exists_habiroP_functional (R := ℂ) v
  set Φ : (ℤ → ℂ) →ₗ[ℂ] ℂ := ∑ i ∈ range (r - 1),
    (qNat v (i + 1) * (z : ℂ) ^ (1 - ((i : ℤ) + 1) ^ 2)) • LinearMap.proj ((i : ℤ) + 1) with hΦ
  set f : ℤ → ℂ := fun x => qBraceProd v (x + k) (2 * k + 1) with hf
  have hgen : Set.EqOn Φ (C • ∑ n ∈ range (k + 1), c n • L n)
      (Set.range fun (j : Fin (k + 1)) (x : ℤ) => qBrace v ((2 * (j : ℤ) + 1) * x)) := by
    rintro _ ⟨j, rfl⟩
    have hj : (j : ℕ) < k + 1 := j.2
    have hp := sum_kirby_pair hz hr (2 * j + 1)
    rw [← hC] at hp
    have hq : ∀ i : ℕ, qBrace v ((2 * (j : ℤ) + 1) * ((i : ℤ) + 1)) =
        ((v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ)) * qNat v ((i + 1) * (2 * j + 1)) := fun i => by
      rw [← qBrace_natCast]
      push_cast
      ring_nf
    have hP : ∀ n : ℕ, L n (fun x => qBrace v ((2 * (j : ℤ) + 1) * x)) =
        qBrace v (2 * (j : ℤ) + 1) * qBraceProd v ((j : ℤ) + n) (2 * n) := fun n => by
      rw [← eval_habiroP, ← hL n (2 * (j : ℤ) + 1)]
      simp_rw [mul_comm (2 * (j : ℤ) + 1)]
    have htw := sum_twist v j fun i h0 hi => qBrace_ne_zero_of_lt hz h0 (by omega)
    have hext : ∑ n ∈ range ((j : ℕ) + 1),
        (v : ℂ) ^ twistExponent n * qBraceProd v ((j : ℤ) + n) (2 * n) / qBraceProd v n n =
        ∑ n ∈ range (k + 1),
          (v : ℂ) ^ twistExponent n * qBraceProd v ((j : ℤ) + n) (2 * n) / qBraceProd v n n := by
      refine sum_subset (range_subset_range.2 (by omega)) fun n _ hn => ?_
      have := mem_range.not.1 hn
      rw [qBraceProd_eq_zero v (j := n + j) (by omega)
        (by convert qBrace_zero v using 2; push_cast; ring), mul_zero, zero_div]
    rw [hext] at htw
    simp only [hΦ, Pi.smul_apply, LinearMap.coe_sum, LinearMap.coe_smul, Finset.sum_apply,
      LinearMap.proj_apply, smul_eq_mul, hP, c, hq]
    rw [sum_congr rfl fun i _ => show _ = ((v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ)) *
      (qNat v (i + 1) * qNat v ((i + 1) * (2 * j + 1)) * (z : ℂ) ^ (1 - ((i : ℤ) + 1) ^ 2)) by ring,
      ← mul_sum, hp, sum_congr rfl fun n _ => show _ = qBrace v (2 * (j : ℤ) + 1) *
        ((v : ℂ) ^ twistExponent n * qBraceProd v ((j : ℤ) + n) (2 * n) / qBraceProd v n n) by ring,
      ← mul_sum, htw, show (2 * (j : ℤ) + 1) = ((2 * j + 1 : ℕ) : ℤ) by push_cast; ring,
      qBrace_natCast, hv, Units.val_pow_eq_pow_val, ← pow_mul, ← zpow_natCast (z : ℂ) (2 * _),
      show ((2 * (2 * (j : ℕ) * (j + 1)) : ℕ) : ℤ) = ((2 * j + 1 : ℕ) : ℤ) ^ 2 - 1 by
        push_cast; ring]
    ring
  have hΦf : Φ f = (C • ∑ n ∈ range (k + 1), c n • L n) f :=
    LinearMap.eqOn_span hgen (qBraceProd_mem_span v k)
  have hzero : ∀ m : ℕ, m < k → f (m + 1) = 0 := fun m hm =>
    qBraceProd_eq_zero v (j := m + 1 + k) (by omega)
      (by convert qBrace_zero v using 2; push_cast; ring)
  have htop : f ((k : ℤ) + 1) =
      qBraceProd v (2 * k + 1 : ℕ) (2 * k + 1) := by
    simp only [hf]
    congr 1
    push_cast
    ring
  have hlow : ∀ n ∈ range k, c n • L n f = 0 := fun n hn => by
    have := mem_range.1 hn
    rw [hLtop n f fun m hm => hzero m (by omega), hzero n this, smul_zero]
  have heval : (C • ∑ n ∈ range (k + 1), c n • L n) f = C * (c k * f (k + 1)) := by
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, sum_range_succ, LinearMap.add_apply]
    rw [sum_eq_zero hlow, zero_add, hLtop k f hzero, smul_eq_mul, smul_eq_mul]
  rw [heval, htop] at hΦf
  have hne : ∀ n < r, qBraceProd v n n ≠ 0 := fun n hn =>
    qBraceProd_self_ne_zero v fun i h0 hi => qBrace_ne_zero_of_lt hz h0 (by omega)
  refine mul_right_cancel₀ (hne _ hk) ?_
  have hsum : (∑ i ∈ range (r - 1), qNat v (i + 1) *
      (qBinom v (i + k + 1) (2 * k + 1) * qBraceProd v k k) *
      (z : ℂ) ^ (1 - ((i : ℤ) + 1) ^ 2)) * qBraceProd v (2 * k + 1 : ℕ) (2 * k + 1) =
      qBraceProd v k k * Φ f := by
    simp only [hΦ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
      sum_mul, mul_sum, hf]
    refine sum_congr rfl fun i _ => ?_
    rw [show (i : ℤ) + 1 + k = ((i + k + 1 : ℕ) : ℤ) by push_cast; ring,
      qBraceProd_eq_qBinom_mul v (i + k + 1) (2 * k + 1)]
    ring
  rw [hsum, hΦf]
  simp only [c]
  have := hne k (by omega)
  field_simp

/-- For `2k + 1 < r` the Kirby colour with a positive twist takes `s_k` to
`(-1) ^ k v ^ (-k(k+3)/2)` times its value on the curled unknot. -/
theorem sum_kirby_cyclotomic_inv (hz : IsPrimitiveRoot (z : ℂ) (4 * r)) (k : ℕ)
    (hk : 2 * k + 1 < r) :
    ∑ i ∈ range (r - 1), qNat (z ^ 2) (i + 1) *
        (qBinom (z ^ 2) (i + k + 1) (2 * k + 1) * qBraceProd (z ^ 2) k k) *
        (z : ℂ) ^ (((i : ℤ) + 1) ^ 2 - 1) =
      (-1) ^ k * (((z ^ 2)⁻¹ : ℂˣ) : ℂ) ^ twistExponent k *
        ∑ i ∈ range (r - 1), qNat (z ^ 2) (i + 1) ^ 2 * (z : ℂ) ^ (((i : ℤ) + 1) ^ 2 - 1) := by
  have h := sum_kirby_cyclotomic (z := z⁻¹)
    (by rw [Units.val_inv_eq_inv_val]; exact hz.inv) k hk
  have hprod : qBraceProd (z ^ 2)⁻¹ k k = (-1) ^ k * qBraceProd (z ^ 2) k k := by
    simp [qBraceProd, qBrace_inv, prod_neg]
  simp only [inv_pow, qNat_inv, qBinom_inv, hprod, Units.val_inv_eq_inv_val, inv_zpow',
    neg_sub] at h
  have h1 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  refine mul_left_cancel₀ (pow_ne_zero k (neg_ne_zero.2 (one_ne_zero (α := ℂ)))) ?_
  rw [← mul_assoc, ← mul_assoc, h1, one_mul, mul_sum, Units.val_inv_eq_inv_val, inv_pow, ← h]
  refine sum_congr rfl fun i _ => ?_
  ring

end Canon
