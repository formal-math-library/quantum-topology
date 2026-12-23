import Canon.Skein.WRT.Representation
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Nat.Totient

/-!
# Tests for `SO3Evaluation.points`

The set `U` of Gilmer–Masbaum: all `e^{πis/p}` with `p > 1` odd and `(s, 2p) = 1`.
-/

namespace SO3Evaluation

open Complex Real

/-- For `p ≠ 0`, the number `e^{πi/p}` is a primitive `2p`-th root of unity. -/
lemma isPrimitiveRoot_exp_pi_div (p : ℕ) (hp : p ≠ 0) :
    IsPrimitiveRoot (exp (π * I / p)) (2 * p) := by
  have h := Complex.isPrimitiveRoot_exp (2 * p) (by positivity)
  have e : (2 * π * I / ((2 * p : ℕ) : ℂ)) = π * I / p := by
    have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
    push_cast
    field_simp
  rwa [e] at h

/-- The source's description of `U`: its members are exactly the numbers `e^{πis/p}` with `p > 1`
odd and `s` an integer prime to `2p`. -/
theorem mem_points_iff_exists_exp (A : ℂ) :
    A ∈ points ↔ ∃ p : ℕ, Odd p ∧ 1 < p ∧ ∃ s : ℤ, Int.gcd s (2 * p) = 1 ∧
      A = exp (π * I * s / p) := by
  constructor
  · rintro ⟨p, hodd, h3, hA⟩
    have hp : p ≠ 0 := by omega
    refine ⟨p, hodd, by omega, ?_⟩
    obtain ⟨i, -, hi, rfl⟩ := (Complex.isPrimitiveRoot_iff A (2 * p) (by positivity)).1 hA
    refine ⟨i, ?_, ?_⟩
    · have e : ((2 : ℤ) * (p : ℤ)) = ((2 * p : ℕ) : ℤ) := by push_cast; ring
      rw [e, Int.gcd_natCast_natCast]
      exact hi
    · have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
      congr 1
      push_cast
      field_simp
  · rintro ⟨p, hodd, h1, s, hs, rfl⟩
    have hp : p ≠ 0 := by omega
    have h3 : 3 ≤ p := by
      rcases hodd with ⟨m, rfl⟩
      omega
    refine ⟨p, hodd, h3, ?_⟩
    have h := (isPrimitiveRoot_exp_pi_div p hp).zpow_of_gcd_eq_one s (by simpa using hs)
    have e : exp (π * I * s / p) = exp (π * I / p) ^ s := by
      rw [← Complex.exp_int_mul]
      congr 1
      ring
    rwa [e]

/-- The basic member attached to an odd `p ≥ 3`: `e^{πi/p}` (the case `s = 1`). -/
theorem exp_pi_div_mem_points (p : ℕ) (hp : Odd p) (h3 : 3 ≤ p) : exp (π * I / p) ∈ points :=
  ⟨p, hp, h3, isPrimitiveRoot_exp_pi_div p (by omega)⟩

/-- The smallest case `p = 3`: the primitive sixth root of unity `e^{πi/3}`. -/
theorem exp_pi_div_three_mem_points : exp (π * I / 3) ∈ points := by
  simpa using exp_pi_div_mem_points 3 (by decide) le_rfl

/-- A member with `p` odd and not prime: `e^{πi/9}`. -/
theorem exp_pi_div_nine_mem_points : exp (π * I / 9) ∈ points := by
  simpa using exp_pi_div_mem_points 9 (by decide) (by norm_num)

/-- A member of `U` determines its `p`: this is the function `p` on `U` of the source. -/
theorem existsUnique_of_mem_points {A : ℂ} (hA : A ∈ points) :
    ∃! p : ℕ, IsPrimitiveRoot A (2 * p) := by
  obtain ⟨p, -, -, h⟩ := hA
  refine ⟨p, h, fun q hq => ?_⟩
  have := hq.unique h
  omega

/-- The order of a member of `U` is twice an odd number at least three. -/
theorem orderOf_of_mem_points {A : ℂ} (hA : A ∈ points) :
    ∃ p : ℕ, Odd p ∧ 3 ≤ p ∧ orderOf A = 2 * p := by
  obtain ⟨p, hodd, h3, h⟩ := hA
  exact ⟨p, hodd, h3, h.eq_orderOf.symm⟩

/-- `1` is not an evaluation point. -/
theorem one_notMem_points : (1 : ℂ) ∉ points := by
  intro h
  obtain ⟨p, -, h3, hp⟩ := orderOf_of_mem_points h
  rw [orderOf_one] at hp
  omega

/-- `-1`, the primitive second root of unity (`p = 1`), is not an evaluation point. -/
theorem neg_one_notMem_points : (-1 : ℂ) ∉ points := by
  intro h
  obtain ⟨p, -, h3, hp⟩ := orderOf_of_mem_points h
  rw [orderOf_neg_one, ringChar.eq_zero] at hp
  simp only [OfNat.zero_ne_ofNat, ↓reduceIte] at hp
  omega

/-- `i`, a primitive fourth root of unity (`p = 2`, even), is not an evaluation point. -/
theorem I_notMem_points : Complex.I ∉ points := by
  intro h
  obtain ⟨p, hodd, -, hp⟩ := h
  have h4 : IsPrimitiveRoot Complex.I 4 := by
    refine IsPrimitiveRoot.mk_of_lt _ (by norm_num) Complex.I_pow_four fun l hl0 hl4 h => ?_
    interval_cases l
    · rw [pow_one] at h
      have := congrArg Complex.im h
      simp at this
    · rw [Complex.I_sq] at h
      norm_num at h
    · rw [pow_succ, Complex.I_sq] at h
      have := congrArg Complex.im h
      simp at this
  have := hp.unique h4
  rcases hodd with ⟨m, rfl⟩
  omega

/-- `e^{πi/4}`, a primitive eighth root of unity (`p = 4`, even and at least three), is not an
evaluation point: the parity of `p` matters beyond `p = 2`. -/
theorem exp_pi_div_four_notMem_points : exp (π * I / 4) ∉ points := by
  rintro ⟨p, hodd, -, hp⟩
  have h8 := isPrimitiveRoot_exp_pi_div 4 (by norm_num)
  have := hp.unique (by simpa using h8)
  rcases hodd with ⟨m, rfl⟩
  omega

/-- `0` is not an evaluation point. -/
theorem zero_notMem_points : (0 : ℂ) ∉ points := by
  rintro ⟨p, -, h3, hp⟩
  have := hp.pow_eq_one
  rw [zero_pow (by omega)] at this
  exact zero_ne_one this

/-- A primitive cube root of unity has odd order, so it is not an evaluation point. -/
theorem exp_two_pi_div_three_notMem_points : exp (2 * π * I / 3) ∉ points := by
  intro h
  obtain ⟨p, -, -, hp⟩ := h
  have h3 : IsPrimitiveRoot (exp (2 * π * I / 3)) 3 := by
    simpa using Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have := hp.unique h3
  omega

/-- Evaluation points lie on the unit circle. -/
theorem norm_eq_one_of_mem_points {A : ℂ} (hA : A ∈ points) : ‖A‖ = 1 := by
  obtain ⟨p, -, h3, h⟩ := hA
  exact Complex.norm_eq_one_of_pow_eq_one h.pow_eq_one (by omega)

/-- At an evaluation point `A` with `2p` its order, `A ^ p = -1`. -/
theorem pow_eq_neg_one_of_mem_points {A : ℂ} (hA : A ∈ points) :
    ∃ p : ℕ, Odd p ∧ 3 ≤ p ∧ A ^ p = -1 := by
  obtain ⟨p, hodd, h3, h⟩ := hA
  refine ⟨p, hodd, h3, ?_⟩
  have h2 : (A ^ p) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; exact h.pow_eq_one
  rcases mul_self_eq_one_iff.1 ((pow_two _).symm.trans h2) with h1 | h1
  · have := h.dvd_of_pow_eq_one p h1
    have := Nat.le_of_dvd (by omega) this
    omega
  · exact h1

/-- `A⁴ ≠ 1` at an evaluation point, so the denominator `A² - A⁻²` of the quantum integers
`[n] = (A^{2n} - A^{-2n}) / (A² - A⁻²)` of the source does not vanish. -/
theorem sq_sub_inv_sq_ne_zero_of_mem_points {A : ℂ} (hA : A ∈ points) :
    A ^ 4 ≠ 1 ∧ A ^ 2 - A⁻¹ ^ 2 ≠ 0 := by
  obtain ⟨p, -, h3, h⟩ := hA
  have h4 : A ^ 4 ≠ 1 := fun h1 => by
    have := Nat.le_of_dvd (by norm_num) (h.dvd_of_pow_eq_one 4 h1)
    omega
  have hA0 : A ≠ 0 := h.ne_zero (by omega)
  refine ⟨h4, fun h0 => h4 ?_⟩
  have : A ^ 2 = A⁻¹ ^ 2 := sub_eq_zero.1 h0
  calc A ^ 4 = A ^ 2 * A ^ 2 := by ring
    _ = A ^ 2 * A⁻¹ ^ 2 := by rw [← this]
    _ = 1 := by field_simp

/-- The inverse (the complex conjugate) of an evaluation point is one: `s ↦ -s`. -/
theorem inv_mem_points {A : ℂ} (hA : A ∈ points) : A⁻¹ ∈ points := by
  obtain ⟨p, hodd, h3, h⟩ := hA
  exact ⟨p, hodd, h3, h.inv⟩

/-- The negative of an evaluation point has odd order `p`, so it is not one: the set `U` of the
`SO(3)` theory is not stable under `A ↦ -A`. -/
theorem neg_notMem_points {A : ℂ} (hA : A ∈ points) : -A ∉ points := by
  intro hneg
  obtain ⟨p, hodd, h3, hp⟩ := pow_eq_neg_one_of_mem_points hA
  obtain ⟨q, -, -, hq⟩ := hneg
  have h1 : (-A) ^ p = 1 := by rw [hodd.neg_pow, hp, neg_neg]
  obtain ⟨c, hc⟩ := hq.dvd_of_pow_eq_one p h1
  rcases hodd with ⟨m, rfl⟩
  have : 2 * m + 1 = 2 * (q * c) := by rw [hc]; ring
  omega

/-- For each odd `p ≥ 3` there are exactly `φ(2p) = φ(p)` evaluation points of order `2p`:
the classes of `s` modulo `2p` prime to `2p`. -/
theorem ncard_points_orderOf (p : ℕ) (hp : Odd p) (h3 : 3 ≤ p) :
    {A : ℂ | A ∈ points ∧ orderOf A = 2 * p}.ncard = Nat.totient p := by
  have hset : {A : ℂ | A ∈ points ∧ orderOf A = 2 * p} = ↑(primitiveRoots (2 * p) ℂ) := by
    ext A
    rw [Finset.mem_coe, mem_primitiveRoots (by omega)]
    constructor
    · rintro ⟨⟨q, -, -, hq⟩, ho⟩
      rw [← hq.eq_orderOf] at ho
      rwa [ho] at hq
    · intro h
      exact ⟨⟨p, hp, h3, h⟩, h.eq_orderOf.symm⟩
  rw [hset, Set.ncard_coe_finset, Complex.card_primitiveRoots,
    Nat.totient_mul (Nat.coprime_two_left.2 hp), Nat.totient_two, one_mul]

/-- There are exactly two evaluation points of order six, `e^{±πi/3}`. -/
theorem ncard_points_orderOf_six : {A : ℂ | A ∈ points ∧ orderOf A = 6}.ncard = 2 := by
  have h := ncard_points_orderOf 3 (by decide) le_rfl
  norm_num [Nat.totient_prime Nat.prime_three] at h
  exact h

/-- `U` is infinite: the points `e^{πi/p}`, `p` odd, are pairwise distinct. -/
theorem points_infinite : points.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => exp (π * I / ((2 * n + 3 : ℕ) : ℂ)))
    (fun m n h => ?_) fun n => exp_pi_div_mem_points (2 * n + 3) ⟨n + 1, by ring⟩ (by omega)
  have hm := isPrimitiveRoot_exp_pi_div (2 * m + 3) (by omega)
  have hn := isPrimitiveRoot_exp_pi_div (2 * n + 3) (by omega)
  simp only at h
  rw [h] at hm
  have := hm.unique hn
  omega

end SO3Evaluation
