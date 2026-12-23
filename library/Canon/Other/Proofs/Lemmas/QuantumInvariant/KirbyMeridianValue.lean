import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvenKirbyBracket
import Canon.Other.Proofs.Lemmas.Skein.Slide.CoreMeridianValue
import Canon.Other.Proofs.QuantumInvariant.WRT.Pair

/-!
# The Kirby colour on a meridian kills the non-trivial colours

At a primitive `2p`-th root of unity, `p ≥ 3`, the Kirby colour of either parity, evaluated at the
eigenvalue of a meridian on the colour `n`, vanishes for `1 ≤ n` below `r - 1` at `p = 2r` and
below `p - 2` at odd `p`, and is `η⁻²` at `n = 0`.

## Main results

* `Canon.sum_unknotColourValue_mul_eval_meridianValue`
* `Canon.threadEach_coreMeridian_kirby`
-/

noncomputable section

namespace Canon

open Finset Polynomial LinkDiagram

/-- A sum over twice as many terms, two at a time. -/
lemma sum_range_two_mul_eq (f : ℕ → ℂ) (r : ℕ) :
    ∑ i ∈ range (2 * r), f i = ∑ i ∈ range r, (f (2 * i) + f (2 * i + 1)) := by
  induction r with
  | zero => simp
  | succ r ih => rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

/-- The exponents `±(bhmvColour p i + 1)` are all residues but `0`, and `r` at `p = 2r`. -/
lemma sum_bhmvColour_pow_add_inv {p : ℕ} (hp : 3 ≤ p) {ζ : ℂ} (hζ : ζ ^ p = 1) :
    ∑ i ∈ range ((p - 1) / 2), (ζ ^ (bhmvColour p i + 1) + (ζ ^ (bhmvColour p i + 1))⁻¹) =
      (∑ i ∈ range p, ζ ^ i) - 1 - if Even p then ζ ^ (p / 2) else 0 := by
  have hinv : ∀ a b : ℕ, a + b = p → (ζ ^ a)⁻¹ = ζ ^ b := fun a b h =>
    inv_eq_of_mul_eq_one_right (by rw [← pow_add, h, hζ])
  rcases Nat.even_or_odd' p with ⟨r, rfl | rfl⟩
  · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have he : Even (2 * (s + 1)) := even_two_mul _
    simp only [bhmvColour, if_pos he]
    rw [show (2 * (s + 1) - 1) / 2 = s by omega, show 2 * (s + 1) / 2 = s + 1 by omega,
      show range (2 * (s + 1)) = range ((s + 1) + (s + 1)) by rw [two_mul],
      sum_range_add, sum_range_succ', sum_range_succ' (fun x => ζ ^ (s + 1 + x)),
      sum_add_distrib]
    have h : ∑ i ∈ range s, (ζ ^ (i + 1))⁻¹ = ∑ i ∈ range s, ζ ^ (s + 1 + (i + 1)) := by
      rw [← sum_range_reflect (fun i => (ζ ^ (i + 1))⁻¹) s]
      refine sum_congr rfl fun i hi => hinv _ _ ?_
      have := mem_range.1 hi
      omega
    rw [h]
    ring
  · have ho : ¬Even (2 * r + 1) := by simp [parity_simps]
    simp only [bhmvColour, if_neg ho]
    rw [show (2 * r + 1 - 1) / 2 = r by omega, sum_range_succ', sum_range_two_mul_eq,
      sum_add_distrib, sum_add_distrib]
    have h : ∑ i ∈ range r, (ζ ^ (2 * i + 1))⁻¹ = ∑ i ∈ range r, ζ ^ (2 * i + 1 + 1) := by
      rw [← sum_range_reflect (fun i => (ζ ^ (2 * i + 1))⁻¹) r]
      refine sum_congr rfl fun i hi => hinv _ _ ?_
      have := mem_range.1 hi
      omega
    rw [h]
    ring

/-- The Kirby colour at the eigenvalue of a meridian on the colour `n`. -/
theorem sum_unknotColourValue_mul_eval_meridianValue {p : ℕ} {a : ℂˣ} (hp : 3 ≤ p)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) {n : ℕ}
    (hn : n < if Even p then p / 2 - 1 else p - 2) :
    ∑ i ∈ range ((p - 1) / 2), bracketEval a (unknotColourValue (bhmvColour p i)) *
        (Chebyshev.S ℂ (bhmvColour p i : ℤ)).eval (SolidTorus.meridianValue a n) =
      if n = 0 then (so3Eta p a ^ 2)⁻¹ else 0 := by
  set q : ℂˣ := a ^ 2 with hqd
  have hq : IsPrimitiveRoot (q : ℂ) p := by
    rw [hqd, Units.val_pow_eq_pow_val]
    exact ha.pow (by omega) rfl
  set x : ℂˣ := q ^ (n + 1) with hxd
  have hn' : 2 * (n + 1) < p ∨ (¬Even p ∧ n + 2 < p) := by
    split_ifs at hn with he
    · left; omega
    · right; exact ⟨he, by omega⟩
  have hne : ∀ m : ℕ, 0 < m → m < p → (q : ℂ) ^ m ≠ 1 := fun m h0 h hm =>
    hq.pow_ne_one_of_pos_of_lt (by omega) h hm
  have hsub : ∀ u : ℂˣ, (u : ℂ) ^ 2 ≠ 1 → (u : ℂ) - (u : ℂ)⁻¹ ≠ 0 := fun u hu h => hu (by
    rw [sub_eq_zero] at h
    rw [sq]
    nth_rw 2 [h]
    exact mul_inv_cancel₀ u.ne_zero)
  have hq2 : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0 := hsub q (hne 2 two_pos (by omega))
  have hx2 : (x : ℂ) - (x : ℂ)⁻¹ ≠ 0 := hsub x (by
    rw [hxd, Units.val_pow_eq_pow_val, ← pow_mul]
    rcases hn' with h | ⟨he, h⟩
    · exact hne _ (by omega) (by omega)
    · intro h1
      have h2 := (hq.pow_eq_one_iff_dvd _).1 h1
      have h3 :=
        (Nat.Coprime.dvd_mul_right (Nat.coprime_two_right.2 (Nat.not_even_iff_odd.1 he))).1 h2
      exact absurd (Nat.le_of_dvd (by omega) h3) (by omega))
  have hS : ∀ (u : ℂˣ) (j : ℕ), ((u : ℂ) - (u : ℂ)⁻¹) *
      (Chebyshev.S ℂ (j : ℤ)).eval (-((u : ℂ) + (u : ℂ)⁻¹)) =
        (-1) ^ j * ((u : ℂ) ^ (j + 1) - ((u : ℂ) ^ (j + 1))⁻¹) := fun u j => by
    rw [← Units.val_inv_eq_inv_val, chebyshevS_eval_neg_eq_qInt u j,
      show qInt u ((j + 1 : ℕ) : ℤ) = qNat u (j + 1) by rw [qInt, if_pos (by omega)]; congr 1,
      mul_left_comm, sub_mul_qNat]
    simp [inv_pow]
  have hμ : SolidTorus.meridianValue a n = -((x : ℂ) + (x : ℂ)⁻¹) := by
    rw [SolidTorus.meridianValue, hxd, hqd, ← pow_mul, ← Units.val_inv_eq_inv_val, ← zpow_natCast,
      zpow_neg]
    push_cast
    ring_nf
  have hterm : ∀ j : ℕ, ((q : ℂ) - (q : ℂ)⁻¹) * ((x : ℂ) - (x : ℂ)⁻¹) *
      (bracketEval a (unknotColourValue j) *
        (Chebyshev.S ℂ (j : ℤ)).eval (SolidTorus.meridianValue a n)) =
      (((q : ℂ) * x) ^ (j + 1) + (((q : ℂ) * x) ^ (j + 1))⁻¹) -
        (((x : ℂ) * (q : ℂ)⁻¹) ^ (j + 1) + (((x : ℂ) * (q : ℂ)⁻¹) ^ (j + 1))⁻¹) := fun j => by
    have e : -(a : ℂ) ^ (2 : ℤ) - (a : ℂ) ^ (-2 : ℤ) = -((q : ℂ) + (q : ℂ)⁻¹) := by
      simp [hqd, zpow_neg, zpow_ofNat]
      ring
    rw [bracketEval_unknotColourValue, e, hμ, mul_mul_mul_comm, hS, hS, mul_mul_mul_comm,
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    simp only [mul_pow, inv_pow, mul_inv_rev, inv_inv]
    ring
  have hqx : (q : ℂ) * x = (q : ℂ) ^ (n + 2) := by
    rw [hxd, Units.val_pow_eq_pow_val q, ← pow_succ']
  have hxq : (x : ℂ) * (q : ℂ)⁻¹ = (q : ℂ) ^ n := by
    rw [hxd, Units.val_pow_eq_pow_val, pow_succ, mul_inv_cancel_right₀ q.ne_zero]
  have key : ((q : ℂ) - (q : ℂ)⁻¹) * ((x : ℂ) - (x : ℂ)⁻¹) *
      ∑ i ∈ range ((p - 1) / 2), bracketEval a (unknotColourValue (bhmvColour p i)) *
        (Chebyshev.S ℂ (bhmvColour p i : ℤ)).eval (SolidTorus.meridianValue a n) =
      if n = 0 then -(p : ℂ) else 0 := by
    have h1 : ∀ m : ℕ, ((q : ℂ) ^ m) ^ p = 1 := fun m => by
      rw [← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow]
    have hgeom : ∀ m : ℕ, m < p → (∑ i ∈ range p, ((q : ℂ) ^ m) ^ i) =
        if m = 0 then (p : ℂ) else 0 := fun m hm => by
      split_ifs with h0
      · simp [h0]
      · rw [geom_sum_eq (hne m (Nat.pos_of_ne_zero h0) hm), h1, sub_self, zero_div]
    rw [mul_sum, sum_congr rfl fun i _ => hterm (bhmvColour p i), hqx, hxq, sum_sub_distrib,
      sum_bhmvColour_pow_add_inv hp (h1 _), sum_bhmvColour_pow_add_inv hp (h1 _),
      hgeom _ (by rcases hn' with h | ⟨-, h⟩ <;> omega), hgeom _ (by omega)]
    have hhalf : (if Even p then ((q : ℂ) ^ (n + 2)) ^ (p / 2) else 0) =
        if Even p then ((q : ℂ) ^ n) ^ (p / 2) else 0 := by
      split_ifs with he
      · rw [pow_add, mul_pow, ← pow_mul (q : ℂ) 2, Nat.two_mul_div_two_of_even he, hq.pow_eq_one,
          mul_one]
      · rfl
    rw [hhalf, if_neg (by omega : n + 2 ≠ 0)]
    split_ifs <;> ring
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    rw [if_pos rfl] at key ⊢
    have hη : (so3Eta p a ^ 2)⁻¹ = -(p : ℂ) / ((q : ℂ) - (q : ℂ)⁻¹) ^ 2 := by
      rw [so3Eta, div_pow, inv_div, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
        Real.sq_sqrt (Nat.cast_nonneg p), hqd]
      simp
    rw [hη, eq_div_iff (pow_ne_zero _ hq2), ← key, hxd, zero_add, pow_one]
    ring
  · rw [if_neg h0.ne'] at key ⊢
    exact (mul_eq_zero.1 key).resolve_left (mul_ne_zero hq2 hx2)

/-- A core threaded by the Kirby colour, linked by a meridian threaded by it, is `η⁻²` times the
empty link. -/
theorem threadEach_coreMeridian_kirby {p : ℕ} {a : ℂˣ} (hp : 3 ≤ p)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) {ρ : ℝ} (hρ : 0 < ρ) :
    let ω : ℂ[X] := ∑ i ∈ range ((p - 1) / 2),
      bracketEval a (unknotColourValue (bhmvColour p i)) • Chebyshev.S ℂ (bhmvColour p i : ℤ)
    SkeinModule.threadEach SolidTorus.orientation a (SolidTorus.coreMeridian ρ hρ) ![ω, ω] =
      (so3Eta p a ^ 2)⁻¹ • SkeinModule.mk SolidTorus.orientation ℂ a
          (FramedLink.emptyLink _ _) := by
  intro ω
  set M := if Even p then p / 2 - 1 else p - 2 with hM
  have hM1 : 1 ≤ M := by
    rw [hM]
    split_ifs with he
    · obtain ⟨r, rfl⟩ := he
      omega
    · omega
  have hc : ∀ i ∈ range ((p - 1) / 2), bhmvColour p i ∈ range M := fun i hi => by
    rw [Finset.mem_range] at hi ⊢
    rw [hM, bhmvColour]
    split_ifs with he
    · obtain ⟨r, rfl⟩ := he
      omega
    · omega
  have heval : ∀ n < M, ω.eval (SolidTorus.meridianValue a n) =
      if n = 0 then (so3Eta p a ^ 2)⁻¹ else 0 := fun n hn => by
    rw [← sum_unknotColourValue_mul_eval_meridianValue hp ha hn, eval_finsetSum]
    simp only [eval_smul, smul_eq_mul]
  let b : ℕ → ℂ := fun k => ∑ i ∈ (range ((p - 1) / 2)).filter (bhmvColour p · = k),
    bracketEval a (unknotColourValue (bhmvColour p i))
  have hω : (∑ k ∈ range M, C (b k) * Chebyshev.S ℂ (k : ℤ)) = ω := by
    refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to hc fun i =>
      bracketEval a (unknotColourValue (bhmvColour p i)) • Chebyshev.S ℂ (bhmvColour p i : ℤ))
    refine sum_congr rfl fun k _ => ?_
    rw [map_sum, sum_mul]
    exact sum_congr rfl fun i hi => by rw [← (mem_filter.1 hi).2, smul_eq_C_mul]
  have hb : b 0 = 1 := by
    rw [show b 0 = ∑ i ∈ ({0} : Finset ℕ),
      bracketEval a (unknotColourValue (bhmvColour p i)) from sum_congr ?_ fun _ _ => rfl,
      sum_singleton, show bhmvColour p 0 = 0 by simp [bhmvColour], unknotColourValue_zero, map_one]
    ext i
    rw [mem_singleton, mem_filter, Finset.mem_range, bhmvColour]
    constructor
    · rintro ⟨-, h⟩
      split_ifs at h <;> omega
    · rintro rfl
      exact ⟨by omega, by simp⟩
  calc _ = SkeinModule.threadEach SolidTorus.orientation a (SolidTorus.coreMeridian ρ hρ)
        ![∑ k ∈ range M, C (b k) * Chebyshev.S ℂ (k : ℤ), ω] := by rw [hω]
    _ = _ := by
      rw [SolidTorus.threadEach_coreMeridian_eq_smul hρ b hM1 fun n h1 h2 => by
        rw [heval n h2, if_neg (by omega)], hb, one_mul, heval 0 hM1, if_pos rfl]

end Canon
