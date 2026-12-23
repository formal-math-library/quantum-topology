/-
The seeds of the Harish-Chandra coordinates of the ribbon element of the small quantum group.
-/
import Canon.Models.QuantumSl2.SmallRibbon

/-!
# Seeds of polynomials in the Casimir element and of the ribbon element

In Harish-Chandra coordinates `p n h` a central element of `u_q(sl₂)` is fixed by `p 0` and the
seeds `p n (n-1)`.  For a polynomial in the Casimir element the `p n` come with the derivatives
`D n` along `x = q ^ h`, subject to the differentiated recursion and antisymmetric under the
reflection fixing `n - 1`.  This finds the seed of level `M` from the values and derivatives of
the polynomial at the weights `M - 1 - 2 t`, and the ribbon element obeys the same two
recursions with `D n h = (n - 1 - h) p n h` for integer `h`.

## Main results

* `HenningsSmall.exists_isJet`: the two families of a polynomial in the Casimir element.
* `HenningsSmall.exists_ribbonV_jet`: the two recursions of the ribbon element.
* `HenningsSmall.IsJet.seed_eq`: the seed of level `M`.
-/

noncomputable section

open UqSl2 Polynomial

namespace HenningsSmall

variable {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ} [NeZero ℓ]

variable (q) in
/-- The derivative `q ^ (h+1) - q ^ (-h-1)` of the Cartan part of the Casimir element. -/
def casimirDeriv (h : ZMod ℓ) : k := rootExp q (h + 1) - rootExp q (-(h + 1))

omit [NeZero ℓ] in
/-- `y (-2 - h) = y h`. -/
theorem casimirValue_reflect (h : ZMod ℓ) : casimirValue q (-2 - h) = casimirValue q h := by
  rw [casimirValue, casimirValue, show -2 - h + 1 = -(h + 1) by ring, neg_neg, add_comm]

omit [NeZero ℓ] in
/-- The derivative is odd under `h ↦ -2 - h`. -/
theorem casimirDeriv_reflect (h : ZMod ℓ) : casimirDeriv q (-2 - h) = -casimirDeriv q h := by
  rw [casimirDeriv, casimirDeriv, show -2 - h + 1 = -(h + 1) by ring, neg_neg, neg_sub]

omit [NeZero ℓ] in
/-- The derivative is `(q - q⁻¹) [h + 1]`. -/
theorem casimirDeriv_eq (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ) (h : ZMod ℓ) :
    casimirDeriv q h = ((q : k) - (q : k)⁻¹) * quantumNumber q (h + 1) := by
  rw [casimirDeriv, quantumNumber, mul_div_cancel₀ _ (rootExp_sub_inv_ne_zero hζ hℓ)]

/-- `y h - y (h - 2 (n+1)) = (q - q⁻¹)² [n+1] [h - n]`. -/
theorem casimirValue_sub (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ) (n h : ZMod ℓ) :
    casimirValue q h - casimirValue q (h - 2 * (n + 1)) =
      ((q : k) - (q : k)⁻¹) ^ 2 * (quantumNumber q (n + 1) * quantumNumber q (h - n)) := by
  have hq := hζ.pow_eq_one
  have hd := rootExp_sub_inv_ne_zero hζ hℓ
  rw [quantumNumber, quantumNumber, casimirValue, casimirValue, div_mul_div_comm, ← sq,
    mul_div_cancel₀ _ (pow_ne_zero 2 hd), mul_sub, sub_mul, sub_mul]
  simp only [← rootExp_add hq]
  ring_nf

variable (q) in
/-- The coefficients `p` and derivatives `D` belonging to a polynomial in the Casimir element. -/
def IsJet (f : k[X]) (p D : ℕ → ZMod ℓ → k) : Prop :=
  (∀ h, p 0 h = f.eval (casimirValue q h)) ∧
    (∀ h, D 0 h = (derivative f).eval (casimirValue q h) * casimirDeriv q h) ∧
    (∀ (n : ℕ) h, p n (2 * (n : ZMod ℓ) - 2 - h) = p n h) ∧
    (∀ (n : ℕ) h, D n (2 * (n : ZMod ℓ) - 2 - h) = -D n h) ∧
    (∀ (n : ℕ) h, (casimirValue q h - casimirValue q (h - 2 * ((n : ZMod ℓ) + 1))) * p (n + 1) h =
      ((q : k) - (q : k)⁻¹) ^ 2 * (p n h - p n (h - 2))) ∧
    ∀ (n : ℕ) h, (casimirDeriv q h - casimirDeriv q (h - 2 * ((n : ZMod ℓ) + 1))) * p (n + 1) h +
        (casimirValue q h - casimirValue q (h - 2 * ((n : ZMod ℓ) + 1))) * D (n + 1) h =
      ((q : k) - (q : k)⁻¹) ^ 2 * (D n h - D n (h - 2))

omit [NeZero ℓ] in
/-- Jets add. -/
theorem IsJet.add {f g : k[X]} {p D p' D' : ℕ → ZMod ℓ → k} (hf : IsJet q f p D)
    (hg : IsJet q g p' D') :
    IsJet q (f + g) (fun n h => p n h + p' n h) (fun n h => D n h + D' n h) := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hf
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := hg
  refine ⟨fun h => by simp only [eval_add, a0, b0],
    fun h => by simp only [derivative_add, eval_add, a1, b1, add_mul],
    fun n h => by simp only [a2, b2], fun n h => by simp only [a3, b3, neg_add],
    fun n h => by linear_combination a4 n h + b4 n h,
    fun n h => by linear_combination a5 n h + b5 n h⟩

omit [NeZero ℓ] in
/-- The jet of a constant. -/
theorem isJet_C (a : k) :
    IsJet q (C a) (fun n (_ : ZMod ℓ) => if n = 0 then a else 0) fun _ _ => 0 := by
  refine ⟨fun h => by simp, fun h => by simp, fun n h => rfl, fun n h => neg_zero.symm,
    fun n h => ?_, fun n h => by simp⟩
  rcases n with _ | n <;> simp

omit [NeZero ℓ] in
/-- The jet of `X f`. -/
theorem IsJet.X_mul {f : k[X]} {p D : ℕ → ZMod ℓ → k} (hf : IsJet q f p D) :
    IsJet q (X * f) (hcMul (casimirCoeff q) p)
      (fun n h => match n with
        | 0 => casimirDeriv q h * p 0 h + casimirValue q h * D 0 h
        | n + 1 => casimirDeriv q h * p (n + 1) h + casimirValue q h * D (n + 1) h +
            ((q : k) - (q : k)⁻¹) ^ 2 * D n (h - 2)) := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hf
  have hz0 : ∀ h, p 0 (-2 - h) = p 0 h := fun h => by simpa using a2 0 h
  have hz1 : ∀ h, D 0 (-2 - h) = -D 0 h := fun h => by simpa using a3 0 h
  refine ⟨fun h => by rw [hcMul_casimirCoeff_zero, a0, eval_mul, eval_X],
    fun h => by simp [a0, a1]; ring, fun n h => ?_, fun n h => ?_, fun n h => ?_, fun n h => ?_⟩
  · rcases n with _ | n
    · simp [hcMul_casimirCoeff_zero, casimirValue_reflect, hz0]
    · have e := a4 n h
      have e1 : 2 * ((n + 1 : ℕ) : ZMod ℓ) - 2 - h = -2 - (h - 2 * ((n : ZMod ℓ) + 1)) := by
        push_cast; ring
      have e2 : 2 * ((n + 1 : ℕ) : ZMod ℓ) - 2 - h - 2 = 2 * (n : ZMod ℓ) - 2 - h := by
        push_cast; ring
      rw [hcMul_casimirCoeff_succ, hcMul_casimirCoeff_succ, a2, e2, a2, e1, casimirValue_reflect]
      linear_combination -e
  · rcases n with _ | n
    · simp [casimirValue_reflect, casimirDeriv_reflect, hz0, hz1]; ring
    · have e := a5 n h
      have e1 : 2 * ((n + 1 : ℕ) : ZMod ℓ) - 2 - h = -2 - (h - 2 * ((n : ZMod ℓ) + 1)) := by
        push_cast; ring
      have e2 : 2 * ((n + 1 : ℕ) : ZMod ℓ) - 2 - h - 2 = 2 * (n : ZMod ℓ) - 2 - h := by
        push_cast; ring
      simp only
      rw [a2, a3, e2, a3, e1, casimirValue_reflect, casimirDeriv_reflect]
      linear_combination e
  · rcases n with _ | n
    · simp only [hcMul_casimirCoeff_succ, hcMul_casimirCoeff_zero, Nat.cast_zero, zero_add,
        mul_one]
      have e := a4 0 h
      simp only [Nat.cast_zero, zero_add, mul_one] at e
      linear_combination casimirValue q h * e
    · have e := a4 (n + 1) h
      have e' := a4 n (h - 2)
      simp only [hcMul_casimirCoeff_succ]
      push_cast at e e' ⊢
      rw [show h - 2 - 2 * ((n : ZMod ℓ) + 1) = h - 2 * ((n : ZMod ℓ) + 1 + 1) by ring] at e'
      linear_combination casimirValue q h * e + ((q : k) - (q : k)⁻¹) ^ 2 * e'
  · rcases n with _ | n
    · simp only [hcMul_casimirCoeff_succ, Nat.cast_zero, zero_add, mul_one]
      have e := a4 0 h
      have e' := a5 0 h
      simp only [Nat.cast_zero, zero_add, mul_one] at e e'
      linear_combination casimirValue q h * e' + casimirDeriv q h * e
    · have e := a4 (n + 1) h
      have e' := a5 (n + 1) h
      have e'' := a4 n (h - 2)
      have e3 := a5 n (h - 2)
      simp only [hcMul_casimirCoeff_succ]
      push_cast at e e' e'' e3 ⊢
      rw [show h - 2 - 2 * ((n : ZMod ℓ) + 1) = h - 2 * ((n : ZMod ℓ) + 1 + 1) by ring] at e'' e3
      linear_combination casimirValue q h * e' + casimirDeriv q h * e +
        ((q : k) - (q : k)⁻¹) ^ 2 * e3

/-- Every polynomial in the Casimir element has a jet. -/
theorem exists_isJet [IsSmallRoot q ℓ] (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ) (f : k[X]) :
    ∃ p D, IsJet q f p D ∧ aeval (casimir q ℓ) f = weightZeroElt q p := by
  induction f using Polynomial.induction_on with
  | C a =>
    refine ⟨_, _, isJet_C a, ?_⟩
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, weightZeroElt, Finset.sum_eq_single 0
      (fun n _ hn => by simp [hn]) (fun h => absurd (Finset.mem_range.2 (NeZero.pos ℓ)) h)]
    simp only [if_true, weightMon, pow_zero, one_mul, mul_one, ← Finset.smul_sum,
      sum_weightIdem hζ]
  | add f g hf hg =>
    obtain ⟨p, D, hj, he⟩ := hf
    obtain ⟨p', D', hj', he'⟩ := hg
    refine ⟨_, _, hj.add hj', ?_⟩
    rw [map_add, he, he']
    simp [weightZeroElt, add_smul, Finset.sum_add_distrib]
  | monomial n a ih =>
    obtain ⟨p, D, hj, he⟩ := ih
    refine ⟨_, _, show IsJet q (C a * X ^ (n + 1)) _ _ by
      rw [show C a * X ^ (n + 1) = X * (C a * X ^ n) by ring]; exact hj.X_mul, ?_⟩
    rw [show C a * X ^ (n + 1) = X * (C a * X ^ n) by ring, map_mul, aeval_X, he,
      casimir_mul hζ hℓ]

/-- The ribbon element satisfies both recursions, the derivative of `p n` at an integer `h`
being `(n - 1 - h) p n h`. -/
theorem exists_ribbonV_jet [IsSmallRoot q ℓ] (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ)
    (hℓ : 3 ≤ ℓ) :
    ∃ v : ℕ → ZMod ℓ → k, IsHarishChandra q v ∧ ribbonV q ℓ = weightZeroElt q v ∧
      (∀ h, v 0 h = rootExp q (-(h + (2 : ZMod ℓ)⁻¹ * h * h))) ∧
      ∀ n : ℕ, n + 1 < ℓ → ∀ h,
        (casimirValue q h - casimirValue q (h - 2 * ((n : ZMod ℓ) + 1))) * v (n + 1) h =
          ((q : k) - (q : k)⁻¹) ^ 2 * (v n h - v n (h - 2)) ∧
        (casimirDeriv q h - casimirDeriv q (h - 2 * ((n : ZMod ℓ) + 1))) * v (n + 1) h =
          -(((q : k) - (q : k)⁻¹) ^ 2 * (v n h + v n (h - 2))) := by
  obtain ⟨κ, hκ0, -, hv⟩ := exists_ribbonV_coeff (q := q) (ℓ := ℓ) hζ hodd
  have hq := hζ.pow_eq_one
  have h2 := two_mul_inv (ℓ := ℓ) hodd
  set v : ℕ → ZMod ℓ → k := fun n h => κ n *
    rootExp q (((n : ZMod ℓ) - 1) * (h - 2 * (n : ZMod ℓ)) - (2 : ZMod ℓ)⁻¹ * h * h) with hvdef
  have hp : IsHarishChandra q v :=
    IsHarishChandra.of_commute hζ hℓ (by rw [← hv]; exact (ribbonV_commute _).symm)
  refine ⟨v, hp, hv, fun h => ?_, ?_⟩
  · simp only [hvdef, hκ0, one_mul, Nat.cast_zero]; congr 1; ring
  intro n hn
  have hval : ∀ h,
      (casimirValue q h - casimirValue q (h - 2 * ((n : ZMod ℓ) + 1))) * v (n + 1) h =
        ((q : k) - (q : k)⁻¹) ^ 2 * (v n h - v n (h - 2)) := fun h => by
    rw [casimirValue_sub hζ hℓ]
    linear_combination ((q : k) - (q : k)⁻¹) ^ 2 * hp n hn h
  have hshift : ∀ h, v n (h - 2) = v n h * rootExp q (2 * h - 2 * (n : ZMod ℓ)) := fun h => by
    simp only [hvdef, mul_assoc, ← rootExp_add hq]
    congr 2
    linear_combination (2 * h - 2) * h2
  have hgap : ∀ h : ZMod ℓ,
      (casimirValue q h - casimirValue q (h - 2 * ((n : ZMod ℓ) + 1))) *
          rootExp q (2 * h - 2 * (n : ZMod ℓ)) =
        (rootExp q (h + 1) - rootExp q (h - 2 * (n : ZMod ℓ) - 1)) *
          (rootExp q (2 * h - 2 * (n : ZMod ℓ)) - 1) ∧
      (casimirDeriv q h - casimirDeriv q (h - 2 * ((n : ZMod ℓ) + 1))) *
          rootExp q (2 * h - 2 * (n : ZMod ℓ)) =
        (rootExp q (h + 1) - rootExp q (h - 2 * (n : ZMod ℓ) - 1)) *
          (rootExp q (2 * h - 2 * (n : ZMod ℓ)) + 1) := fun h => by
    simp only [casimirValue, casimirDeriv, add_mul, sub_mul, mul_add, mul_sub, mul_one,
      ← rootExp_add hq]
    constructor <;> ring_nf
  have hconst : ∀ h, v (n + 1) h *
      (rootExp q (h + 1) - rootExp q (h - 2 * (n : ZMod ℓ) - 1)) =
        κ (n + 1) * (1 - rootExp q (-2 * (n : ZMod ℓ) - 2)) *
          rootExp q (1 - 2 * (n : ZMod ℓ)) *
          rootExp q (((n : ZMod ℓ) - 1) * (h - 2 * (n : ZMod ℓ)) -
            (2 : ZMod ℓ)⁻¹ * h * h + (2 * h - 2 * (n : ZMod ℓ))) := fun h => by
    simp only [hvdef, mul_sub, sub_mul, mul_one, mul_assoc, ← rootExp_add hq]
    push_cast
    ring_nf
  have hne : rootExp q (2 : ZMod ℓ) - 1 ≠ 0 := fun e => by
    rw [sub_eq_zero, rootExp_eq_one_iff hζ, show (2 : ZMod ℓ) = ((2 : ℕ) : ZMod ℓ) by norm_num,
      ZMod.natCast_eq_zero_iff] at e
    exact absurd (Nat.le_of_dvd two_pos e) (by omega)
  -- the constant is read off at one weight
  have hc : κ (n + 1) * (1 - rootExp q (-2 * (n : ZMod ℓ) - 2)) *
      rootExp q (1 - 2 * (n : ZMod ℓ)) = -(((q : k) - (q : k)⁻¹) ^ 2 * κ n) := by
    obtain ⟨h, hh⟩ : ∃ h : ZMod ℓ, h = (n : ZMod ℓ) + 1 := ⟨_, rfl⟩
    have e1 := (hgap h).1
    have e2 := hval h
    have e3 := hconst h
    have e4 := hshift h
    rw [show 2 * h - 2 * (n : ZMod ℓ) = 2 by rw [hh]; ring] at e1 e3 e4
    have e5 : v n h = κ n *
        rootExp q (((n : ZMod ℓ) - 1) * (h - 2 * (n : ZMod ℓ)) - (2 : ZMod ℓ)⁻¹ * h * h) := rfl
    rw [rootExp_add hq _ (2 : ZMod ℓ)] at e3
    refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hne (rootExp_ne_zero
      (q := q) (((n : ZMod ℓ) - 1) * (h - 2 * (n : ZMod ℓ)) - (2 : ZMod ℓ)⁻¹ * h * h)))
      (rootExp_ne_zero (q := q) (2 : ZMod ℓ))) ?_
    linear_combination (-(rootExp q (2 : ZMod ℓ) - 1)) * e3 - v (n + 1) h * e1 +
      rootExp q (2 : ZMod ℓ) * e2 - ((q : k) - (q : k)⁻¹) ^ 2 * rootExp q (2 : ZMod ℓ) * e4 +
      ((q : k) - (q : k)⁻¹) ^ 2 * rootExp q (2 : ZMod ℓ) * (1 - rootExp q (2 : ZMod ℓ)) * e5
  intro h
  refine ⟨hval h, mul_right_cancel₀ (rootExp_ne_zero (q := q) (2 * h - 2 * (n : ZMod ℓ))) ?_⟩
  have e3 := hconst h
  rw [hc, rootExp_add hq _ (2 * h - 2 * (n : ZMod ℓ))] at e3
  have e5 : v n h = κ n *
      rootExp q (((n : ZMod ℓ) - 1) * (h - 2 * (n : ZMod ℓ)) - (2 : ZMod ℓ)⁻¹ * h * h) := rfl
  linear_combination v (n + 1) h * (hgap h).2 +
    (rootExp q (2 * h - 2 * (n : ZMod ℓ)) + 1) * e3 +
    ((q : k) - (q : k)⁻¹) ^ 2 * rootExp q (2 * h - 2 * (n : ZMod ℓ)) * hshift h +
    ((q : k) - (q : k)⁻¹) ^ 2 * rootExp q (2 * h - 2 * (n : ZMod ℓ)) *
      (rootExp q (2 * h - 2 * (n : ZMod ℓ)) + 1) * e5

/-- The seed of level `M` is that of a family `v` with both recursions and
`D n h = (n - 1 - h) v n h`, if the two agree at the weights `M - 1 - 2 t`. -/
theorem IsJet.seed_eq (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) (hℓ : 3 ≤ ℓ)
    (h2 : (2 : k) ≠ 0) {f : k[X]} {p D v : ℕ → ZMod ℓ → k} (hf : IsJet q f p D) {M : ℕ}
    (hM : M < ℓ)
    (hv : ∀ n : ℕ, n + 1 < ℓ → ∀ h,
      (casimirValue q h - casimirValue q (h - 2 * ((n : ZMod ℓ) + 1))) * v (n + 1) h =
        ((q : k) - (q : k)⁻¹) ^ 2 * (v n h - v n (h - 2)) ∧
      (casimirDeriv q h - casimirDeriv q (h - 2 * ((n : ZMod ℓ) + 1))) * v (n + 1) h =
        -(((q : k) - (q : k)⁻¹) ^ 2 * (v n h + v n (h - 2))))
    (h0 : ∀ t ≤ M, f.eval (casimirValue q ((M : ZMod ℓ) - 1 - 2 * (t : ZMod ℓ))) =
        v 0 ((M : ZMod ℓ) - 1 - 2 * (t : ZMod ℓ)) ∧
      (derivative f).eval (casimirValue q ((M : ZMod ℓ) - 1 - 2 * (t : ZMod ℓ))) *
          casimirDeriv q ((M : ZMod ℓ) - 1 - 2 * (t : ZMod ℓ)) =
        -((M : k) - 2 * (t : k)) * v 0 ((M : ZMod ℓ) - 1 - 2 * (t : ZMod ℓ))) :
    p M ((M : ZMod ℓ) - 1) = v M ((M : ZMod ℓ) - 1) := by
  obtain ⟨a0, a1, -, a3, a4, a5⟩ := hf
  set w : ℕ → ZMod ℓ := fun t => (M : ZMod ℓ) - 1 - 2 * (t : ZMod ℓ) with hw
  suffices key : ∀ n t : ℕ, t + n ≤ M → p n (w t) = v n (w t) ∧
      D n (w t) = ((n : k) - ((M : k) - 2 * (t : k))) * v n (w t) by
    simpa [hw] using (key M 0 (by omega)).1
  intro n
  induction n with
  | zero =>
    intro t ht
    refine ⟨(a0 _).trans (h0 t ht).1, ((a1 _).trans (h0 t ht).2).trans ?_⟩
    rw [Nat.cast_zero]; ring
  | succ n ih =>
    intro t ht
    obtain ⟨i0, i1⟩ := ih t (by omega)
    obtain ⟨i0', i1'⟩ := ih (t + 1) (by omega)
    have hw1 : w (t + 1) = w t - 2 := by simp only [hw]; push_cast; ring
    rw [hw1] at i0' i1'
    push_cast at i1'
    obtain ⟨v0, v1⟩ := hv n (by omega) (w t)
    have e0 := a4 n (w t)
    have e1 := a5 n (w t)
    rw [i0, i0'] at e0
    rw [i1, i1'] at e1
    have hn1 : ((n : ZMod ℓ) + 1) ≠ 0 := fun e => by
      have := (ZMod.natCast_eq_zero_iff (n + 1) ℓ).1 (by push_cast; exact e)
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    by_cases hs : w t = n
    · -- the seed weight: only the differentiated recursion speaks
      have hMt : M = n + 1 + 2 * t := by
        have e : ((M : ℕ) : ZMod ℓ) = ((n + 1 + 2 * t : ℕ) : ZMod ℓ) := by
          simp only [hw] at hs
          push_cast
          linear_combination hs
        rcases Nat.lt_or_ge (n + 1 + 2 * t) ℓ with hl | hl
        · exact eq_of_natCast_eq hl (by omega) e
        · exact (eq_of_natCast_eq hM (by omega) e.symm).symm
      have hanti : D (n + 1) (w t) = 0 := by
        have e := a3 (n + 1) (w t)
        rw [show 2 * ((n + 1 : ℕ) : ZMod ℓ) - 2 - w t = w t by rw [hs]; push_cast; ring] at e
        exact (mul_eq_zero.1 (show (2 : k) * D (n + 1) (w t) = 0 by linear_combination e)
          ).resolve_left h2
      have hgap : casimirDeriv q (w t) - casimirDeriv q (w t - 2 * ((n : ZMod ℓ) + 1)) ≠ 0 := by
        rw [show w t - 2 * ((n : ZMod ℓ) + 1) = -2 - w t by rw [hs]; ring, casimirDeriv_reflect,
          sub_neg_eq_add, ← two_mul, casimirDeriv_eq hζ hℓ, hs]
        exact mul_ne_zero h2 (mul_ne_zero (rootExp_sub_inv_ne_zero hζ hℓ)
          (quantumNumber_ne_zero hζ hodd hℓ hn1))
      have hMk : (M : k) = (n : k) + 1 + 2 * (t : k) := by rw [hMt]; push_cast; ring
      rw [hanti, mul_zero, add_zero, hMk] at e1
      have hp : p (n + 1) (w t) = v (n + 1) (w t) := mul_left_cancel₀ hgap (by
        linear_combination e1 - v1)
      refine ⟨hp, ?_⟩
      rw [hanti, hMk]; push_cast; ring
    · have hgap : casimirValue q (w t) - casimirValue q (w t - 2 * ((n : ZMod ℓ) + 1)) ≠ 0 := by
        rw [casimirValue_sub hζ hℓ]
        exact mul_ne_zero (pow_ne_zero _ (rootExp_sub_inv_ne_zero hζ hℓ))
          (mul_ne_zero (quantumNumber_ne_zero hζ hodd hℓ hn1)
            (quantumNumber_ne_zero hζ hodd hℓ (sub_ne_zero.2 hs)))
      have hp : p (n + 1) (w t) = v (n + 1) (w t) := mul_left_cancel₀ hgap (e0.trans v0.symm)
      refine ⟨hp, mul_left_cancel₀ hgap ?_⟩
      rw [hp] at e1
      push_cast
      linear_combination e1 - v1 - ((n : k) + 1 - ((M : k) - 2 * (t : k))) * v0

end HenningsSmall

end
