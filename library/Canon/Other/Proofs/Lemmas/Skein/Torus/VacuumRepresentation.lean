import Canon.Other.Proofs.Lemmas.DiagramAlgebra.ChebyshevQuantumInteger
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial
import Mathlib.Algebra.Ring.Regular
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The vacuum representation of the symmetric quantum torus

The Weyl element of exponents `v = (p, q)` acts on two-sided sequences by
`(e v f) n = (-1) ^ (p + q) A ^ (-p q - 2 n p) f (n + q)`, and the product of those of `v`
and `w` is `A ^ det(v, w)` times that of `v + w`.
The symmetric elements `e v + e (-v)` keep sequences odd. The quantum integers form an eigenvector
of the symmetric meridian and the evaluation at `1` one of the symmetric longitude, both with
eigenvalue `-A² - A⁻²`. For a parameter that is no root of unity the pairing of the symmetric
elements through these two vectors is nondegenerate.
-/

noncomputable section

open Finset

namespace Canon.Skein.Torus.Vacuum

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The value of a trivial circle. -/
def circleValue : R := -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)

/-- The factor of the Weyl element of exponents `v` at the place `n`. -/
def factor (v : ℤ × ℤ) (n : ℤ) : Rˣ :=
  (-1) ^ (v.1 + v.2) * A ^ (-(v.1 * v.2) - 2 * n * v.1)

/-- The Weyl element of exponents `v` as an operator on two-sided sequences. -/
def weyl (v : ℤ × ℤ) : (ℤ → R) →ₗ[R] ℤ → R :=
  LinearMap.pi fun n => (factor A v n : R) • LinearMap.proj (n + v.2)

lemma weyl_apply (v : ℤ × ℤ) (f : ℤ → R) (n : ℤ) :
    weyl A v f n = (factor A v n : R) * f (n + v.2) := rfl

/-- The factors of two Weyl elements multiply to that of the sum times a power of the parameter. -/
lemma factor_mul (v w : ℤ × ℤ) (n : ℤ) :
    factor A v n * factor A w (n + v.2) =
      A ^ (v.1 * w.2 - v.2 * w.1) * factor A (v + w) n := by
  simp only [factor, Prod.fst_add, Prod.snd_add]
  rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, mul_left_comm (A ^ _), ← zpow_add]
  congr 2 <;> ring

/-- The product rule of the Weyl elements. -/
lemma weyl_weyl (v w : ℤ × ℤ) (f : ℤ → R) :
    weyl A v (weyl A w f) =
      ((A ^ (v.1 * w.2 - v.2 * w.1) : Rˣ) : R) • weyl A (v + w) f := by
  funext n
  simp only [Pi.smul_apply, weyl_apply, smul_eq_mul, ← mul_assoc, ← Units.val_mul, factor_mul,
    Prod.snd_add, add_assoc]

/-- The symmetric element of exponents `v` as an operator. -/
def symm (v : ℤ × ℤ) : (ℤ → R) →ₗ[R] ℤ → R := weyl A v + weyl A (-v)

lemma symm_apply (v : ℤ × ℤ) (f : ℤ → R) (n : ℤ) :
    symm A v f n =
      (factor A v n : R) * f (n + v.2) + (factor A (-v) n : R) * f (n - v.2) := by
  simp [symm, weyl_apply, sub_eq_add_neg]

/-- The symmetric element of opposite exponents is the same. -/
lemma symm_neg (v : ℤ × ℤ) : symm A (-v) = symm A v := by
  rw [symm, symm, neg_neg, add_comm]

/-- The product-to-sum identity of the symmetric operators. -/
lemma symm_symm (v w : ℤ × ℤ) (f : ℤ → R) :
    symm A v (symm A w f) =
      ((A ^ (v.1 * w.2 - v.2 * w.1) : Rˣ) : R) • symm A (v + w) f +
        ((A ^ (-(v.1 * w.2 - v.2 * w.1)) : Rˣ) : R) • symm A (v - w) f := by
  simp only [symm, LinearMap.add_apply, map_add, weyl_weyl, Prod.fst_neg, Prod.snd_neg,
    smul_add, neg_add, mul_neg, neg_mul, neg_neg, sub_eq_add_neg]
  abel

/-- The symmetric operators keep sequences odd. -/
lemma symm_odd (v : ℤ × ℤ) {f : ℤ → R} (hf : ∀ n, f (-n) = -f n) (n : ℤ) :
    symm A v f (-n) = -symm A v f n := by
  rw [symm_apply, symm_apply, show factor A v (-n) = factor A (-v) n from ?_,
    show factor A (-v) (-n) = factor A v n from ?_, show -n + v.2 = -(n - v.2) by ring,
    show -n - v.2 = -(n + v.2) by ring, hf, hf]
  · ring
  all_goals
    simp only [factor, Prod.fst_neg, Prod.snd_neg]
    rw [← neg_add, zpow_neg, ← inv_zpow, inv_neg, inv_one]
    congr 2
    ring

lemma qInt_sq_zero : qInt (A ^ 2) 0 = 0 := by simp [qInt, qNat]

lemma qInt_sq_one : qInt (A ^ 2) 1 = 1 := by simp [qInt, qNat]

/-- The recurrence of the quantum integers in `A²`. -/
lemma qInt_sq_add_one (n : ℤ) :
    qInt (A ^ 2) (n + 1) + qInt (A ^ 2) (n - 1) =
      ((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) * qInt (A ^ 2) n := by
  have h : ∀ m : ℕ, qInt (A ^ 2) ((m : ℤ) + 1) + qInt (A ^ 2) ((m : ℤ) - 1) =
      ((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) * qInt (A ^ 2) m := by
    intro m
    rcases m with _ | k
    · simp [qInt_sq_zero, qInt_sq_one]
    · rw [show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by push_cast; ring,
        show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring, qInt_natCast, qInt_natCast,
        qInt_natCast, qNat_add_two]
      simp only [← inv_pow, Units.val_pow_eq_pow_val]
      ring
  rcases n.eq_nat_or_neg with ⟨m, rfl | rfl⟩
  · exact h m
  · rw [show -(m : ℤ) + 1 = -((m : ℤ) - 1) by ring, show -(m : ℤ) - 1 = -((m : ℤ) + 1) by ring,
      qInt_neg, qInt_neg, qInt_neg]
    linear_combination -h m

/-- The matrix coefficient between the two eigenvectors. -/
def coefficient (v : ℤ × ℤ) : R := symm A v (qInt (A ^ 2)) 1

lemma factor_zero_one (n : ℤ) : (factor A (0, 1) n : R) = -1 := by
  simp [factor]

lemma factor_zero_neg_one (n : ℤ) : (factor A (-(0, 1)) n : R) = -1 := by
  simp [factor]

/-- The symmetric meridian multiplies the quantum integers by the value of a circle. -/
lemma symm_meridian_qInt :
    symm A (0, 1) (qInt (A ^ 2)) = circleValue A • qInt (A ^ 2) := by
  funext n
  rw [symm_apply, factor_zero_one, factor_zero_neg_one, Pi.smul_apply, smul_eq_mul, circleValue]
  linear_combination -qInt_sq_add_one A n

/-- The value of a symmetric power of the longitude at a place. -/
lemma symm_longitude_apply (m : ℤ) (f : ℤ → R) (n : ℤ) :
    symm A (m, 0) f n =
      (((-1) ^ m * A ^ (-(2 * n * m)) : Rˣ) : R) * f n +
        (((-1) ^ m * A ^ (2 * n * m) : Rˣ) : R) * f n := by
  rw [symm_apply, factor, factor, Prod.fst_neg, Prod.snd_neg, add_zero, sub_zero, neg_zero,
    add_zero, add_zero, mul_zero, mul_zero, neg_zero, zero_sub, zero_sub, mul_neg, neg_neg,
    show ((-1 : Rˣ) ^ (-m)) = (-1) ^ m by rw [← inv_zpow', inv_neg, inv_one]]

/-- The evaluation at `1` is an eigenvector of the symmetric longitude. -/
lemma symm_longitude_one (f : ℤ → R) :
    symm A (1, 0) f 1 = circleValue A * f 1 := by
  rw [symm_longitude_apply, circleValue]
  simp
  ring

lemma coefficient_neg (v : ℤ × ℤ) : coefficient A (-v) = coefficient A v := by
  rw [coefficient, symm_neg, coefficient]

lemma coefficient_zero : coefficient A 0 = 2 := by
  rw [coefficient, symm_apply]
  simp [factor, qInt_sq_one, one_add_one_eq_two]

lemma coefficient_longitude : coefficient A (1, 0) = circleValue A := by
  rw [coefficient, symm_longitude_one, qInt_sq_one, mul_one]

lemma coefficient_meridian : coefficient A (0, 1) = circleValue A := by
  rw [coefficient, symm_meridian_qInt, Pi.smul_apply, qInt_sq_one, smul_eq_mul, mul_one]

/-- The coefficient of the diagonal: a trivial circle with one twist of its framing. -/
lemma coefficient_diagonal : coefficient A (1, 1) = -(↑A⁻¹ : R) ^ 3 * circleValue A := by
  have h2 : qInt (A ^ 2) 2 = (A : R) ^ 2 + (↑A⁻¹ : R) ^ 2 := by
    simpa [qInt_sq_one, qInt_sq_zero] using qInt_sq_add_one A 1
  rw [coefficient, symm_apply]
  simp [factor, h2, qInt_sq_zero, circleValue, -Nat.cast_ofNat]
  ring

/-- Left multiplication by the longitude multiplies coefficients by the value of a circle. -/
lemma coefficient_left (v : ℤ × ℤ) :
    ((A ^ v.2 : Rˣ) : R) * coefficient A ((1, 0) + v) +
        ((A ^ (-v.2) : Rˣ) : R) * coefficient A ((1, 0) - v) =
      circleValue A * coefficient A v := by
  have h := congrArg (fun g => g 1) (symm_symm A (1, 0) v (qInt (A ^ 2)))
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, symm_longitude_one] at h
  simpa [coefficient] using h.symm

/-- Right multiplication by the meridian multiplies coefficients by the value of a circle. -/
lemma coefficient_right (v : ℤ × ℤ) :
    ((A ^ v.1 : Rˣ) : R) * coefficient A (v + (0, 1)) +
        ((A ^ (-v.1) : Rˣ) : R) * coefficient A (v - (0, 1)) =
      circleValue A * coefficient A v := by
  have h := congrArg (fun g => g 1) (symm_symm A v (0, 1) (qInt (A ^ 2)))
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, symm_meridian_qInt, map_smul] at h
  simpa [coefficient] using h.symm

/-- A two-sided sequence with a three term recurrence of unit ends that vanishes at `0` and `1`
vanishes. -/
lemma eq_zero_of_recurrence {x : ℤ → Rˣ} {c : R} {a : ℤ → R}
    (h : ∀ n, c * a n = (x n : R) * a (n + 1) + (↑(x n)⁻¹ : R) * a (n - 1))
    (h₀ : a 0 = 0) (h₁ : a 1 = 0) (n : ℤ) : a n = 0 := by
  suffices ∀ n, a n = 0 ∧ a (n + 1) = 0 from (this n).1
  intro n
  induction n using Int.induction_on with
  | zero => exact ⟨h₀, by simpa using h₁⟩
  | succ k ih =>
    refine ⟨ih.2, (x ((k : ℤ) + 1)).isUnit.mul_right_eq_zero.1 ?_⟩
    have := h ((k : ℤ) + 1)
    simp only [ih.1, ih.2, add_sub_cancel_right, mul_zero, add_zero] at this
    exact this.symm
  | pred k ih =>
    refine ⟨(x (-(k : ℤ)))⁻¹.isUnit.mul_right_eq_zero.1 ?_, by simpa using ih.1⟩
    have := h (-(k : ℤ))
    simp only [ih.1, ih.2, mul_zero, zero_add] at this
    exact this.symm

/-- A function of the exponents with the values at `(0, 0)`, `(1, 0)`, `(0, 1)` and `(1, 1)` and
the two eigenvalue identities of the coefficient is the coefficient. -/
theorem eq_coefficient {F : ℤ × ℤ → R} (hneg : ∀ v, F (-v) = F v) (h₀ : F 0 = 2)
    (hl : F (1, 0) = circleValue A) (hm : F (0, 1) = circleValue A)
    (hd : F (1, 1) = -(↑A⁻¹ : R) ^ 3 * circleValue A)
    (hleft : ∀ v : ℤ × ℤ, ((A ^ v.2 : Rˣ) : R) * F ((1, 0) + v) +
      ((A ^ (-v.2) : Rˣ) : R) * F ((1, 0) - v) = circleValue A * F v)
    (hright : ∀ v : ℤ × ℤ, ((A ^ v.1 : Rˣ) : R) * F (v + (0, 1)) +
      ((A ^ (-v.1) : Rˣ) : R) * F (v - (0, 1)) = circleValue A * F v)
    (v : ℤ × ℤ) : F v = coefficient A v := by
  rw [← sub_eq_zero]
  set D : ℤ × ℤ → R := fun v => F v - coefficient A v with hD
  have hn : ∀ v, D (-v) = D v := fun v => by simp [hD, hneg, coefficient_neg]
  have hL : ∀ p q : ℤ, circleValue A * D (p, q) =
      ((A ^ q : Rˣ) : R) * D (p + 1, q) + ((A ^ (-q) : Rˣ) : R) * D (p - 1, q) := by
    intro p q
    rw [← hn (p - 1, q)]
    have e1 := hleft (p, q)
    have e2 := coefficient_left A (p, q)
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk, zero_add, zero_sub] at e1 e2
    simp only [hD, Prod.neg_mk, neg_sub, add_comm p 1]
    linear_combination e2 - e1
  have hR : ∀ p q : ℤ, circleValue A * D (p, q) =
      ((A ^ p : Rˣ) : R) * D (p, q + 1) + ((A ^ (-p) : Rˣ) : R) * D (p, q - 1) := by
    intro p q
    have e1 := hright (p, q)
    have e2 := coefficient_right A (p, q)
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero] at e1 e2
    simp only [hD]
    linear_combination e2 - e1
  have row : ∀ q : ℤ, D (0, q) = 0 → D (1, q) = 0 → ∀ p, D (p, q) = 0 := fun q a b =>
    eq_zero_of_recurrence (x := fun _ => A ^ q) (c := circleValue A)
      (fun p => by simpa [zpow_neg] using hL p q) a b
  have col : ∀ p : ℤ, D (p, 0) = 0 → D (p, 1) = 0 → ∀ q, D (p, q) = 0 := fun p a b =>
    eq_zero_of_recurrence (x := fun _ => A ^ p) (c := circleValue A)
      (fun q => by simpa [zpow_neg] using hR p q) a b
  exact col v.1
    (row 0 (by simp only [hD, show ((0, 0) : ℤ × ℤ) = 0 from rfl, h₀, coefficient_zero, sub_self])
      (by simp [hD, hl, coefficient_longitude]) v.1)
    (row 1 (by simp [hD, hm, coefficient_meridian]) (by simp [hD, hd, coefficient_diagonal]) v.1)
    v.2

variable {A}

/-- Powers of a unit of infinite order separate integers. -/
lemma zpow_injective_of_ne_one (hA : ∀ n : ℕ, 0 < n → A ^ n ≠ 1) :
    Function.Injective fun k : ℤ => A ^ k :=
  injective_zpow_iff_not_isOfFinOrder.2 fun h => by
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    exact hA n hn h1

/-- Distinct elements of a domain have independent sequences of powers. -/
lemma eq_zero_of_sum_mul_pow [IsDomain R] {ι : Type*} {s : Finset ι} {c f : ι → R}
    (hf : Set.InjOn f s) (h : ∀ m : ℕ, ∑ i ∈ s, c i * f i ^ m = 0) : ∀ i ∈ s, c i = 0 := by
  have hli : LinearIndependent R fun x : {x // x ∈ s} =>
      ((powersHom R (f x.1) : Multiplicative ℕ →* R) : Multiplicative ℕ → R) := by
    refine (linearIndependent_monoidHom (Multiplicative ℕ) R).comp
      (fun x : {x // x ∈ s} => powersHom R (f x.1)) fun x y e => ?_
    exact Subtype.ext (hf x.2 y.2 (by simpa using DFunLike.congr_fun e (Multiplicative.ofAdd 1)))
  intro i hi
  refine Fintype.linearIndependent_iff.1 hli (fun x => c x.1) ?_ ⟨i, hi⟩
  funext m
  simpa [Finset.sum_attach s fun x => c x * f x ^ m.toAdd] using h m.toAdd

/-- A quantum integer at a parameter of infinite order is nonzero away from zero. -/
lemma qInt_sq_ne_zero (hA : ∀ n : ℕ, 0 < n → A ^ n ≠ 1) {n : ℤ} (hn : n ≠ 0) :
    qInt (A ^ 2) n ≠ 0 := fun h => by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  all_goals
    simp only [qInt_natCast, qInt_neg, neg_eq_zero] at h
    have e := sub_inv_mul_qNat (A ^ 2) m
    rw [h, mul_zero, eq_comm, sub_eq_zero, Units.val_inj, ← zpow_natCast A 2, ← zpow_mul,
      ← zpow_mul] at e
    have := zpow_injective_of_ne_one hA e
    push_cast at this
    omega

/-- An odd sequence all of whose coefficients against symmetric elements vanish is zero. -/
lemma eq_zero_of_coefficient {g : ℤ → R} (hodd : ∀ n, g (-n) = -g n) (hg0 : g 0 = 0)
    (h1 : g 1 = 0) (h : ∀ v, symm A v g 1 = 0) (n : ℤ) : g n = 0 := by
  have step : ∀ m : ℕ, g m = 0 ∧ g (m + 1) = 0 := by
    intro m
    induction m with
    | zero => exact ⟨by simpa using hg0, by simpa using h1⟩
    | succ m ih =>
      refine ⟨by simpa using ih.2, ?_⟩
      have e := h (0, (m : ℤ) + 1)
      simp only [symm_apply, factor, Prod.neg_mk, neg_zero, zero_add, zero_mul,
        mul_zero, sub_zero, zpow_zero, mul_one] at e
      rw [show (1 : ℤ) - ((m : ℤ) + 1) = -(m : ℤ) by ring, hodd, ih.1, neg_zero, mul_zero,
        add_zero, Units.mul_right_eq_zero] at e
      rw [← e]
      congr 1
      push_cast
      ring
  rcases n.eq_nat_or_neg with ⟨m, rfl | rfl⟩
  · exact (step m).1
  · rw [hodd, (step m).1, neg_zero]

/-- A combination of Weyl elements that kills the images of the quantum integers under all
symmetric powers of the longitude has no nonzero coefficient. -/
lemma eq_zero_of_weyl [IsDomain R] (hA : ∀ n : ℕ, 0 < n → A ^ n ≠ 1) {T : Finset (ℤ × ℤ)}
    {d : ℤ × ℤ → R}
    (h : ∀ (m : ℕ) (n : ℤ), ∑ v ∈ T, d v * weyl A v (symm A (m, 0) (qInt (A ^ 2))) n = 0) :
    ∀ v ∈ T, d v = 0 := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ v ∈ T, v.2.natAbs ≤ B := ⟨T.sup fun v => v.2.natAbs,
    fun v hv => Finset.le_sup (f := fun v : ℤ × ℤ => v.2.natAbs) hv⟩
  have key : ∀ (n : ℕ), B < n → ∀ j : ℤ,
      ∑ v ∈ T with v.2 = j, d v * (factor A v n : R) = 0 := by
    intro n hn
    set J := T.image Prod.snd
    set C : ℤ → R := fun j => ∑ v ∈ T with v.2 = j, d v * (factor A v n : R)
    have hpos : ∀ j ∈ J, 0 < (n : ℤ) + j := by
      intro j hj
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hj
      have := hB v hv
      omega
    have hz := eq_zero_of_sum_mul_pow (s := J ×ˢ ({1, -1} : Finset ℤ))
      (c := fun x => C x.1 * qInt (A ^ 2) ((n : ℤ) + x.1))
      (f := fun x => (((-1) * A ^ (2 * ((n : ℤ) + x.1) * x.2) : Rˣ) : R)) ?_ ?_
    · intro j
      by_cases hj : j ∈ J
      · have := hz (j, 1) (Finset.mem_product.2 ⟨hj, by simp⟩)
        exact (mul_eq_zero.1 this).resolve_right (qInt_sq_ne_zero hA (hpos j hj).ne')
      · exact Finset.sum_eq_zero fun v hv =>
          absurd (Finset.mem_image.2 ⟨v, (Finset.mem_filter.1 hv).1, (Finset.mem_filter.1 hv).2⟩) hj
    · rintro ⟨j, s⟩ hjs ⟨j', s'⟩ hjs' e
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton] at hjs hjs'
      simp only [Units.val_inj, mul_right_inj] at e
      have he : 2 * ((n : ℤ) + j) * s = 2 * ((n : ℤ) + j') * s' := zpow_injective_of_ne_one hA e
      have hj := hpos j hjs.1
      have hj' := hpos j' hjs'.1
      rcases hjs.2 with rfl | rfl <;> rcases hjs'.2 with rfl | rfl <;>
        simp only [mul_one, mul_neg, Prod.mk.injEq, and_true] at he ⊢ <;> omega
    · intro m
      rw [Finset.sum_product, ← h m n,
        ← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := J)
          fun v hv => Finset.mem_image_of_mem _ hv]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_pair (by decide), ← mul_add, mul_assoc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [weyl_apply, (Finset.mem_filter.1 hv).2, symm_longitude_apply, ← mul_assoc, mul_comm _
        (qInt (A ^ 2) _), ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val]
      simp only [← zpow_natCast, mul_zpow, ← zpow_mul]
      ring_nf
  intro w hw
  have hz := eq_zero_of_sum_mul_pow (s := {v ∈ T | v.2 = w.2})
    (c := fun v => d v * (factor A v ((B : ℤ) + 1) : R))
    (f := fun v => ((A ^ (-(2 * v.1)) : Rˣ) : R)) ?_ ?_
  · exact (factor A w _).mul_left_eq_zero.1 (hz w (Finset.mem_filter.2 ⟨hw, rfl⟩))
  · intro v hv v' hv' e
    have := zpow_injective_of_ne_one hA (Units.val_injective e)
    have h1 := (Finset.mem_filter.1 hv).2
    have h2 := (Finset.mem_filter.1 hv').2
    exact Prod.ext (by omega) (h1.trans h2.symm)
  · intro m
    rw [← key (B + 1 + m) (by omega) w.2]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 2
    simp only [factor, ← zpow_natCast, ← zpow_mul, mul_assoc, ← zpow_add]
    congr 2
    push_cast
    ring

/-- The exponents up to sign, zero left out: one half of the lattice. -/
abbrev Half : Type := {v : ℤ × ℤ // 0 < v.1 ∨ v.1 = 0 ∧ 0 < v.2}

/-- The identity and the symmetric elements are independent as forms in the symmetric elements
on either side: a combination killed by all these pairings is zero. -/
theorem eq_zero_of_pairing [IsDomain R] (hA : ∀ n : ℕ, 0 < n → A ^ n ≠ 1) {c₀ : R}
    {c : Half →₀ R}
    (h : ∀ a : Option (ℤ × ℤ), ∀ m : ℕ,
      a.elim (LinearMap.id (R := R) (M := ℤ → R)) (symm A)
        (c₀ • symm A (m, 0) (qInt (A ^ 2)) +
          c.sum fun v r => r • symm A v.1 (symm A (m, 0) (qInt (A ^ 2)))) 1 = 0) :
    c₀ = 0 ∧ c = 0 := by
  classical
  let pos : Half ↪ ℤ × ℤ := ⟨fun v => v.1, Subtype.val_injective⟩
  let neg : Half ↪ ℤ × ℤ := ⟨fun v => -v.1, fun _ _ e => Subtype.ext (neg_injective e)⟩
  let d : ℤ × ℤ →₀ R := Finsupp.single 0 c₀ + c.embDomain pos + c.embDomain neg
  have hsum : ∀ (m : ℕ) (n : ℤ),
      d.sum (fun v r => r * weyl A v (symm A (m, 0) (qInt (A ^ 2))) n) =
        (c₀ • symm A (m, 0) (qInt (A ^ 2)) +
          c.sum fun v r => r • symm A v.1 (symm A (m, 0) (qInt (A ^ 2)))) n := by
    intro m n
    rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_single_index (zero_mul _), Finsupp.sum_embDomain, Finsupp.sum_embDomain,
      add_assoc, ← Finsupp.sum_add, Pi.add_apply, Pi.smul_apply, Finsupp.sum_apply']
    congr 1
    · simp [weyl_apply, factor]
    · refine Finset.sum_congr rfl fun v _ => ?_
      show c v * weyl A v.1 _ n + c v * weyl A (-v.1) _ n = (c v • symm A v.1 _) n
      rw [Pi.smul_apply, smul_eq_mul, ← mul_add]
      rfl
  have hd : ∀ v, d v = 0 := by
    intro v
    by_contra hv
    refine hv (eq_zero_of_weyl hA (T := d.support) (d := d) (fun m n => ?_) v
      (Finsupp.mem_support_iff.2 hv))
    refine (hsum m n).trans ?_
    set g := c₀ • symm A (m, 0) (qInt (A ^ 2)) +
      c.sum fun v r => r • symm A v.1 (symm A (m, 0) (qInt (A ^ 2))) with hg
    have hw : ∀ n, symm A ((m : ℤ), 0) (qInt (A ^ 2)) (-n) =
        -symm A ((m : ℤ), 0) (qInt (A ^ 2)) n := symm_odd A _ (qInt_neg (A ^ 2))
    have hw0 : symm A ((m : ℤ), 0) (qInt (A ^ 2)) 0 = 0 := by
      simp [symm_longitude_apply, qInt_sq_zero]
    refine eq_zero_of_coefficient (g := g) (fun k => ?_) ?_ (h none m) (fun w => h (some w) m) n
    · simp only [hg, Pi.add_apply, Pi.smul_apply, hw, Finsupp.sum, Finset.sum_apply,
        symm_odd A _ hw, smul_neg, Finset.sum_neg_distrib, neg_add]
    · simp only [hg, Pi.add_apply, Pi.smul_apply, Finsupp.sum_apply', hw0, smul_zero, zero_add]
      refine Finset.sum_eq_zero fun v _ => ?_
      show c v • symm A v.1 _ 0 = 0
      rw [symm_apply, zero_add, zero_sub, hw]
      have hf : factor A (-v.1) 0 = factor A v.1 0 := by
        rw [factor, factor, Prod.fst_neg, Prod.snd_neg, ← neg_add, zpow_neg, ← inv_zpow, inv_neg,
          inv_one]
        simp
      simp [hf]
  have hne : ∀ v : Half, v.1 ≠ 0 ∧ ∀ w : Half, -w.1 ≠ v.1 := fun v =>
    ⟨fun e => by have := v.2; simp [e] at this, fun w e => by
      have := v.2; have := w.2; simp only [← e, Prod.fst_neg, Prod.snd_neg] at *; omega⟩
  refine ⟨?_, Finsupp.ext fun v => ?_⟩
  · have := hd 0
    simp only [d, Finsupp.add_apply, Finsupp.single_eq_same] at this
    rwa [Finsupp.embDomain_of_notMem_range, Finsupp.embDomain_of_notMem_range, add_zero,
      add_zero] at this
    · rintro ⟨v, e⟩
      exact (hne v).1 (neg_eq_zero.1 e)
    · rintro ⟨v, e⟩
      exact (hne v).1 e
  · have := hd v.1
    simp only [d, Finsupp.add_apply, Finsupp.single_eq_of_ne (hne v).1] at this
    rwa [show v.1 = pos v from rfl, Finsupp.embDomain_apply_self, Finsupp.embDomain_of_notMem_range,
      zero_add, add_zero] at this
    rintro ⟨w, e⟩
    exact (hne v).2 w e

end Canon.Skein.Torus.Vacuum

end
