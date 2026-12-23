import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Weight
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Multiset.Bind
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Integrality of the cyclotomic expansion of one component

In a state sum for a coloured link a component meets crossings, at which its height above the base
label `a` goes up or down. With `b = n - a`, a step down through `k` levels below `o` has the
coefficient `{b-o+k}_k`, a step up the coefficient `[a+o, k]`. If the levels passed upwards are
those passed downwards, then for an exponent `e` of the right parity the sum of the products over
`a + b = n` is an integral combination of the `s_p(n)`.

The proof writes the product, over the fraction field, as `∑_l D_l(v^(b-a)) [a, l] {b+l}_l` with
Laurent polynomials `D_l`, sees from the values at `a = l` that they are integral, and applies the
expansion of the weight sums.
-/

noncomputable section

open Finset LaurentPolynomial

namespace Canon

/-- The levels passed by a step of length `k` whose upper end is `o`. -/
def stepLevels (x : ℤ × ℕ) : Multiset ℤ := (Multiset.range x.2).map fun j : ℕ => x.1 - j

section Def

variable {R : Type*} [CommRing R] (v : Rˣ) (e : ℤ) (up down : Multiset (ℤ × ℕ))

/-- The product along the steps of one component, at the base label `a` and its complement `b`. -/
def walkWeight (a b : ℕ) : R :=
  ((v ^ (((b : ℤ) - a) * e) : Rˣ) : R) * (up.map fun x => qChoose v (a + x.1) x.2).prod *
    (down.map fun x => qBraceProd v (b - x.1 + x.2) x.2).prod

/-- The function of the colour given by the steps of one component. -/
def walkSum (n : ℕ) : R := ∑ x ∈ antidiagonal n, walkWeight v e up down x.1 x.2

lemma map_walkWeight {S : Type*} [CommRing S] (φ : R →+* S) (a b : ℕ) :
    φ (walkWeight v e up down a b) =
      walkWeight (Units.map (φ : R →* S) v) e up down a b := by
  simp [walkWeight, map_multiset_prod, Multiset.map_map, map_qChoose,
    map_qBraceProd, ← map_zpow]

lemma map_walkSum {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) :
    φ (walkSum v e up down n) = walkSum (Units.map (φ : R →* S) v) e up down n := by
  simp [walkSum, map_walkWeight]

/-- `{i + b}` as a Laurent polynomial in `v ^ b`. -/
private def lowerBrace (i : ℤ) : R[T;T⁻¹] :=
  C ((v ^ i : Rˣ) : R) * T 1 - C ((v ^ (-i) : Rˣ) : R) * T (-1)

/-- `{b + l}_l` as a Laurent polynomial in `v ^ b`. -/
private def lowerBraceProd (l : ℕ) : R[T;T⁻¹] := ∏ i ∈ range l, lowerBrace v ((i : ℤ) + 1)

/-- The substitution of `v ^ (-a) y` for the variable. -/
private def shiftVariable (a : ℤ) : R[T;T⁻¹] →+* R[T;T⁻¹] :=
  eval₂ C (Units.map (C : R →+* R[T;T⁻¹]).toMonoidHom (v ^ (-a)) * (isUnit_T (R := R) 1).unit)

/-- The evaluation at `v ^ b`. -/
private def evalPower (b : ℤ) : R[T;T⁻¹] →+* R := eval₂ (RingHom.id R) (v ^ b)

private lemma evalPower_C_mul_T (b : ℤ) (r : R) (n : ℤ) :
    evalPower v b (C r * T n) = r * ((v ^ (b * n) : Rˣ) : R) := by
  rw [evalPower, eval₂_C_mul_T, RingHom.id_apply, ← zpow_mul]

private lemma evalPower_C (b : ℤ) (r : R) : evalPower v b (C r) = r :=
  eval₂_C _ _ _

private lemma evalPower_lowerBrace (b i : ℤ) :
    evalPower v b (lowerBrace v i) = qBrace v (b + i) := by
  simp only [lowerBrace, map_sub, evalPower_C_mul_T, qBrace, ← Units.val_mul, ← zpow_add]
  ring_nf

private lemma evalPower_lowerBraceProd (b : ℤ) (l : ℕ) :
    evalPower v b (lowerBraceProd v l) = qBraceProd v (b + l) l := by
  induction l with
  | zero => simp [lowerBraceProd]
  | succ l ih =>
    rw [lowerBraceProd, prod_range_succ, ← lowerBraceProd, map_mul, ih, evalPower_lowerBrace,
      qBraceProd_succ', mul_comm]
    push_cast
    ring_nf

/-- The powers of the unit `T` are the powers of `T`. -/
lemma unit_T_one_zpow (n : ℤ) :
    (((isUnit_T (R := R) 1).unit ^ n : R[T;T⁻¹]ˣ) : R[T;T⁻¹]) = T n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, ← T_add]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih,
      Units.inv_eq_of_mul_eq_one_right (a := T (-1)) (by
        rw [IsUnit.unit_spec, ← T_add, add_neg_cancel, T_zero]), ← T_add, sub_eq_add_neg]

private lemma shiftVariable_C_mul_T (a : ℤ) (r : R) (n : ℤ) :
    shiftVariable v a (C r * T n) = C (r * ((v ^ (-a * n) : Rˣ) : R)) * T n := by
  rw [shiftVariable, eval₂_C_mul_T, mul_zpow, Units.val_mul, unit_T_one_zpow, ← map_zpow,
    ← zpow_mul, map_mul C, ← mul_assoc]
  rfl

private lemma coeff_shiftVariable (a : ℤ) (f : R[T;T⁻¹]) (n : ℤ) :
    (shiftVariable v a f).coeff n = f.coeff n * ((v ^ (-a * n) : Rˣ) : R) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_mul]
  | C_mul_T m r =>
    rw [shiftVariable_C_mul_T, ← single_eq_C_mul_T, ← single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · simp

private lemma coeff_C_mul_T_mul (r : R) (m : ℤ) (f : R[T;T⁻¹]) (n : ℤ) :
    (C r * T m * f).coeff n = r * f.coeff (n - m) := by
  rw [← single_eq_C_mul_T]
  exact f.coeff_single_mul_eq_mul_coeff (n - m) fun m' _ => by omega

private lemma map_C_mul_T {S : Type*} [CommRing S] (φ : R →+* S) (r : R) (n : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ φ (C r * T n) = C (φ r) * T n := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.coe_mapRingHom]
  exact AddMonoidAlgebra.map_single φ.toAddMonoidHom r n

private lemma map_lowerBrace {S : Type*} [CommRing S] (φ : R →+* S) (i : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ φ (lowerBrace v i) =
      lowerBrace (Units.map (φ : R →* S) v) i := by
  rw [lowerBrace, map_sub, map_C_mul_T, map_C_mul_T]
  simp [lowerBrace, ← map_zpow]

private lemma map_C' {S : Type*} [CommRing S] (φ : R →+* S) (r : R) :
    AddMonoidAlgebra.mapRingHom ℤ φ (C r) = C (φ r) := by
  simpa [T_zero] using map_C_mul_T φ r 0

private lemma map_lowerBraceProd {S : Type*} [CommRing S] (φ : R →+* S) (l : ℕ) :
    AddMonoidAlgebra.mapRingHom ℤ φ (lowerBraceProd v l) =
      lowerBraceProd (Units.map (φ : R →* S) v) l := by
  simp [lowerBraceProd, map_prod, map_lowerBrace]

private lemma map_shiftVariable {S : Type*} [CommRing S] (φ : R →+* S) (a : ℤ) (f : R[T;T⁻¹]) :
    AddMonoidAlgebra.mapRingHom ℤ φ (shiftVariable v a f) =
      shiftVariable (Units.map (φ : R →* S) v) a (AddMonoidAlgebra.mapRingHom ℤ φ f) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
  simp only [AddMonoidAlgebra.coeff_mapRingHom, coeff_shiftVariable, map_mul]
  simp [← map_zpow]

/-- The product of the brackets and binomials along the steps, as a Laurent polynomial in
`v ^ b`. -/
private def stepProduct (a : ℕ) : R[T;T⁻¹] :=
  C ((v ^ (-(a : ℤ) * e) : Rˣ) : R) * T e *
    C ((up.map fun x => qChoose v (a + x.1) x.2).prod) *
      (down.map fun x => ∏ j ∈ range x.2, lowerBrace v ((j : ℤ) + 1 - x.1)).prod

private lemma evalPower_stepProduct (a b : ℕ) :
    evalPower v b (stepProduct v e up down a) = walkWeight v e up down a b := by
  rw [stepProduct, map_mul, map_mul, evalPower_C_mul_T, ← Units.val_mul, ← zpow_add]
  simp only [walkWeight, map_multiset_prod, Multiset.map_map, Function.comp_def, evalPower_C]
  rw [show -(a : ℤ) * e + (b : ℤ) * e = ((b : ℤ) - a) * e by ring]
  refine congrArg _ (congrArg Multiset.prod (Multiset.map_congr rfl fun x _ => ?_))
  rw [map_prod, qBraceProd, ← prod_range_reflect]
  refine prod_congr rfl fun j hj => ?_
  have := mem_range.1 hj
  rw [evalPower_lowerBrace, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring_nf

end Def

section Expansion

variable {K : Type*} [CommRing K] (v : Kˣ) (e : ℤ)

/-- `v^(2L-1) μ⁻¹ + v^(1-2L) μ`, in the variable `μ`. -/
private def levelPoly (L : ℤ) : K[T;T⁻¹] :=
  C ((v ^ (2 * L - 1) : Kˣ) : K) * T (-1) + C ((v ^ (1 - 2 * L) : Kˣ) : K) * T 1

private lemma mul_lowerBrace (a : ℤ) (L : ℤ) :
    C (qBrace v (a + L)) * lowerBrace v (1 - L) =
      C ((v ^ (a + 1) : Kˣ) : K) * T 1 + C ((v ^ (-(a + 1)) : Kˣ) : K) * T (-1) -
        shiftVariable v a (levelPoly v L) := by
  simp only [lowerBrace, levelPoly, qBrace, map_add, shiftVariable_C_mul_T, map_sub, mul_sub,
    sub_mul, ← mul_assoc, ← map_mul, ← Units.val_mul, ← zpow_add]
  ring_nf

/-- Multiplication of one term by the two brackets of a level. -/
private lemma term_mul_level (a l : ℕ) (L : ℤ) :
    C (qBinom v a l) * lowerBraceProd v l * (C (qBrace v (a + L)) * lowerBrace v (1 - L)) =
      C (qBrace v ((l : ℤ) + 1)) * (C (qBinom v a (l + 1)) * lowerBraceProd v (l + 1)) +
        shiftVariable v a (levelPoly v (-l) - levelPoly v L) *
          (C (qBinom v a l) * lowerBraceProd v l) := by
  have h₁ := mul_lowerBrace v a L
  have h₂ := mul_lowerBrace v a (-(l : ℤ))
  rw [show 1 - -(l : ℤ) = (l : ℤ) + 1 by ring, ← sub_eq_add_neg] at h₂
  have h₃ := congrArg (C : K →+* K[T;T⁻¹]) (qBinom_sub_mul v a l)
  simp only [map_mul, ← neg_sub (a : ℤ) l] at h₃
  rw [map_sub (shiftVariable v a), lowerBraceProd, lowerBraceProd, prod_range_succ]
  simp only [qBrace, neg_sub] at *
  linear_combination
    C (qBinom v a l) * (∏ i ∈ range l, lowerBrace v ((i : ℤ) + 1)) * (h₁ - h₂) -
      (∏ i ∈ range l, lowerBrace v ((i : ℤ) + 1)) * lowerBrace v ((l : ℤ) + 1) * h₃

/-- Over a ring, a product over levels expands in the terms `[a, l] {b+l}_l` with coefficients
Laurent polynomials in `v^(b-a)` of controlled parity. -/
private lemma exists_levelExpansion (m : Multiset ℤ) :
    ∃ D : ℕ → K[T;T⁻¹],
      (∀ l, m.card < l → D l = 0) ∧
      (∀ l n, (D l).coeff n ≠ 0 → Even (n + l + e + m.card)) ∧
      ∀ a : ℕ, C ((v ^ (-(a : ℤ) * e) : Kˣ) : K) * T e *
          (m.map fun L => C (qBrace v (a + L)) * lowerBrace v (1 - L)).prod =
        ∑ l ∈ range (m.card + 1),
          shiftVariable v a (D l) * (C (qBinom v a l) * lowerBraceProd v l) := by
  induction m using Multiset.induction_on with
  | empty =>
    refine ⟨fun l => if l = 0 then T e else 0, fun l hl => if_neg (by simp at hl; omega), ?_,
      fun a => ?_⟩
    · intro l n h
      rcases l with _ | l
      · simp only [if_true, T_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
        exact ⟨e, by simp [← h.1]⟩
      · simp at h
    · have hT := shiftVariable_C_mul_T v (a : ℤ) 1 e
      rw [map_one, one_mul, one_mul] at hT
      simp [lowerBraceProd, hT]
  | cons L m ih =>
    obtain ⟨D, hD, hpar, hexp⟩ := ih
    refine ⟨fun l => D l * (levelPoly v (-l) - levelPoly v L) +
      C (qBrace v (l : ℤ)) * D (l - 1), fun l hl => ?_, fun l n h => ?_, fun a => ?_⟩
    · rw [Multiset.card_cons] at hl
      simp [hD l (by omega), hD (l - 1) (by omega)]
    · rw [Multiset.card_cons]
      push_cast
      have hC : ∀ x, (C x * D (l - 1)).coeff n = x * (D (l - 1)).coeff n := fun x => by
        simpa using coeff_C_mul_T_mul x 0 (D (l - 1)) n
      simp only [mul_comm (D l)] at h
      simp only [levelPoly, sub_mul, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_C_mul_T_mul, hC,
        sub_neg_eq_add] at h
      by_cases h₁ : (D l).coeff (n + 1) = 0
      · by_cases h₂ : (D l).coeff (n - 1) = 0
        · rcases l with _ | l
          · simp [h₁, h₂] at h
          · have h₃ : (D l).coeff n ≠ 0 := fun h₃ => by simp [h₁, h₂, h₃] at h
            obtain ⟨r, hr⟩ := hpar l n h₃
            exact ⟨r + 1, by push_cast; omega⟩
        · obtain ⟨r, hr⟩ := hpar l _ h₂
          exact ⟨r + 1, by omega⟩
      · obtain ⟨r, hr⟩ := hpar l _ h₁
        exact ⟨r, by omega⟩
    · rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_left_comm, hexp, mul_sum]
      simp only [map_add, map_mul, map_sub, add_mul, sum_add_distrib]
      rw [sum_range_succ _ (m.card + 1), hD (m.card + 1) (Nat.lt_succ_self _), map_zero, zero_mul,
        zero_mul, add_zero, sum_range_succ' _ (m.card + 1), ← add_assoc, ← sum_add_distrib]
      have hz : shiftVariable v (a : ℤ) (C (qBrace v ((0 : ℕ) : ℤ))) = 0 := by simp
      rw [hz, zero_mul, zero_mul, add_zero]
      refine sum_congr rfl fun l _ => ?_
      have hs : ∀ r : K, shiftVariable v (a : ℤ) (C r) = C r := fun r => eval₂_C _ _ _
      have h := term_mul_level v a l L
      rw [map_sub] at h
      rw [hs, Nat.add_sub_cancel, Nat.cast_succ]
      linear_combination (shiftVariable v (a : ℤ) (D l)) * h

end Expansion

section Integrality

variable {A K : Type*} [CommRing A] [CommRing K] {φ : A →+* K}

private lemma mem_range_of_coeff_mem (f : K[T;T⁻¹]) (h : ∀ n, f.coeff n ∈ φ.range) :
    f ∈ (AddMonoidAlgebra.mapRingHom ℤ φ).range := by
  rw [← AddMonoidAlgebra.sum_coeff_single f, Finsupp.sum]
  refine Subring.sum_mem _ fun n _ => ?_
  obtain ⟨x, hx⟩ := h n
  exact ⟨C x * T n, by rw [map_C_mul_T, hx, single_eq_C_mul_T]⟩

private lemma coeff_mem_of_mem_range {f : K[T;T⁻¹]}
    (h : f ∈ (AddMonoidAlgebra.mapRingHom ℤ φ).range) (n : ℤ) : f.coeff n ∈ φ.range := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨g.coeff n, by simp⟩

private lemma mem_range_of_lowerBrace_mul (v : Aˣ) (i : ℤ) (f : K[T;T⁻¹])
    (h : lowerBrace (Units.map (φ : A →* K) v) i * f ∈ (AddMonoidAlgebra.mapRingHom ℤ φ).range) :
    f ∈ (AddMonoidAlgebra.mapRingHom ℤ φ).range := by
  refine mem_range_of_coeff_mem f fun n => ?_
  obtain ⟨N, hN⟩ := f.coeff.support.bddAbove
  have hz : ∀ m, N < m → f.coeff m = 0 := fun m hm =>
    Finsupp.notMem_support_iff.1 fun hm' => (hN hm').not_gt hm
  have key : ∀ d : ℕ, f.coeff (N + 2 - d) ∈ φ.range := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      match d with
      | 0 => exact hz (N + 2 - 0) (by omega) ▸ Subring.zero_mem _
      | 1 => exact hz (N + 2 - 1) (by omega) ▸ Subring.zero_mem _
      | d + 2 =>
        have hg := coeff_mem_of_mem_range h (N + 2 - d - 1)
        simp only [lowerBrace, sub_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
          coeff_C_mul_T_mul] at hg
        rw [show N + 2 - ((d : ℤ)) - 1 - 1 = N + 2 - ((d + 2 : ℕ) : ℤ) by push_cast; ring,
          show N + 2 - (d : ℤ) - 1 - -1 = N + 2 - (d : ℤ) by ring] at hg
        have hu : ∀ j : ℤ, ((Units.map (φ : A →* K) v ^ j : Kˣ) : K) ∈ φ.range := fun j =>
          ⟨((v ^ j : Aˣ) : A), by simp [← map_zpow]⟩
        have := Subring.mul_mem _ (hu (-i))
          (Subring.add_mem _ hg (Subring.mul_mem _ (hu (-i)) (ih d (by omega))))
        rwa [sub_add_cancel, ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
          Units.val_one, one_mul] at this
  rcases le_or_gt n (N + 2) with hn | hn
  · obtain ⟨d, hd⟩ := Int.le.dest hn
    rw [show n = N + 2 - d by omega]
    exact key d
  · exact hz n (by omega) ▸ Subring.zero_mem _

private lemma mem_range_of_lowerBraceProd_mul (v : Aˣ) (l : ℕ) (f : K[T;T⁻¹])
    (h : lowerBraceProd (Units.map (φ : A →* K) v) l * f ∈
      (AddMonoidAlgebra.mapRingHom ℤ φ).range) :
    f ∈ (AddMonoidAlgebra.mapRingHom ℤ φ).range := by
  induction l generalizing f with
  | zero => simpa [lowerBraceProd] using h
  | succ l ih =>
    rw [lowerBraceProd, prod_range_succ, mul_assoc, ← lowerBraceProd] at h
    exact mem_range_of_lowerBrace_mul v _ f (ih _ h)

end Integrality

section Domain

variable {A : Type*} [CommRing A] [IsDomain A] (v : Aˣ) (e : ℤ) (up down : Multiset (ℤ × ℕ))

private lemma prod_levels_up {K : Type*} [CommRing K] (w : Kˣ) (s : Multiset (ℤ × ℕ)) (a : ℤ) :
    ((s.bind stepLevels).map fun L => qBrace w (a + L)).prod =
      (s.map fun x => qChoose w (a + x.1) x.2).prod *
        (s.map fun x => qBraceProd w x.2 x.2).prod := by
  rw [Multiset.map_bind, Multiset.prod_bind, ← Multiset.prod_map_mul]
  refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
  rw [← qBraceProd_eq_qChoose_mul, stepLevels, Multiset.map_map, qBraceProd, prod_eq_multiset_prod,
    range_val]
  refine congrArg _ (Multiset.map_congr rfl fun j _ => ?_)
  rw [Function.comp_apply, ← add_sub_assoc]

private lemma prod_levels_down {K : Type*} [CommRing K] (w : Kˣ) (s : Multiset (ℤ × ℕ)) :
    ((s.bind stepLevels).map fun L => lowerBrace w (1 - L)).prod =
      (s.map fun x => ∏ j ∈ range x.2, lowerBrace w ((j : ℤ) + 1 - x.1)).prod := by
  rw [Multiset.map_bind, Multiset.prod_bind]
  refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
  rw [stepLevels, Multiset.map_map, prod_eq_multiset_prod, range_val]
  refine congrArg _ (Multiset.map_congr rfl fun j _ => ?_)
  rw [Function.comp_apply, sub_sub_eq_add_sub, add_comm (1 : ℤ)]

/-- In a domain where no `{i}` vanishes, the coefficients of the expansion are integral. -/
private lemma exists_integral_expansion (hv : ∀ i : ℕ, 0 < i → qBrace v i ≠ 0)
    (hud : up.bind stepLevels = down.bind stepLevels) :
    ∃ D : ℕ → A[T;T⁻¹],
      (∀ l n, (D l).coeff n ≠ 0 → Even (n + l + e + (up.bind stepLevels).card)) ∧
      ∀ a : ℕ, stepProduct v e up down a = ∑ l ∈ range ((up.bind stepLevels).card + 1),
        shiftVariable v a (D l) * (C (qBinom v a l) * lowerBraceProd v l) := by
  let φ : A →+* FractionRing A := algebraMap A (FractionRing A)
  let w := Units.map (φ : A →* FractionRing A) v
  have hinj : Function.Injective φ := IsFractionRing.injective A _
  obtain ⟨D₀, hD0, hpar, hexp⟩ := exists_levelExpansion w e (up.bind stepLevels)
  let den : FractionRing A := (up.map fun x => qBraceProd w x.2 x.2).prod
  have hden : den ≠ 0 := by
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨x, -, hx⟩ := Multiset.mem_map.1 h
    exact qBraceProd_self_ne_zero w (fun i hi _ => by
      rw [← map_qBrace, map_ne_zero_iff _ hinj]; exact hv i hi) hx
  let ψ := AddMonoidAlgebra.mapRingHom ℤ φ
  have hψCT : ∀ r n, ψ (C r * T n) = C (φ r) * T n := map_C_mul_T φ
  have hψC : ∀ r, ψ (C r) = C (φ r) := map_C' φ
  have hP : ∀ a : ℕ, ψ (stepProduct v e up down a) = ∑ l ∈ range ((up.bind stepLevels).card + 1),
      shiftVariable w a (C den⁻¹ * D₀ l) * (C (qBinom w a l) * lowerBraceProd w l) := by
    intro a
    have hs : ∀ r, shiftVariable w (a : ℤ) (C r) = C r := fun r => eval₂_C _ _ _
    simp only [map_mul, hs, mul_assoc, ← mul_sum]
    have hCprod : ∀ s : Multiset ℤ, (s.map fun L => C (qBrace w ((a : ℤ) + L))).prod =
        C (s.map fun L => qBrace w ((a : ℤ) + L)).prod := fun s => by
      rw [map_multiset_prod, Multiset.map_map]; rfl
    rw [← hexp a, Multiset.prod_map_mul, hCprod, prod_levels_up, hud, prod_levels_down]
    rw [stepProduct, map_mul, map_mul, hψCT, hψC]
    have e₁ : φ (up.map fun x => qChoose v ((a : ℤ) + x.1) x.2).prod =
        (up.map fun x => qChoose w ((a : ℤ) + x.1) x.2).prod := by
      simp [map_multiset_prod, Multiset.map_map, map_qChoose, w]
    have e₂ : ψ (down.map fun x => ∏ j ∈ range x.2, lowerBrace v ((j : ℤ) + 1 - x.1)).prod =
        (down.map fun x => ∏ j ∈ range x.2, lowerBrace w ((j : ℤ) + 1 - x.1)).prod := by
      simp [map_multiset_prod, Multiset.map_map, map_prod, map_lowerBrace, ψ, w]
    have e₃ : φ ((v ^ (-(a : ℤ) * e) : Aˣ) : A) =
        ((w ^ (-(a : ℤ) * e) : (FractionRing A)ˣ) : FractionRing A) := by simp [w, ← map_zpow]
    have hd : C den⁻¹ * C den = (1 : (FractionRing A)[T;T⁻¹]) := by
      rw [← map_mul, inv_mul_cancel₀ hden, map_one]
    rw [e₁, e₂, e₃, map_mul C (Multiset.prod _)]
    simp only [den] at hd ⊢
    linear_combination -(C ((w ^ (-(a : ℤ) * e) : (FractionRing A)ˣ) : FractionRing A) * T e *
      C (up.map fun x => qChoose w ((a : ℤ) + x.1) x.2).prod *
      (down.map fun x => ∏ j ∈ range x.2, lowerBrace w ((j : ℤ) + 1 - x.1)).prod) * hd
  have hψprod : ∀ i, lowerBraceProd w i ∈ ψ.range := fun i =>
    ⟨lowerBraceProd v i, by simp [ψ, lowerBraceProd, map_prod, map_lowerBrace, w]⟩
  have hshift : ∀ (a : ℤ) (f : (FractionRing A)[T;T⁻¹]), f ∈ ψ.range →
      shiftVariable w a f ∈ ψ.range := fun a f hf => mem_range_of_coeff_mem _ fun n => by
    rw [coeff_shiftVariable]
    exact Subring.mul_mem _ (coeff_mem_of_mem_range hf n)
      ⟨((v ^ (-a * n) : Aˣ) : A), by simp [w, ← map_zpow]⟩
  have hmem : ∀ l ∈ range ((up.bind stepLevels).card + 1), C den⁻¹ * D₀ l ∈ ψ.range := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro hl
      have h := hP l
      rw [← sum_erase_add _ _ hl, qBinom_self, map_one, one_mul] at h
      have hrest : ∑ i ∈ (range ((up.bind stepLevels).card + 1)).erase l,
          shiftVariable w l (C den⁻¹ * D₀ i) * (C (qBinom w l i) * lowerBraceProd w i) ∈
            ψ.range := by
        refine Subring.sum_mem _ fun i hi => ?_
        obtain ⟨hne, hi'⟩ := mem_erase.1 hi
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine Subring.mul_mem _ (hshift _ _ (ih i hlt hi')) (Subring.mul_mem _ ?_ (hψprod i))
          exact ⟨C (qBinom v l i), by rw [hψC, map_qBinom]⟩
        · rw [qBinom_eq_zero_of_lt w hgt, map_zero, zero_mul, mul_zero]
          exact Subring.zero_mem _
      have h' := Subring.sub_mem _ (RingHom.mem_range_self ψ (stepProduct v e up down l)) hrest
      rw [h, add_sub_cancel_left, mul_comm] at h'
      have := mem_range_of_lowerBraceProd_mul v l _ h'
      refine mem_range_of_coeff_mem _ fun n => ?_
      have hn := Subring.mul_mem _ (coeff_mem_of_mem_range this n)
        (⟨((v ^ ((l : ℤ) * n) : Aˣ) : A), rfl⟩ : φ ((v ^ ((l : ℤ) * n) : Aˣ) : A) ∈ φ.range)
      rw [coeff_shiftVariable, mul_assoc, show φ ((v ^ ((l : ℤ) * n) : Aˣ) : A) =
        ((w ^ ((l : ℤ) * n) : (FractionRing A)ˣ) : FractionRing A) by simp [w, ← map_zpow],
        ← Units.val_mul, ← zpow_add, neg_mul, neg_add_cancel, zpow_zero, Units.val_one,
        mul_one] at hn
      exact hn
  have hmem' : ∀ l, C den⁻¹ * D₀ l ∈ ψ.range := fun l => by
    by_cases hl : l ∈ range ((up.bind stepLevels).card + 1)
    · exact hmem l hl
    · rw [hD0 l (by simpa using hl), mul_zero]
      exact Subring.zero_mem _
  choose D hD using hmem'
  refine ⟨D, fun l n h => hpar l n fun h0 => h (hinj ?_), fun a => ?_⟩
  · rw [map_zero, ← AddMonoidAlgebra.coeff_mapRingHom, hD, ← mul_one (C den⁻¹), ← T_zero,
      coeff_C_mul_T_mul, sub_zero, h0, mul_zero]
  · refine AddMonoidAlgebra.ext (Finsupp.ext fun n => hinj ?_)
    rw [← AddMonoidAlgebra.coeff_mapRingHom, ← AddMonoidAlgebra.coeff_mapRingHom, hP, map_sum]
    refine congrArg (fun f : (FractionRing A)[T;T⁻¹] => f.coeff n) (sum_congr rfl fun l _ => ?_)
    conv_rhs => rw [map_mul, map_mul, map_C', map_qBinom, map_lowerBraceProd, map_shiftVariable,
      hD]

/-- The expansion of the function of one component, over a domain in which no `{i}` vanishes. -/
private lemma exists_walkSum_eq_sum_of_domain (hv : ∀ i : ℕ, 0 < i → qBrace v i ≠ 0)
    (hud : up.bind stepLevels = down.bind stepLevels)
    (he : Odd (e + (up.bind stepLevels).card)) :
    ∃ c : ℕ → A, ∀ n, walkSum v e up down n =
      ∑ p ∈ range (n + 1), c p * cyclotomicBasis v p n := by
  obtain ⟨D, hpar, hexp⟩ := exists_integral_expansion v e up down hv hud
  set K := (up.bind stepLevels).card
  refine ⟨fun p => ∑ l ∈ range (K + 1), ∑ i ∈ (D l).coeff.support,
    (D l).coeff i * ((v ^ (-i * l) : Aˣ) : A) *
      cyclotomicWeightCoeff v p l ((i - l - 1) / 2), fun n => ?_⟩
  have hterm : ∀ a b : ℕ, walkWeight v e up down a b = ∑ l ∈ range (K + 1),
      ∑ i ∈ (D l).coeff.support, (D l).coeff i * ((v ^ (-i * l) : Aˣ) : A) *
        (((v ^ ((2 * ((i - l - 1) / 2) + 1 + l) * (l + b - a)) : Aˣ) : A) *
          qBinom v a l * qBraceProd v (b + l) l) := by
    intro a b
    rw [← evalPower_stepProduct, hexp, map_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [map_mul, map_mul, evalPower_lowerBraceProd,
      show evalPower v (b : ℤ) (C _) = _ from eval₂_C _ _ _, RingHom.id_apply]
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single (D l), Finsupp.sum, map_sum, map_sum,
      sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have hj : 2 * ((i - l - 1) / 2) + 1 + (l : ℤ) = i := by
      obtain ⟨r, hr⟩ := hpar l i (Finsupp.mem_support_iff.1 hi)
      obtain ⟨s, hs⟩ := he
      omega
    rw [hj, single_eq_C_mul_T, shiftVariable_C_mul_T, evalPower_C_mul_T,
      show i * ((l : ℤ) + b - a) = i * l + ((b : ℤ) * i + -(a : ℤ) * i) by ring,
      zpow_add, zpow_add, neg_mul i, zpow_neg]
    simp only [Units.val_mul]
    linear_combination -((D l).coeff i * ((v ^ ((b : ℤ) * i) : Aˣ) : A) *
      ((v ^ (-(a : ℤ) * i) : Aˣ) : A) * qBinom v a l * qBraceProd v ((b : ℤ) + l) l) *
        Units.inv_mul (v ^ (i * (l : ℤ)))
  simp only [walkSum, hterm]
  rw [sum_comm]
  simp only [sum_mul]
  rw [sum_comm (s := range (n + 1))]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm, sum_comm (s := range (n + 1))]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  refine (congrArg _ (cyclotomicWeightSum_eq_sum v l _ n)).trans ?_
  rw [mul_sum]
  exact sum_congr rfl fun p _ => by ring

end Domain

/-- No `{i}`, `0 < i`, vanishes at the variable. -/
lemma qBrace_unit_T_ne_zero (i : ℕ) (hi : 0 < i) :
    qBrace (isUnit_T (R := ℤ) 1).unit (i : ℤ) ≠ 0 := fun h => by
  rw [qBrace, unit_T_one_zpow, unit_T_one_zpow, sub_eq_zero] at h
  have := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff (i : ℤ)) h
  simp [show -(i : ℤ) ≠ i by omega] at this

/-- A Laurent polynomial is its own value at the variable. -/
lemma eval_unit_T (f : ℤ[T;T⁻¹]) :
    eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 1).unit f = f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq]
  | C_mul_T n a => rw [eval₂_C_mul_T, unit_T_one_zpow, eq_intCast, eq_intCast]

/-- The function of one component is an integral combination of the `s_p`, with coefficients in
every ring the images of Laurent polynomials in `v` that do not depend on the ring. -/
theorem exists_laurent_walkSum_eq_sum (e : ℤ) (up down : Multiset (ℤ × ℕ))
    (hud : up.bind stepLevels = down.bind stepLevels)
    (he : Odd (e + (up.bind stepLevels).card)) :
    ∃ c : ℕ → ℤ[T;T⁻¹], ∀ {R : Type*} [CommRing R] (v : Rˣ) (n : ℕ), walkSum v e up down n =
      ∑ p ∈ range (n + 1), eval₂ (Int.castRingHom R) v (c p) * cyclotomicBasis v p n := by
  obtain ⟨c, hc⟩ := exists_walkSum_eq_sum_of_domain _ e up down qBrace_unit_T_ne_zero hud he
  refine ⟨c, fun {R} _ v n => ?_⟩
  have hφ : Units.map (eval₂ (Int.castRingHom R) v : ℤ[T;T⁻¹] →* R)
      (isUnit_T (R := ℤ) 1).unit = v :=
    Units.ext ((eval₂_T _ _ _).trans (by rw [zpow_one]))
  have h := congrArg (eval₂ (Int.castRingHom R) v) (hc n)
  simpa only [map_walkSum, map_sum, map_mul, map_cyclotomicBasis, hφ] using h

end Canon
