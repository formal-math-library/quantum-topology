import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.SeriesTop

/-!
# The mean field bound for products of local letters

A state `φ` from an algebra `B` to the algebra `A` of constants is centred at a letter sitting at
a site `s` if it takes that letter out as its mean, past anything away from `s`. For a product of
letters `1 + O(h)` in which each site is visited boundedly often, the state differs from the
product of the means by terms that carry two powers of `h` more than the number of letters.
-/

noncomputable section

open PowerSeries Filter Finset
open scoped Topology

namespace Canon.LoopOperator

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedRing B] [NormedAlgebra ℝ B]

/-- The weight of a list: the product of the majorants of its letters. -/
def weight {α : Type*} (w : α → ℝ⟦X⟧) (l : List α) : ℝ⟦X⟧ := (l.map w).prod

/-- A state on `B` with values in the constants `A`, and letters at sites whose means it takes
out. -/
structure Centred (α σ : Type*) (A B : Type*) [NormedRing A] [NormedAlgebra ℝ A] [NormedRing B]
    [NormedAlgebra ℝ B] where
  /-- The state. -/
  state : B →ₗ[ℝ] A
  /-- The constants. -/
  incl : A →+* B
  /-- The series of a letter. -/
  letter : α → B⟦X⟧
  /-- The site of a letter, none for a constant letter. -/
  site : α → Option σ
  norm_state : ∀ x, ‖state x‖ ≤ ‖x‖
  norm_incl : ∀ a, ‖incl a‖ ≤ ‖a‖
  norm_one : ‖(1 : B)‖ ≤ 1
  state_one : state 1 = 1
  state_incl_mul : ∀ a x, state (incl a * x) = a * state x
  /-- The elements away from a site, or all elements for no site. -/
  away : Option σ → Submonoid B⟦X⟧
  letter_mem_away : ∀ x y, site x = none ∨ site x ≠ site y → letter y ∈ away (site x)
  state_letter_mul : ∀ x, ∀ R ∈ away (site x), ∀ a d,
    state (coeff a (letter x) * coeff d R) = state (coeff a (letter x)) * state (coeff d R)

namespace Centred

variable {α σ : Type*} (S : Centred α σ A B)

/-- The state applied to each coefficient. -/
def stateSeries (F : B⟦X⟧) : A⟦X⟧ := PowerSeries.mk fun d => S.state (coeff d F)

/-- The mean of a letter. -/
def mean (x : α) : A⟦X⟧ := S.stateSeries (S.letter x)

/-- The coefficients of the state of a series. -/
@[simp]
theorem coeff_stateSeries (F : B⟦X⟧) (d : ℕ) :
    coeff d (S.stateSeries F) = S.state (coeff d F) :=
  coeff_mk _ _

/-- The state of a series respects differences. -/
theorem stateSeries_sub (F G : B⟦X⟧) :
    S.stateSeries (F - G) = S.stateSeries F - S.stateSeries G :=
  PowerSeries.ext fun d => by simp

/-- The state of one is one. -/
theorem stateSeries_one : S.stateSeries 1 = 1 :=
  PowerSeries.ext fun d => by
    rw [coeff_stateSeries, coeff_one, coeff_one]
    split
    · exact S.state_one
    · simp

/-- Constants come out of the state on the left. -/
theorem stateSeries_map_mul (a : A⟦X⟧) (F : B⟦X⟧) :
    S.stateSeries (PowerSeries.map S.incl a * F) = a * S.stateSeries F :=
  PowerSeries.ext fun d => by
    simp [coeff_mul, S.state_incl_mul]

/-- The state does not increase the coefficients. -/
theorem majorized_stateSeries {F : B⟦X⟧} {f : ℝ⟦X⟧} (h : Majorized F f) :
    Majorized (S.stateSeries F) f := fun d => by
  rw [coeff_stateSeries]
  exact (S.norm_state _).trans (h d)

/-- Constants keep their majorants. -/
theorem majorized_map {a : A⟦X⟧} {f : ℝ⟦X⟧} (h : Majorized a f) :
    Majorized (PowerSeries.map S.incl a) f := fun d => by
  rw [coeff_map]
  exact (S.norm_incl _).trans (h d)

/-- A letter is replaced by its mean before anything away from its site. -/
theorem stateSeries_letter_mul {x : α} {R : B⟦X⟧} (hR : R ∈ S.away (S.site x)) :
    S.stateSeries (S.letter x * R) = S.mean x * S.stateSeries R :=
  PowerSeries.ext fun d => by
    simp [coeff_mul, mean, S.state_letter_mul x R hR]

section

variable {S} {w : α → ℝ⟦X⟧} {K : ℝ⟦X⟧} [DecidableEq σ]
  (hw : ∀ x, Majorized (S.letter x) (w x))
  (hsite : ∀ x, S.site x ≠ none → Majorized (S.letter x - 1) (X * K) ∧ w x = 1 + X * K)

omit [DecidableEq σ] in
include hw in
/-- A product of letters is majorized by its weight. -/
theorem majorized_prod : ∀ l : List α, Majorized (l.map S.letter).prod (weight w l)
  | [] => by simpa [weight] using Majorized.one S.norm_one
  | x :: l => by simpa [weight] using (hw x).mul (majorized_prod l)

/-- The letters of a list at a given site replaced by one. -/
def dropSite (s : Option σ) (l : List α) : B⟦X⟧ :=
  (l.map fun y => if S.site y = s then 1 else S.letter y).prod

/-- A product away from a site is away from it. -/
theorem dropSite_mem_away (x : α) (l : List α) :
    dropSite (S := S) (S.site x) l ∈ S.away (S.site x) := by
  refine Submonoid.list_prod_mem _ fun F hF => ?_
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hF
  split
  · exact one_mem _
  · next h => exact S.letter_mem_away x y (Or.inr (Ne.symm h))

include hw hsite in
/-- Dropping the letters at a site costs one power of `h` for each of them. -/
theorem majorized_prod_sub_dropSite {s : Option σ} (hs : s ≠ none) : ∀ l : List α,
    Majorized (dropSite (S := S) s l) (weight w l) ∧
      Majorized ((l.map S.letter).prod - dropSite (S := S) s l)
        (((l.countP fun y => decide (S.site y = s)) : ℕ) • (X * K * weight w l))
  | [] => by simpa [dropSite, weight] using ⟨Majorized.one S.norm_one, Majorized.zero (B := B)⟩
  | y :: l => by
    obtain ⟨hD, hd⟩ := majorized_prod_sub_dropSite hs l
    rcases Decidable.em (S.site y = s) with h | h
    · obtain ⟨h1, h2⟩ := hsite y (h ▸ hs)
      have hK : Majorized (0 : B⟦X⟧) (X * K) := fun d => by simpa using h1.nonneg d
      constructor
      · simpa [dropSite, weight, h, h2, add_mul] using hD.add (hK.mul (majorized_prod hw l))
      · have e : ((y :: l).map S.letter).prod - dropSite (S := S) s (y :: l) =
            (S.letter y - 1) * (l.map S.letter).prod +
              ((l.map S.letter).prod - dropSite (S := S) s l) := by
          simp [dropSite, h, sub_mul]
        rw [e]
        refine ((h1.mul (majorized_prod hw l)).add hd).mono fun d => ?_
        have hn : 0 ≤ coeff d (X * K * (X * K * weight w l)) :=
          (hK.mul (hK.mul (majorized_prod hw l))).nonneg d
        set n := l.countP fun y => decide (S.site y = s) with hndef
        have e2 : ((y :: l).countP fun y => decide (S.site y = s)) •
            (X * K * weight w (y :: l)) =
            X * K * weight w l + n • (X * K * weight w l) +
              (n + 1) • (X * K * (X * K * weight w l)) := by
          simp only [List.countP_cons, h, decide_true, if_true, ← hndef, weight, List.map_cons,
            List.prod_cons, h2, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          ring
        rw [e2, map_add _ (_ + _), map_nsmul]
        exact le_add_of_nonneg_right (nsmul_nonneg hn _)
    · constructor
      · simpa [dropSite, weight, h] using (hw y).mul hD
      · have e : ((y :: l).map S.letter).prod - dropSite (S := S) s (y :: l) =
            S.letter y * ((l.map S.letter).prod - dropSite (S := S) s l) := by
          simp [dropSite, h, mul_sub]
        rw [e]
        refine ((hw y).mul hd).mono fun d => le_of_eq (congrArg _ ?_)
        simp only [weight, List.map_cons, List.prod_cons, List.countP_cons, h, decide_false,
          Bool.false_eq_true, if_false, add_zero, mul_smul_comm]
        congr 1
        ring

include hw hsite in
/-- The state of a product and the product of the means differ by two powers of `h` more for each
letter at a site, times the number of letters at one site. -/
theorem majorized_stateSeries_sub_prod_mean {c : ℕ} : ∀ l : List α,
    (∀ s : σ, (l.countP fun y => decide (S.site y = some s)) ≤ c) →
      Majorized (S.stateSeries (l.map S.letter).prod - (l.map S.mean).prod)
        (((l.countP fun y => (S.site y).isSome) : ℕ) • (2 * c) • ((X * K) ^ 2 * weight w l))
  | [], _ => by simp [Majorized.zero, S.stateSeries_one]
  | x :: l, hc => by
    have hl := majorized_stateSeries_sub_prod_mean l fun s => le_trans
      (by simp [List.countP_cons]) (hc s)
    have hrec := (S.majorized_stateSeries (hw x)).mul hl
    rcases hx : S.site x with _ | t
    · have hmem : (l.map S.letter).prod ∈ S.away (S.site x) :=
        Submonoid.list_prod_mem _ fun F hF => by
          obtain ⟨y, -, rfl⟩ := List.mem_map.1 hF
          exact S.letter_mem_away x y (Or.inl hx)
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
        stateSeries_letter_mul S hmem, ← mul_sub]
      refine hrec.mono fun d => le_of_eq (congrArg _ ?_)
      simp only [weight, List.map_cons, List.prod_cons, List.countP_cons, hx, Option.isSome_none,
        Bool.false_eq_true, if_false, add_zero, mul_smul_comm]
      congr 2
      ring
    · obtain ⟨h1, h2⟩ := hsite x (by simp [hx])
      have hK : Majorized (0 : B⟦X⟧) (X * K) := fun d => by simpa using h1.nonneg d
      set P := (l.map S.letter).prod
      set D := dropSite (S := S) (S.site x) l
      have hcen : S.stateSeries ((S.letter x - PowerSeries.map S.incl (S.mean x)) * D) = 0 := by
        rw [sub_mul, stateSeries_sub, stateSeries_letter_mul S (dropSite_mem_away x l),
          stateSeries_map_mul, sub_self]
      have hfirst : S.stateSeries (S.letter x * P) - S.mean x * S.stateSeries P =
          S.stateSeries ((S.letter x - PowerSeries.map S.incl (S.mean x)) * (P - D)) := by
        rw [mul_sub, stateSeries_sub, hcen, sub_zero, sub_mul, stateSeries_sub,
          stateSeries_map_mul]
      have hm : Majorized (PowerSeries.map S.incl (S.mean x) - 1) (X * K) := by
        have e : PowerSeries.map S.incl (S.mean x) - 1 =
            PowerSeries.map S.incl (S.stateSeries (S.letter x - 1)) := by
          rw [stateSeries_sub, stateSeries_one, map_sub, map_one, mean]
        rw [e]
        exact S.majorized_map (S.majorized_stateSeries h1)
      have hcent : Majorized (S.letter x - PowerSeries.map S.incl (S.mean x))
          (X * K + X * K) := by
        simpa using h1.sub hm
      have hcount : (l.countP fun y => decide (S.site y = S.site x)) ≤ c := by
        rw [hx]; exact le_trans (by simp [List.countP_cons]) (hc t)
      have hPD := (majorized_prod_sub_dropSite hw hsite (s := S.site x) (by simp [hx]) l).2
      have hterm := S.majorized_stateSeries (hcent.mul hPD)
      rw [← hfirst] at hterm
      have e : S.stateSeries ((x :: l).map S.letter).prod - ((x :: l).map S.mean).prod =
          (S.stateSeries (S.letter x * P) - S.mean x * S.stateSeries P) +
            S.mean x * (S.stateSeries P - (l.map S.mean).prod) := by
        simp only [List.map_cons, List.prod_cons, mul_sub, P]
        abel
      rw [e]
      refine (hterm.add hrec).mono fun d => ?_
      have hn : 0 ≤ coeff d ((X * K) ^ 2 * (X * K * weight w l)) := by
        have := (hK.mul (hK.mul (hK.mul (majorized_prod hw l)))).nonneg d
        simpa [sq, mul_assoc] using this
      have hn' : 0 ≤ coeff d ((X * K) ^ 2 * weight w l) := by
        have := (hK.mul (hK.mul (majorized_prod hw l))).nonneg d
        simpa [sq, mul_assoc] using this
      set N := l.countP fun y => (S.site y).isSome with hN
      set n := l.countP fun y => decide (S.site y = S.site x) with hndef
      have e1 : (X * K + X * K) * (n • (X * K * weight w l)) +
          w x * (N • (2 * c) • ((X * K) ^ 2 * weight w l)) =
          N • (2 * c) • ((X * K) ^ 2 * weight w (x :: l)) +
            (2 * n) • ((X * K) ^ 2 * weight w l) := by
        simp only [weight, List.map_cons, List.prod_cons, nsmul_eq_mul, Nat.cast_mul,
          Nat.cast_ofNat]
        ring
      have e2 : ((x :: l).countP fun y => (S.site y).isSome) •
          (2 * c) • ((X * K) ^ 2 * weight w (x :: l)) =
          N • (2 * c) • ((X * K) ^ 2 * weight w (x :: l)) +
            ((2 * c) • ((X * K) ^ 2 * weight w l) +
              (2 * c) • ((X * K) ^ 2 * (X * K * weight w l))) := by
        simp only [List.countP_cons, hx, Option.isSome_some, if_true, ← hN, weight,
          List.map_cons, List.prod_cons, h2, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_add, Nat.cast_one]
        ring
      rw [e1, e2, map_add _ _ ((2 * n) • _), map_add _ _ (_ + _), map_add _ ((2 * c) • _),
        map_nsmul _ (2 * n), map_nsmul _ (2 * c), map_nsmul _ (2 * c)]
      exact add_le_add_right ((nsmul_le_nsmul_left hn' (by omega)).trans
        (le_add_of_nonneg_right (nsmul_nonneg hn _))) _

end

section

variable {B : ℕ → Type*} [∀ m, NormedRing (B m)] [∀ m, NormedAlgebra ℝ (B m)]
  {α σ : ℕ → Type*} [∀ m, DecidableEq (σ m)]

/-- Products of `O(m)` letters with boundedly many at each site have the leading part of the
products of their means. -/
theorem hasTop_stateSeries (S : ∀ m, Centred (α m) (σ m) A (B m)) (l : ∀ m, List (α m))
    (w : ∀ m, α m → ℝ⟦X⟧) (K Q : ℝ⟦X⟧) (c : ℕ)
    (hw : ∀ m x, Majorized ((S m).letter x) (w m x))
    (hsite : ∀ m x, (S m).site x ≠ none →
      Majorized ((S m).letter x - 1) (X * K) ∧ w m x = 1 + X * K)
    (hc : ∀ m s, ((l m).countP fun y => decide ((S m).site y = some s)) ≤ c)
    (hlen : ∀ m, ((l m).countP fun y => ((S m).site y).isSome) ≤ c * (m + 1))
    (hQ : ∀ m, weight (w m) (l m) =
      Q * (1 + X * K) ^ ((l m).countP fun y => ((S m).site y).isSome))
    {G : A⟦X⟧} (hG : HasTop (fun m => ((l m).map (S m).mean).prod) G) :
    HasTop (fun m => (S m).stateSeries ((l m).map (S m).letter).prod) G := by
  have hb := fun m d => majorized_stateSeries_sub_prod_mean (hw m) (hsite m) (l m) (hc m) d
  simp only [map_sub, map_nsmul, hQ] at hb
  have hlow : ∀ m d, d < 2 → coeff d ((S m).stateSeries ((l m).map (S m).letter).prod) =
      coeff d (((l m).map (S m).mean).prod) := fun m d hd => by
    refine sub_eq_zero.1 (norm_le_zero_iff.1 ((hb m d).trans_eq ?_))
    rw [(commute_X K).symm.mul_pow, mul_assoc, coeff_X_pow_mul', if_neg (by omega),
      smul_zero, smul_zero]
  refine hG.of_bound (fun d hd => ?_) (Eventually.of_forall fun m => hlow m 0 (by norm_num))
  rcases lt_or_ge d 2 with h2 | h2
  · exact ⟨0, Eventually.of_forall fun m => by simp [hlow m d h2]⟩
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h2
  choose C hC0 hC using fun p : ℕ => coeff_pow_le K p
  refine ⟨c * (2 : ℝ) * (2 * c) *
    ∑ p ∈ antidiagonal e, |coeff p.1 (K ^ 2 * Q)| * (C p.2 * ((2 : ℝ) * c + 1) ^ e), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set N := (l m).countP fun y => ((S m).site y).isSome
  have hN : (N : ℝ) ≤ c * 2 * m := by
    have : (N : ℝ) ≤ c * (m + 1) := by exact_mod_cast hlen m
    nlinarith [Nat.cast_nonneg (α := ℝ) c]
  have hpow : coeff (2 + e) ((X * K) ^ 2 * (Q * (1 + X * K) ^ N)) ≤
      (∑ p ∈ antidiagonal e, |coeff p.1 (K ^ 2 * Q)| * (C p.2 * ((2 : ℝ) * c + 1) ^ e)) *
        (m : ℝ) ^ e := by
    rw [(commute_X K).symm.mul_pow, mul_assoc, add_comm 2 e, coeff_X_pow_mul, ← mul_assoc,
      coeff_mul, sum_mul]
    refine sum_le_sum fun p hp => ?_
    have hp2 : p.2 ≤ e := by rw [mem_antidiagonal] at hp; omega
    have hle : ((N : ℝ) + 1) ≤ (2 * c + 1) * m := by nlinarith
    calc _ ≤ |coeff p.1 (K ^ 2 * Q) * coeff p.2 ((1 + X * K) ^ N)| := le_abs_self _
      _ ≤ |coeff p.1 (K ^ 2 * Q)| * |coeff p.2 ((1 + X * K) ^ N)| := (abs_mul _ _).le
      _ ≤ |coeff p.1 (K ^ 2 * Q)| * (C p.2 * ((N : ℝ) + 1) ^ p.2) := by
        exact mul_le_mul_of_nonneg_left (hC _ _) (abs_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc, mul_assoc, ← mul_pow]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hC0 _)) (abs_nonneg _)
        refine (pow_le_pow_left₀ (by positivity) hle _).trans (pow_le_pow_right₀ ?_ hp2)
        exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) c]) hm'
  set T : ℝ := ∑ p ∈ antidiagonal e,
    |coeff p.1 (K ^ 2 * Q)| * (C p.2 * ((2 : ℝ) * c + 1) ^ e) with hT
  have hT0 : 0 ≤ T :=
    sum_nonneg fun p _ => mul_nonneg (abs_nonneg _) (mul_nonneg (hC0 _) (by positivity))
  refine (hb m (2 + e)).trans ?_
  rw [nsmul_eq_mul, nsmul_eq_mul, show 2 + e - 1 = e + 1 by omega, pow_succ (m : ℝ)]
  push_cast
  calc _ ≤ (N : ℝ) * ((2 * c) * (T * (m : ℝ) ^ e)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
    _ ≤ (c * 2 * m) * ((2 * c) * (T * (m : ℝ) ^ e)) :=
        mul_le_mul_of_nonneg_right hN (by positivity)
    _ = _ := by ring

end

end Centred

end Canon.LoopOperator
