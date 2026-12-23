import Canon.Other.Proofs.TQFT.BHMV.ConformalBlocks
import Mathlib.Algebra.Field.GeomSum
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The number of even admissible colourings of a trivalent graph

At level `2 m + 1` the even colours are `2 a` with `a < m`. The matrix
`q ^ ((2 a + 1) (2 l + 1)) - q ^ (- (2 a + 1) (2 l + 1))`, for a primitive root `q` of that order,
is orthogonal up to a scalar and diagonalises the fusion rule. Hence the number of colourings of a
connected trivalent graph depends only on its numbers of vertices and edges.

## Main results

* `Canon.EvenFusion.sum_kernel_mul`: orthogonality;
* `Canon.EvenFusion.sum_kernel_mul_mul_div`: the Verlinde formula for even admissible triples;
* `Canon.EmbeddedTrivalentGraph.card_evenColourings_eq`: the count for a trivalent graph.
-/

noncomputable section

open Finset

namespace Canon.EvenFusion

variable {K : Type*} [Field K] (q : K)

/-- The antisymmetrised power `q ^ n - q ^ (-n)`. -/
def antiPow (n : ℤ) : K := q ^ n - q ^ (-n)

/-- The unnormalised S-matrix of the even colours `2 a` and `2 l`. -/
def kernel (a l : ℕ) : K := antiPow q ((2 * a + 1) * (2 * l + 1) : ℕ)

/-- The kernel is symmetric in the two colours. -/
theorem kernel_comm (a l : ℕ) : kernel q a l = kernel q l a := by
  rw [kernel, kernel, Nat.mul_comm]

/-- A sum over an initial segment of even length, split by parity. -/
theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (g : ℕ → M) (m : ℕ) :
    ∑ j ∈ range (2 * m), g j = ∑ a ∈ range m, (g (2 * a) + g (2 * a + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ (n := m), ih, add_assoc]

/-- For `x ^ (2 m + 1) = 1` the odd powers and their inverses together are all non-trivial
powers. -/
theorem sum_odd_powers (x : K) (m : ℕ) (hx : x ^ (2 * m + 1) = 1) [DecidableEq K] :
    ∑ a ∈ range m, (x ^ (2 * a + 1) + (x ^ (2 * a + 1))⁻¹) =
      if x = 1 then (2 * m : K) else -1 := by
  have hinv : ∀ a ∈ range m, (x ^ (2 * a + 1))⁻¹ = x ^ (2 * (m - 1 - a) + 2) := fun a ha => by
    rw [mem_range] at ha
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [← pow_add, show 2 * (m - 1 - a) + 2 + (2 * a + 1) = 2 * m + 1 by omega, hx]
  rw [sum_add_distrib, sum_congr rfl hinv,
    Finset.sum_range_reflect (fun j => x ^ (2 * j + 2)) m, ← sum_add_distrib,
    show (fun a => x ^ (2 * a + 1) + x ^ (2 * a + 2)) =
      fun a => (fun j => x ^ (j + 1)) (2 * a) + (fun j => x ^ (j + 1)) (2 * a + 1) from rfl,
    ← sum_range_two_mul (fun j => x ^ (j + 1))]
  split_ifs with h
  · simp [h]
  · have hs := geom_sum_eq h (2 * m + 1)
    rw [sum_range_succ', hx, sub_self, zero_div, pow_zero] at hs
    exact eq_neg_of_add_eq_zero_left hs

variable {q}

/-- The antisymmetrised powers are those of integers modulo the order. -/
theorem antiPow_eq_of_dvd {N : ℕ} (hq : IsPrimitiveRoot q N) {n n' : ℤ} (h : (N : ℤ) ∣ n - n') :
    antiPow q n = antiPow q n' := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [show n = n' by simpa [sub_eq_zero] using h]
  have h0 : q ≠ 0 := hq.ne_zero hN
  have key : q ^ n = q ^ n' := by
    rw [show n = (n - n') + n' by ring, zpow_add₀ h0, (hq.zpow_eq_one_iff_dvd _).2 h, one_mul]
  rw [antiPow, antiPow, key, zpow_neg, zpow_neg, key]

/-- An antisymmetrised power is odd in the exponent. -/
theorem antiPow_neg (n : ℤ) : antiPow q (-n) = -antiPow q n := by
  rw [antiPow, antiPow, neg_neg, neg_sub]

/-- Telescoping of the series of exponents `j - 1, j - 3, …`. -/
theorem sub_inv_mul_sum_zpow {u : K} (hu : u ≠ 0) (d : ℤ) (j : ℕ) :
    (u - u⁻¹) * ∑ k ∈ range j, u ^ (d + j - 1 - 2 * k) = u ^ (d + j) - u ^ (d - j) := by
  induction j generalizing d with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, mul_add, sum_congr (s₁ := range j) rfl fun k _ =>
      show u ^ (d + (j + 1 : ℕ) - 1 - 2 * (k : ℤ)) = u ^ (d + 1 + j - 1 - 2 * (k : ℤ)) by
        congr 1; push_cast; ring, ih (d + 1)]
    have e : d + 1 - (j : ℤ) = d - j + 1 := by ring
    have e1 : d + 1 + (j : ℤ) = d + (j + 1 : ℕ) := by push_cast; ring
    have e2 : d + ((j + 1 : ℕ) : ℤ) - 1 - 2 * j = d - j := by push_cast; ring
    have e3 : d - ((j + 1 : ℕ) : ℤ) = d - j - 1 := by push_cast; ring
    rw [e, e1, e2, e3, zpow_add_one₀ hu, zpow_sub_one₀ hu]
    ring

/-- The product of two antisymmetrised powers is `q - q⁻¹` times the Clebsch–Gordan series. -/
theorem antiPow_mul {u : K} (hu : u ≠ 0) (n : ℤ) (j : ℕ) :
    antiPow u n * antiPow u j = antiPow u 1 * ∑ k ∈ range j, antiPow u (n + j - 1 - 2 * k) := by
  have h := sub_inv_mul_sum_zpow hu n j
  have h' := sub_inv_mul_sum_zpow (inv_ne_zero hu) n j
  simp only [inv_zpow', inv_inv] at h'
  have h1 : antiPow u 1 = u - u⁻¹ := by simp [antiPow]
  rw [h1]
  simp only [antiPow, sum_sub_distrib]
  rw [mul_sub (u - u⁻¹), h, show (u - u⁻¹) * ∑ k ∈ range j, u ^ (-(n + j - 1 - 2 * k)) =
    -((u⁻¹ - u) * ∑ k ∈ range j, u ^ (-(n + j - 1 - 2 * k))) by ring, h']
  rw [zpow_add₀ hu, sub_eq_add_neg n, zpow_add₀ hu, neg_add, zpow_add₀ hu,
    neg_add, neg_neg, zpow_add₀ hu]
  ring

variable {m : ℕ} (hq : IsPrimitiveRoot q (2 * m + 1))

include hq

/-- Orthogonality of the even-colour S-matrix. -/
theorem sum_kernel_mul {l l' : ℕ} (hl : l < m) (hl' : l' < m) :
    ∑ a ∈ range m, kernel q a l * kernel q a l' =
      if l = l' then -((2 * m + 1 : ℕ) : K) else 0 := by
  classical
  have h0 : q ≠ 0 := hq.ne_zero (by omega)
  have h1 : ∀ d : ℕ, (q ^ d) ^ (2 * m + 1) = 1 := fun d => by
    rw [← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow]
  set y : K := q ^ (2 * l + 1) * (q ^ (2 * l' + 1))⁻¹ with hy
  have hyN : y ^ (2 * m + 1) = 1 := by
    rw [hy, mul_pow, inv_pow, h1, h1, inv_one, one_mul]
  have hterm : ∀ a, kernel q a l * kernel q a l' =
      ((q ^ (2 * l + 1 + (2 * l' + 1))) ^ (2 * a + 1) +
        ((q ^ (2 * l + 1 + (2 * l' + 1))) ^ (2 * a + 1))⁻¹) -
      (y ^ (2 * a + 1) + (y ^ (2 * a + 1))⁻¹) := fun a => by
    simp only [kernel, antiPow, zpow_natCast, zpow_neg, hy]
    have e : ∀ n : ℕ, q ^ ((2 * a + 1) * n) = (q ^ n) ^ (2 * a + 1) := fun n => by
      rw [← pow_mul, Nat.mul_comm]
    rw [e, e, show q ^ (2 * l + 1 + (2 * l' + 1)) = q ^ (2 * l + 1) * q ^ (2 * l' + 1) from
      pow_add _ _ _, mul_pow, mul_pow, inv_pow]
    field_simp
    ring
  have hx : q ^ (2 * l + 1 + (2 * l' + 1)) ≠ 1 := by
    rw [Ne, hq.pow_eq_one_iff_dvd]
    rintro ⟨k, hk⟩
    rcases k with _ | _ | k
    · omega
    · omega
    · nlinarith
  rw [sum_congr rfl fun a _ => hterm a, sum_sub_distrib, sum_odd_powers _ _ (h1 _),
    sum_odd_powers _ _ hyN, if_neg hx]
  by_cases h : l = l'
  · subst h
    rw [if_pos (mul_inv_cancel₀ (pow_ne_zero _ h0)), if_pos rfl]
    push_cast
    ring
  · rw [if_neg ?_, if_neg h, sub_self]
    rw [hy, mul_inv_eq_one₀ (pow_ne_zero _ h0)]
    intro he
    have := hq.pow_inj (by omega) (by omega) he
    omega

/-- The kernel does not vanish in the row of the colour zero. -/
theorem kernel_zero_ne {l : ℕ} (hl : l < m) : kernel q 0 l ≠ 0 := by
  have h0 : q ≠ 0 := hq.ne_zero (by omega)
  simp only [kernel, antiPow, Nat.mul_zero, Nat.zero_add, Nat.one_mul, zpow_natCast, zpow_neg]
  rw [sub_ne_zero]
  intro he
  have : q ^ (2 * l + 1 + (2 * l + 1)) = 1 := by
    rw [pow_add]
    nth_rw 2 [he]
    exact mul_inv_cancel₀ (pow_ne_zero _ h0)
  obtain ⟨k, hk⟩ := (hq.pow_eq_one_iff_dvd _).1 this
  rcases k with _ | _ | k
  · omega
  · omega
  · nlinarith

/-- A row with an odd exponent below twice the order, paired with the row of a colour. -/
theorem sum_antiPow_mul_kernel {c : ℕ} (hc : Odd c) (hc2 : c < 2 * (2 * m + 1)) {b : ℕ}
    (hb : b < m) :
    ∑ l ∈ range m, antiPow q ((c * (2 * l + 1) : ℕ) : ℤ) * kernel q b l =
      -((2 * m + 1 : ℕ) : K) * ((if c = 2 * b + 1 then (1 : K) else 0) -
        if c + (2 * b + 1) = 2 * (2 * m + 1) then 1 else 0) := by
  obtain ⟨a, rfl⟩ := hc
  have key : ∀ a' < m, ∑ l ∈ range m, kernel q a' l * kernel q b l =
      -((2 * m + 1 : ℕ) : K) * if a' = b then 1 else 0 := fun a' ha' => by
    simp only [kernel_comm q a', kernel_comm q b, sum_kernel_mul hq ha' hb, mul_ite, mul_one,
      mul_zero]
  rcases lt_trichotomy a m with ha | rfl | ha
  · refine (key a ha).trans ?_
    rw [if_neg (show ¬(2 * a + 1 + (2 * b + 1) = 2 * (2 * m + 1)) by omega), sub_zero]
    exact congrArg _ (if_congr (by omega) rfl rfl)
  · rw [if_neg (by omega), if_neg (by omega), sub_zero, mul_zero]
    refine sum_eq_zero fun l _ => ?_
    rw [show antiPow q (((2 * a + 1) * (2 * l + 1) : ℕ) : ℤ) = 0 from ?_, zero_mul]
    rw [antiPow_eq_of_dvd hq (n' := 0) ⟨2 * l + 1, by push_cast; ring⟩, antiPow]
    simp
  · have hsum : ∀ l ∈ range m, antiPow q (((2 * a + 1) * (2 * l + 1) : ℕ) : ℤ) * kernel q b l =
        -(kernel q (2 * m - a) l * kernel q b l) := fun l _ => by
      rw [show antiPow q (((2 * a + 1) * (2 * l + 1) : ℕ) : ℤ) = -kernel q (2 * m - a) l from ?_,
        neg_mul]
      rw [kernel, ← antiPow_neg]
      refine antiPow_eq_of_dvd hq ⟨2 * (2 * l + 1), ?_⟩
      push_cast [Nat.cast_sub (show a ≤ 2 * m by omega)]
      ring
    rw [sum_congr rfl hsum, sum_neg_distrib, key _ (by omega),
      if_neg (show ¬(2 * a + 1 = 2 * b + 1) by omega), zero_sub, mul_neg]
    exact congrArg (fun t => -(-((2 * m + 1 : ℕ) : K) * t)) (if_congr (by omega) rfl rfl)

/-- The Verlinde formula for even admissible triples. -/
theorem sum_kernel_mul_mul_div {a b c : ℕ} (ha : a < m) (hb : b < m) (hc : c < m) :
    ∑ l ∈ range m, kernel q a l * kernel q b l * kernel q c l / kernel q 0 l =
      -((2 * m + 1 : ℕ) : K) *
        if c ≤ a + b ∧ a ≤ b + c ∧ b ≤ a + c ∧ a + b + c < 2 * m then 1 else 0 := by
  wlog hab : b ≤ a generalizing a b
  · rw [sum_congr rfl fun l _ => by rw [mul_comm (kernel q a l) (kernel q b l)],
      this hb ha (le_of_not_ge hab)]
    exact congrArg _ (if_congr (by omega) rfl rfl)
  have h0 : q ≠ 0 := hq.ne_zero (by omega)
  have hl : ∀ l ∈ range m, kernel q a l * kernel q b l * kernel q c l / kernel q 0 l =
      ∑ k ∈ range (2 * b + 1),
        antiPow q (((2 * (a + b - k) + 1) * (2 * l + 1) : ℕ) : ℤ) * kernel q c l := by
    intro l hl
    have hl' : l < m := mem_range.1 hl
    have hu : q ^ (2 * l + 1) ≠ 0 := pow_ne_zero _ h0
    have conv : ∀ n : ℕ, antiPow (q ^ (2 * l + 1)) (n : ℤ) =
        antiPow q ((n * (2 * l + 1) : ℕ) : ℤ) := fun n => by
      simp only [antiPow, zpow_neg, zpow_natCast]
      rw [← pow_mul, Nat.mul_comm]
    have hser := antiPow_mul hu ((2 * a + 1 : ℕ) : ℤ) (2 * b + 1)
    have hk : ∀ k ∈ range (2 * b + 1), antiPow (q ^ (2 * l + 1))
        (((2 * a + 1 : ℕ) : ℤ) + (2 * b + 1 : ℕ) - 1 - 2 * k) =
          antiPow q (((2 * (a + b - k) + 1) * (2 * l + 1) : ℕ) : ℤ) := fun k hk => by
      rw [mem_range] at hk
      rw [← conv]
      congr 1
      push_cast [Nat.cast_sub (show k ≤ a + b by omega)]
      ring
    rw [conv, conv, show antiPow (q ^ (2 * l + 1)) 1 = kernel q 0 l by
      rw [← Nat.cast_one (R := ℤ), conv]; rfl, sum_congr rfl hk] at hser
    change antiPow q _ * antiPow q _ * kernel q c l / kernel q 0 l = _
    rw [hser, mul_assoc, mul_div_assoc, ← sum_mul, mul_div_assoc']
    field_simp [kernel_zero_ne hq hl']
  rw [sum_congr rfl hl, sum_comm, sum_congr rfl fun k hk => sum_antiPow_mul_kernel hq
    ⟨a + b - k, rfl⟩ (by rw [mem_range] at hk; omega) hc, ← mul_sum, sum_sub_distrib]
  congr 1
  have one : ∀ (P : ℕ → Prop) [DecidablePred P] (Q : Prop) [Decidable Q] (k₀ : ℕ),
      (∀ k ∈ range (2 * b + 1), P k → k = k₀) →
      (Q ↔ k₀ ∈ range (2 * b + 1) ∧ P k₀) →
      (∑ k ∈ range (2 * b + 1), if P k then (1 : K) else 0) = if Q then 1 else 0 := by
    intro P _ Q _ k₀ huniq hQ
    by_cases h : Q
    · rw [if_pos h, sum_eq_single k₀ (fun k hk hne => if_neg fun hP => hne (huniq k hk hP))
        (fun hn => absurd (hQ.1 h).1 hn), if_pos (hQ.1 h).2]
    · rw [if_neg h]
      exact sum_eq_zero fun k hk => if_neg fun hP => h (hQ.2 (huniq k hk hP ▸ ⟨hk, hP⟩))
  rw [one _ (c ≤ a + b ∧ a ≤ b + c) (a + b - c) (fun k hk h => by rw [mem_range] at hk; omega)
      (by rw [mem_range]; omega),
    one _ (2 * m ≤ a + b + c) (a + b + c - 2 * m) (fun k hk h => by rw [mem_range] at hk; omega)
      (by rw [mem_range]; omega)]
  split_ifs <;> first | omega | simp

omit hq in
/-- The product over three ends at each of finitely many vertices of a weight summed over a
matrix: if the rows of the matrix are orthogonal along edges and the graph is connected, only the
constant labellings of the vertices remain. -/
theorem sum_prod_vertices {V Ed ι L : Type*} [Fintype V] [Fintype Ed] [Fintype ι] [Fintype L]
    [DecidableEq V] [DecidableEq Ed] [DecidableEq L] [Nonempty V]
    (vert : Ed × Bool → V) (S : ι → L → K) (w : L → K) (C : K)
    (horth : ∀ l l', ∑ a, S a l * S a l' = if l = l' then C else 0)
    (hconn : ∀ lam : V → L, (∀ e, lam (vert (e, false)) = lam (vert (e, true))) →
      ∀ u v, lam u = lam v) :
    ∑ σ : Ed → ι, ∏ v, ∑ l, w l * ∏ h ∈ univ.filter (fun h => vert h = v), S (σ h.1) l =
      C ^ Fintype.card Ed * ∑ l, w l ^ Fintype.card V := by
  classical
  simp only [Fintype.prod_sum, prod_mul_distrib]
  rw [sum_comm]
  have hσ : ∀ (lam : V → L) (σ : Ed → ι),
      ∏ v, ∏ h ∈ univ.filter (fun h => vert h = v), S (σ h.1) (lam v) =
        ∏ e, S (σ e) (lam (vert (e, false))) * S (σ e) (lam (vert (e, true))) := fun lam σ => by
    rw [show ∏ v, ∏ h ∈ univ.filter (fun h => vert h = v), S (σ h.1) (lam v) =
        ∏ v, ∏ h ∈ univ.filter (fun h => vert h = v), S (σ h.1) (lam (vert h)) from
      prod_congr rfl fun v _ => prod_congr rfl fun h hh => by rw [(mem_filter.1 hh).2],
      prod_fiberwise, Fintype.prod_prod_type]
    simp only [Fintype.prod_bool]
    exact prod_congr rfl fun e _ => mul_comm _ _
  have key : ∀ lam : V → L,
      ∑ σ : Ed → ι, (∏ v, w (lam v)) * ∏ v, ∏ h ∈ univ.filter (fun h => vert h = v),
        S (σ h.1) (lam v) =
      ∑ l, if lam = (fun _ => l) then C ^ Fintype.card Ed * w l ^ Fintype.card V else 0 := by
    intro lam
    simp only [hσ, ← mul_sum]
    rw [← Fintype.prod_sum (fun e a => S a (lam (vert (e, false))) * S a (lam (vert (e, true))))]
    simp only [horth]
    by_cases hc : ∀ e, lam (vert (e, false)) = lam (vert (e, true))
    · obtain ⟨u₀⟩ := ‹Nonempty V›
      have hl : lam = fun _ => lam u₀ := funext fun u => hconn lam hc u u₀
      rw [sum_eq_single (lam u₀) (fun l _ hne => if_neg fun he => hne (congrFun he u₀).symm)
        (fun hn => absurd (mem_univ _) hn), if_pos hl, prod_congr rfl fun e _ => if_pos (hc e),
        prod_congr rfl fun v _ => by rw [congrFun hl v], prod_const, prod_const, card_univ,
        card_univ, mul_comm]
    · obtain ⟨e, he⟩ := not_forall.1 hc
      rw [prod_eq_zero (mem_univ e) (if_neg he), mul_zero]
      refine (sum_eq_zero fun l _ => if_neg fun hl => ?_).symm
      exact he (by rw [hl])
  rw [sum_congr rfl fun lam _ => key lam, sum_comm, mul_sum]
  exact sum_congr rfl fun l _ => by simp

end Canon.EvenFusion

namespace Canon.EmbeddedTrivalentGraph

open Finset EvenFusion

variable {X : Type*} [TopologicalSpace X] (Γ : EmbeddedTrivalentGraph X)

/-- A graph without circle components is connected when a labelling of its vertices that agrees
along every edge is constant. -/
def IsVertexConnected : Prop :=
  ∀ f : Fin Γ.numVertices → ℕ, (∀ e u v, Γ.ends e = some (u, v) → f u = f v) → ∀ u v, f u = f v

variable {K : Type*} [Field K]

/-- The number of even admissible colourings at level `2 m + 1` of a connected trivalent graph
with a vertex and no circle component. -/
theorem card_evenColourings {m : ℕ} (hm : 1 ≤ m) {q : K} (hq : IsPrimitiveRoot q (2 * m + 1))
    (hcirc : ∀ e, Γ.ends e ≠ none) (hconn : Γ.IsVertexConnected) (hV : 0 < Γ.numVertices)
    (hN : ((2 * m + 1 : ℕ) : K) ≠ 0) :
    (Nat.card {σ : Fin Γ.numEdges → ℕ // Γ.IsEvenAdmissibleColouring (2 * m + 1) σ} : K) =
      (-((2 * m + 1 : ℕ) : K)) ^ Γ.numEdges *
        ∑ l ∈ range m, ((-((2 * m + 1 : ℕ) : K)) * kernel q 0 l)⁻¹ ^ Γ.numVertices := by
  classical
  have : Nonempty (Fin Γ.numVertices) := ⟨⟨0, hV⟩⟩
  have hex : ∀ h, ∃ v, Γ.endVertex h = some v := fun h => by
    rcases he : Γ.ends h.1 with _ | p
    · exact absurd he (hcirc _)
    · exact ⟨bif h.2 then p.2 else p.1, by simp [endVertex, he]⟩
  choose vert hvert using hex
  have hfib : ∀ v, ∃ h : Fin 3 → Fin Γ.numEdges × Bool, Function.Injective h ∧
      univ.image h = univ.filter fun x => vert x = v := fun v => by
    have hcard : (univ.filter fun x => vert x = v).card = 3 := by
      rw [← Γ.trivalent v, Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h ▸ hvert x, fun h => Option.some.inj ((hvert x).symm.trans h)⟩
    let e := (Finset.equivFinOfCardEq hcard).symm
    refine ⟨fun k => (e k).1, fun i j h => e.injective (Subtype.ext h), ?_⟩
    ext x
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨k, hk⟩ => hk ▸ by simp,
      fun h => ⟨e.symm ⟨x, h⟩, by simp⟩⟩
  choose half hinj himg using hfib
  let adm : (Fin Γ.numEdges → Fin m) → Fin Γ.numVertices → Prop := fun s v =>
    (s (half v 2).1 : ℕ) ≤ s (half v 0).1 + s (half v 1).1 ∧
      (s (half v 0).1 : ℕ) ≤ s (half v 1).1 + s (half v 2).1 ∧
      (s (half v 1).1 : ℕ) ≤ s (half v 0).1 + s (half v 2).1 ∧
      (s (half v 0).1 : ℕ) + s (half v 1).1 + s (half v 2).1 < 2 * m
  have hiff : ∀ s : Fin Γ.numEdges → Fin m,
      Γ.IsEvenAdmissibleColouring (2 * m + 1) (fun e => 2 * (s e : ℕ)) ↔ ∀ v, adm s v := by
    intro s
    constructor
    · rintro ⟨-, -, h⟩ v
      have hk : ∀ k, Γ.endVertex (half v k) = some v := fun k => by
        have : half v k ∈ univ.image (half v) := mem_image_of_mem _ (mem_univ k)
        rw [himg] at this
        rw [hvert, (mem_filter.1 this).2]
      have := h v (half v) (hinj v) hk
      simp only [IsAdmissibleTriple, adm] at this ⊢
      omega
    · refine fun h => ⟨⟨by omega, ⟨m, rfl⟩⟩, fun e => ⟨even_two_mul _, ?_⟩, fun v k hk hv => ?_⟩
      · have := (s e).isLt
        simp only
        omega
      have hmem : ∀ i, ∃ j, half v j = k i := fun i => by
        have : k i ∈ univ.image (half v) := by
          rw [himg, mem_filter]
          exact ⟨mem_univ _, Option.some.inj ((hvert _).symm.trans (hv i))⟩
        simpa using this
      choose π hπ using hmem
      have hπi : Function.Injective π := fun i j e => hk (by rw [← hπ i, ← hπ j, e])
      have hv' := h v
      simp only [adm] at hv'
      simp only [IsAdmissibleTriple, ← hπ, Nat.even_iff]
      have d01 : π 0 ≠ π 1 := hπi.ne (by decide)
      have d02 : π 0 ≠ π 2 := hπi.ne (by decide)
      have d12 : π 1 ≠ π 2 := hπi.ne (by decide)
      have := (s (half v 0).1).isLt
      have := (s (half v 1).1).isLt
      have := (s (half v 2).1).isLt
      generalize π 0 = a at *
      generalize π 1 = b at *
      generalize π 2 = c at *
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at d01 d02 d12 ⊢ <;> omega
  let φ : {s : Fin Γ.numEdges → Fin m // ∀ v, adm s v} →
      {σ : Fin Γ.numEdges → ℕ // Γ.IsEvenAdmissibleColouring (2 * m + 1) σ} := fun s =>
    ⟨fun e => 2 * (s.1 e : ℕ), (hiff s.1).2 s.2⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun s t h => Subtype.ext (funext fun e => Fin.ext ?_), fun σ => ?_⟩
    · have := congrFun (congrArg Subtype.val h) e
      simp only [φ] at this
      omega
    · have hs : ∀ e, σ.1 e / 2 < m := fun e => by
        have := σ.2.2.1 e
        rw [Nat.even_iff] at this
        omega
      have he : (fun e => 2 * ((⟨σ.1 e / 2, hs e⟩ : Fin m) : ℕ)) = σ.1 := funext fun e => by
        have := (σ.2.2.1 e).1
        rw [Nat.even_iff] at this
        simp only
        omega
      exact ⟨⟨fun e => ⟨σ.1 e / 2, hs e⟩, (hiff _).1 (he.symm ▸ σ.2)⟩, Subtype.ext he⟩
  rw [← Nat.card_eq_of_bijective φ hφ, Nat.card_eq_fintype_card, Fintype.card_subtype,
    ← Finset.sum_boole]
  have hfac : ∀ s : Fin Γ.numEdges → Fin m, (if ∀ v, adm s v then (1 : K) else 0) =
      ∏ v, ∑ l : Fin m, ((-((2 * m + 1 : ℕ) : K)) * kernel q 0 l)⁻¹ *
        ∏ h ∈ univ.filter (fun h => vert h = v), kernel q (s h.1) l := by
    intro s
    rw [show (if ∀ v, adm s v then (1 : K) else 0) = ∏ v, if adm s v then (1 : K) else 0 by
      by_cases h : ∀ v, adm s v
      · rw [if_pos h, prod_congr rfl fun v _ => if_pos (h v), prod_const_one]
      · obtain ⟨v, hv⟩ := not_forall.1 h
        rw [if_neg h, prod_eq_zero (mem_univ v) (if_neg hv)]]
    refine prod_congr rfl fun v _ => ?_
    simp only [← himg, prod_image (hinj v).injOn, Fin.prod_univ_three]
    rw [Fin.sum_univ_eq_sum_range (fun l => ((-((2 * m + 1 : ℕ) : K)) * kernel q 0 l)⁻¹ *
      (kernel q (s (half v 0).1) l * kernel q (s (half v 1).1) l * kernel q (s (half v 2).1) l)),
      sum_congr rfl fun l _ => show _ = (-((2 * m + 1 : ℕ) : K))⁻¹ *
        (kernel q (s (half v 0).1) l * kernel q (s (half v 1).1) l * kernel q (s (half v 2).1) l /
          kernel q 0 l) by rw [mul_inv, div_eq_mul_inv]; ring,
      ← mul_sum, sum_kernel_mul_mul_div hq (Fin.isLt _) (Fin.isLt _) (Fin.isLt _),
      ← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.2 hN), one_mul]
  rw [sum_congr rfl fun s _ => hfac s,
    sum_prod_vertices vert (fun (a : Fin m) (l : Fin m) => kernel q a l)
      (fun l : Fin m => ((-((2 * m + 1 : ℕ) : K)) * kernel q 0 l)⁻¹) (-((2 * m + 1 : ℕ) : K))]
  · rw [Fintype.card_fin, Fintype.card_fin,
      Fin.sum_univ_eq_sum_range (fun l => ((-((2 * m + 1 : ℕ) : K)) * kernel q 0 l)⁻¹ ^
        Γ.numVertices)]
  · intro l l'
    rw [Fin.sum_univ_eq_sum_range (fun a => kernel q a l * kernel q a l'),
      sum_kernel_mul hq l.isLt l'.isLt]
    simp only [Fin.ext_iff]
  · intro lam hlam u v
    refine Fin.ext (hconn (fun w => (lam w : ℕ)) (fun e u v he => ?_) u v)
    have h1 : vert (e, false) = u :=
      Option.some.inj ((hvert _).symm.trans (by simp [endVertex, he]))
    have h2 : vert (e, true) = v :=
      Option.some.inj ((hvert _).symm.trans (by simp [endVertex, he]))
    simpa [h1, h2] using congrArg Fin.val (hlam e)

/-- Connected trivalent graphs with the same numbers of vertices and edges, with a vertex and
without circle components, have equally many colourings at every level: the number depends only
on the genus of a graph. -/
theorem card_evenColourings_eq {Y : Type*} [TopologicalSpace Y] (Γ' : EmbeddedTrivalentGraph Y)
    (p : ℕ) (hcirc : ∀ e, Γ.ends e ≠ none) (hcirc' : ∀ e, Γ'.ends e ≠ none)
    (hconn : Γ.IsVertexConnected) (hconn' : Γ'.IsVertexConnected) (hV : 0 < Γ.numVertices)
    (hv : Γ.numVertices = Γ'.numVertices) (he : Γ.numEdges = Γ'.numEdges) :
    Nat.card {σ : Fin Γ.numEdges → ℕ // Γ.IsEvenAdmissibleColouring p σ} =
      Nat.card {σ : Fin Γ'.numEdges → ℕ // Γ'.IsEvenAdmissibleColouring p σ} := by
  by_cases hp : 3 ≤ p ∧ Odd p
  · obtain ⟨h3, m, rfl⟩ := hp
    have hq := Complex.isPrimitiveRoot_exp (2 * m + 1) (by omega)
    have hN : ((2 * m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    refine Nat.cast_injective (R := ℂ) ?_
    rw [Γ.card_evenColourings (by omega) hq hcirc hconn hV hN,
      Γ'.card_evenColourings (by omega) hq hcirc' hconn' (hv ▸ hV) hN, hv, he]
  · have : IsEmpty {σ : Fin Γ.numEdges → ℕ // Γ.IsEvenAdmissibleColouring p σ} :=
      ⟨fun σ => hp σ.2.1⟩
    have : IsEmpty {σ : Fin Γ'.numEdges → ℕ // Γ'.IsEvenAdmissibleColouring p σ} :=
      ⟨fun σ => hp σ.2.1⟩
    simp

end Canon.EmbeddedTrivalentGraph
