/-
Tests of the half-twist eigenvalue.
-/
import Canon.LinkPoly.KauffmanBracket.Sanity
import Canon.Published3.Skein.ColourEigenvalues
import Canon.Published3.Skein.HalfTwistEigenvalue
import Canon.Skein.Braid.Representation.Sanity

/-!
# Tests of the half-twist eigenvalue

* Two colours that turn back along one more strand each have the eigenvalue multiplied by a power
  of `-A`; with the value on the largest colour this gives all values.
* The square is the quotient of the twist eigenvalues of the three colours.
* In the Temperley–Lieb algebra, a strand that crosses `n` strands acts by these scalars on the two
  parts of the colours `n + 1` and `n - 1`.
* The brackets of the Hopf link and of the left-handed trefoil, closures of two and three
  left-handed half twists of two strands, are sums over the two colours `0` and `2`.
-/

namespace Published3.HalfTwistSanity

open Published3.Skein Diagram LinkPoly LinkPoly.KauffmanBracketSanity TemperleyLieb

variable {R : Type} [CommRing R] (A : Rˣ)

/-- On the largest colour each of the `a * b` crossings of single strands contributes `A⁻¹`. -/
theorem halfTwistEigenvalue_add (a b : ℕ) :
    halfTwistEigenvalue A a b (a + b) = ((A⁻¹ ^ (a * b) : Rˣ) : R) := by
  have h1 : (a : ℤ) + b - (a + b : ℕ) = 0 := by push_cast; ring
  have h2 : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 - ((a + b : ℕ) : ℤ) ^ 2 = 2 * -((a * b : ℕ) : ℤ) := by
    push_cast; ring
  rw [halfTwistEigenvalue, h1, h2, Int.mul_ediv_cancel_left _ two_ne_zero, zero_add, zpow_neg,
    zpow_natCast, inv_pow]
  simp

/-- Two strands of the colours `a + 1` and `b + 1` that meet in the colour `c` have an arc which
turns from one to the other.  The arc crosses itself, for the factor `-A³`, and each of the
`a + b` other strands, for the factor `A`. -/
theorem halfTwistEigenvalue_succ_succ {a b c : ℕ} (h : Even (a + b + c)) :
    halfTwistEigenvalue A (a + 1) (b + 1) c =
      -(A : R) ^ (a + b + 3) * halfTwistEigenvalue A a b c := by
  obtain ⟨k, hk⟩ := h
  have hc : (c : ℤ) = 2 * k - a - b := by
    have : ((a + b + c : ℕ) : ℤ) = (k + k : ℕ) := congrArg _ hk
    push_cast at this
    linarith
  have e1 : ((a + 1 : ℕ) : ℤ) + (b + 1 : ℕ) - c = 2 * (a + b - k + 1) := by
    rw [hc]; push_cast; ring
  have e2 : (a : ℤ) + b - c = 2 * (a + b - k) := by rw [hc]; ring
  have e3 : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 - (c : ℤ) ^ 2 =
      2 * (2 * k * (a + b) - 2 * k ^ 2 - a * b) := by
    rw [hc]; ring
  have e4 : ((a + 1 : ℕ) : ℤ) ^ 2 + ((b + 1 : ℕ) : ℤ) ^ 2 - (c : ℤ) ^ 2 =
      2 * (2 * k * (a + b) - 2 * k ^ 2 - a * b + (a + b + 1)) := by
    rw [hc]; push_cast; ring
  rw [halfTwistEigenvalue, halfTwistEigenvalue, e1, e2, e3, e4]
  simp only [Int.mul_ediv_cancel_left _ (two_ne_zero (α := ℤ))]
  have e5 : 2 * ((a : ℤ) + b - k + 1) + (2 * k * (a + b) - 2 * k ^ 2 - a * b + (a + b + 1)) =
      ((a + b + 3 : ℕ) : ℤ) + (2 * (a + b - k) + (2 * k * (a + b) - 2 * k ^ 2 - a * b)) := by
    push_cast; ring
  rw [e5, zpow_add, zpow_add, zpow_natCast, zpow_one]
  push_cast
  ring

/-- Two left-handed half twists are a left-handed full twist of the pair, so the square of the
half-twist eigenvalue is the quotient of the twist eigenvalues of the three colours. -/
theorem halfTwistEigenvalue_sq {a b c : ℕ} (h : Even (a + b + c)) :
    halfTwistEigenvalue A a b c ^ 2 * twistEigenvalue (A : R) c =
      twistEigenvalue (A : R) a * twistEigenvalue (A : R) b := by
  obtain ⟨k, hk⟩ := h
  have hc : (c : ℤ) = 2 * k - a - b := by
    have : ((a + b + c : ℕ) : ℤ) = (k + k : ℕ) := congrArg _ hk
    push_cast at this
    linarith
  have e2 : (a : ℤ) + b - c = 2 * (a + b - k) := by rw [hc]; ring
  have e3 : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 - (c : ℤ) ^ 2 =
      2 * (2 * k * (a + b) - 2 * k ^ 2 - a * b) := by
    rw [hc]; ring
  have tw : ∀ n : ℕ, twistEigenvalue (A : R) n =
      (((-1) ^ (n : ℤ) * A ^ ((n : ℤ) ^ 2 + 2 * n) : Rˣ) : R) := fun n => by
    have : (n : ℤ) ^ 2 + 2 * n = ((n ^ 2 + 2 * n : ℕ) : ℤ) := by push_cast; ring
    rw [twistEigenvalue, this, zpow_natCast, zpow_natCast]
    push_cast
    ring
  have sq : ∀ z : ℤ, ((-1 : Rˣ) ^ z) ^ 2 = 1 := fun z => by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    simp
  rw [tw, tw, tw, halfTwistEigenvalue, e2, e3, Int.mul_ediv_cancel_left _ two_ne_zero,
    Int.mul_ediv_cancel_left _ two_ne_zero, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
    ← Units.val_mul, mul_pow, sq, one_mul, mul_mul_mul_comm, ← zpow_add, ← zpow_add, mul_left_comm,
    ← zpow_natCast (A ^ _), ← zpow_mul, ← zpow_add]
  congr 2
  · have : (c : ℤ) = a + b + 2 * (k - a - b) := by rw [hc]; ring
    rw [this, zpow_add, zpow_mul]
    simp
  · rw [hc]
    congr 1
    push_cast
    ring

/-- A product of crossings `A⁻¹ + A e_i` in a Temperley–Lieb algebra acts on an element that all
`e_i` kill by a power of `A⁻¹`. -/
theorem mul_prod_of_killed {B : Type} [Ring B] [Algebra R B] {k : ℕ} (e : ℕ → B) (p : B)
    (hp : ∀ i < k, p * e i = 0) :
    p * ((List.range k).map fun i => ((A⁻¹ : Rˣ) : R) • (1 : B) + (A : R) • e i).prod =
      ((A⁻¹ : Rˣ) : R) ^ k • p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ← mul_assoc,
      ih fun i hi => hp i (by omega)]
    simp [mul_add, hp k (by omega), smul_smul, pow_succ']

/-- The same product on an element that all `e_i` but the first kill, in front of the next
generator. -/
theorem mul_prod_mul_of_killed {B : Type} [Ring B] [Algebra R B] {k : ℕ} (e : ℕ → B) (p : B)
    (hp : ∀ i, i ≠ 0 → i ≤ k → p * e i = 0)
    (hc : ∀ i j, i + 2 ≤ j → j ≤ k → e i * e j = e j * e i) :
    p * ((List.range k).map fun i => ((A⁻¹ : Rˣ) : R) • (1 : B) + (A : R) • e i).prod * e k =
      (A : R) ^ k • (p * ((List.range k).map e).prod * e k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Commute ((List.range k).map fun i =>
        ((A⁻¹ : Rˣ) : R) • (1 : B) + (A : R) • e i).prod (e (k + 1)) := by
      refine Commute.list_prod_left _ _ fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      have hi' := List.mem_range.1 hi
      exact ((Commute.one_left _).smul_left _).add_left
        (Commute.smul_left (hc i (k + 1) (by omega) le_rfl) _)
    have ih := ih (fun i h0 hi => hp i h0 (by omega)) fun i j h hj => hc i j h (by omega)
    rw [List.range_succ, List.map_append, List.map_append, List.prod_append, List.prod_append,
      List.map_singleton, List.map_singleton, List.prod_singleton, List.prod_singleton,
      ← mul_assoc, ← mul_assoc, mul_add, add_mul, mul_smul_comm, mul_one, mul_smul_comm, ih,
      smul_mul_assoc, mul_assoc p, h1.eq, ← mul_assoc p, hp (k + 1) (by omega) le_rfl, zero_mul,
      smul_zero, zero_add, smul_mul_assoc, smul_mul_assoc, smul_smul, pow_succ']

/-- The left-handed crossings of the first strand with the others, as a braid. -/
def strandCrossing (n : ℕ) : BraidGroup (n + 1) :=
  (List.ofFn fun i : Fin n => (BraidGroup.sigma (n := n + 1) i)⁻¹).prod

/-- The value of the crossing braid in the Temperley–Lieb algebra. -/
theorem braidRep_strandCrossing (n : ℕ)
    (f : ℕ → TemperleyLieb R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) (n + 1))
    (hf : ∀ i : Fin n, f i = e R _ (n + 1) i) :
    (braidRep (n + 1) A (strandCrossing n)).val =
      ((List.range n).map fun i => ((A⁻¹ : Rˣ) : R) • 1 + (A : R) • f i).prod := by
  have h : (List.range n).map (fun i => ((A⁻¹ : Rˣ) : R) • 1 + (A : R) • f i) =
      List.ofFn fun i : Fin n => (braidRep (n + 1) A (BraidGroup.sigma (n := n + 1) i)⁻¹).val := by
    rw [← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
    refine List.map_congr_left fun i _ => ?_
    rw [BraidRepresentationSanity.braidRep_sigma_inv, Function.comp_apply, hf]
  rw [h, strandCrossing, map_list_prod, List.map_ofFn]
  exact (map_list_prod (Units.coeHom _) _).trans (by rw [List.map_ofFn]; rfl)

/-- A strand crosses `n` strands.  On an element of the Temperley–Lieb algebra that all generators
kill, such as the Jones–Wenzl idempotent, the crossing acts by the eigenvalue of the colours `n`,
`1` and `n + 1`. -/
theorem mul_strandCrossing_add (n : ℕ)
    (p : TemperleyLieb R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) (n + 1))
    (hp : ∀ i : Fin n, p * e R _ (n + 1) i = 0) :
    p * (braidRep (n + 1) A (strandCrossing n)).val = halfTwistEigenvalue A n 1 (n + 1) • p := by
  let f (i : ℕ) : TemperleyLieb R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) (n + 1) :=
    if h : i < n then e R _ (n + 1) ⟨i, h⟩ else 0
  rw [braidRep_strandCrossing A n f fun i => dif_pos i.2, mul_prod_of_killed A f p fun i hi => by
    rw [show f i = _ from dif_pos hi, hp], halfTwistEigenvalue_add]
  simp

/-- A strand crosses `n + 1` strands and then turns back along the last of them.  In front of an
element that all generators but the first kill, such as the Jones–Wenzl idempotent on the last
`n + 1` strands, the crossing can be removed: what remains is the turned strand, times the
eigenvalue of the colours `n + 1`, `1` and `n`. -/
theorem mul_strandCrossing_turn (n : ℕ)
    (p : TemperleyLieb R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) (n + 2))
    (hp : ∀ i : Fin (n + 1), i ≠ 0 → p * e R _ (n + 2) i = 0) :
    p * (braidRep (n + 2) A (strandCrossing (n + 1))).val * e R _ (n + 2) (Fin.last n) =
      halfTwistEigenvalue A (n + 1) 1 n •
        (p * (List.ofFn fun i : Fin (n + 1) => e R _ (n + 2) i).prod) := by
  let f (i : ℕ) : TemperleyLieb R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) (n + 2) :=
    if h : i < n + 1 then e R _ (n + 2) ⟨i, h⟩ else 0
  have hf : ∀ i (h : i < n + 1), f i = e R _ (n + 2) ⟨i, h⟩ := fun i h => dif_pos h
  have hl : (List.ofFn fun i : Fin (n + 1) => e R _ (n + 2) i) = (List.range (n + 1)).map f := by
    rw [← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
    exact List.map_congr_left fun i _ => (hf i i.2).symm
  have key := mul_prod_mul_of_killed A (k := n) f p
    (fun i h0 hi => by
      rw [hf i (by omega)]
      exact hp _ fun h => h0 (congrArg Fin.val h))
    fun i j hij hj => by
      rw [hf i (by omega), hf j (by omega)]
      exact e_comm _ _ hij
  have hsq : f n * f n = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • f n := by
    rw [hf n (by omega)]
    exact e_sq _ _ _
  have hv : halfTwistEigenvalue A (n + 1) 1 n = -(A : R) ^ (n + 3) := by
    have h := halfTwistEigenvalue_succ_succ A (a := n) (b := 0) (c := n) ⟨n, by ring⟩
    have h0 := halfTwistEigenvalue_add A n 0
    simp only [add_zero, mul_zero, pow_zero, Units.val_one, zero_add] at h h0
    rw [h, h0, mul_one]
  rw [braidRep_strandCrossing A (n + 1) f fun i => hf i i.2, hl, hv,
    show e R _ (n + 2) (Fin.last n) = f n from (hf n (by omega)).symm]
  rw [List.range_succ, List.map_append, List.map_append, List.prod_append, List.prod_append,
    List.map_singleton, List.map_singleton, List.prod_singleton, List.prod_singleton, mul_assoc,
    mul_assoc, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hsq, smul_smul, ← add_smul,
    mul_smul_comm, mul_smul_comm, ← mul_assoc, key, smul_smul, ← mul_assoc]
  congr 1
  linear_combination (-(A : R) ^ n * ((A⁻¹ : Rˣ) : R)) * A.mul_inv

/-- Two single strands: with the colour `0` the crossing closes up to a curl, with the colour `2`
the strands run on side by side. -/
theorem halfTwistEigenvalue_one_one :
    halfTwistEigenvalue A 1 1 0 = -(A : R) ^ 3 ∧
      halfTwistEigenvalue A 1 1 2 = ((A⁻¹ : Rˣ) : R) := by
  constructor <;> simp [halfTwistEigenvalue]

/-- The closure of two left-handed half twists of two strands is a Hopf link.  Its bracket is the
sum over the colours `0` and `2` of the squared eigenvalue times the value of a coloured circle. -/
theorem bracketAt_hopf :
    bracketAt A Example.hopf = halfTwistEigenvalue A 1 1 0 ^ 2 +
      halfTwistEigenvalue A 1 1 2 ^ 2 * ((A : R) ^ 4 + 1 + ((A⁻¹ : Rˣ) : R) ^ 4) := by
  obtain ⟨h0, h2⟩ := halfTwistEigenvalue_one_one A
  rw [← eval₂_kauffmanBracket, kauffmanBracket_hopf, h0, h2]
  simp
  linear_combination (((A⁻¹ : Rˣ) : R) ^ 2 * ((A : R) * ((A⁻¹ : Rˣ) : R) + 1)) * A.mul_inv

/-- The closure of three left-handed half twists of two strands is the left-handed trefoil.  Its
bracket is the same sum with the cubes of the eigenvalues. -/
theorem bracketAt_trefoilLeft :
    bracketAt A Example.trefoilLeft = halfTwistEigenvalue A 1 1 0 ^ 3 +
      halfTwistEigenvalue A 1 1 2 ^ 3 * ((A : R) ^ 4 + 1 + ((A⁻¹ : Rˣ) : R) ^ 4) := by
  obtain ⟨h0, h2⟩ := halfTwistEigenvalue_one_one A
  rw [← eval₂_kauffmanBracket, kauffmanBracket_trefoilLeft, h0, h2]
  simp
  linear_combination ((((A⁻¹ : Rˣ) : R) ^ 3 - (A : R) ^ 5) * ((A : R) * ((A⁻¹ : Rˣ) : R) + 1) -
    (A : R) ^ 3 * ((A⁻¹ : Rˣ) : R) ^ 2) * A.mul_inv

/-- Values at `A = 2`: a curl, two strands side by side, a strand that turns back along one of two
strands, two strands of the colour `2` that meet in the colours `2` and `4`. -/
theorem halfTwistEigenvalue_values :
    halfTwistEigenvalue (Units.mk0 (2 : ℚ) two_ne_zero) 1 1 0 = -8 ∧
      halfTwistEigenvalue (Units.mk0 (2 : ℚ) two_ne_zero) 1 1 2 = 1 / 2 ∧
      halfTwistEigenvalue (Units.mk0 (2 : ℚ) two_ne_zero) 2 1 1 = -16 ∧
      halfTwistEigenvalue (Units.mk0 (2 : ℚ) two_ne_zero) 2 2 2 = -16 ∧
      halfTwistEigenvalue (Units.mk0 (2 : ℚ) two_ne_zero) 2 2 4 = 1 / 16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [halfTwistEigenvalue]

end Published3.HalfTwistSanity
