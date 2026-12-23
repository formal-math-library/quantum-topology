/-
Tests for the Hogancamp–Mellit recursion.
-/
import Canon.TorusLinkHomology.HogancampMellit
import Canon.Lemmas.TorusLinkHomology.HogancampMellit
import Canon.Lemmas.RingTheory.FractionEval
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for `HogancampMellit.IsAdmissible` and `HogancampMellit.poly`

* The variables `q`, `t`, `a` are algebraically independent.  The coefficients are the polynomials
  in `q`, `t`, `t⁻¹`, `a`, `(1 - q)⁻¹` over the natural numbers; `t⁻¹` and `(1 + a) / (1 - q)` are
  among them, `-1`, `1 / 2`, `q⁻¹` and `a⁻¹` are not.
* Values of the family: the unknots `T(1, n)`, the Hopf link `T(2, 2)`, the trefoil `T(2, 3)`,
  the torus link `T(4, 6)` of Example 1.3 of the source, the values of its Examples 4.7 and 4.8,
  relation (3.8) and the symmetry in the two sequences.
* The family is admissible; the assignments `0`, `1` and twice the family are not; an
  admissible assignment is the family, so it has the same values and symmetry.
-/

namespace HogancampMellit

open MvPolynomial FractionEval

/-! ### The variables -/

/-- The three variables are algebraically independent over `ℚ`. -/
theorem algebraicIndependent_q_t_a : AlgebraicIndependent ℚ ![q, t, a] := by
  have h : ![q, t, a] = fun i => algebraMap (MvPolynomial (Fin 3) ℚ)
      (FractionRing (MvPolynomial (Fin 3) ℚ)) (X i) := by
    funext i
    fin_cases i <;> rfl
  have h' : (aeval ![q, t, a] : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] _) =
      IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 3) ℚ)
        (FractionRing (MvPolynomial (Fin 3) ℚ)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [h]
    simp
  rw [AlgebraicIndependent, h']
  exact IsFractionRing.injective _ _

/-- `q` and `t` are different variables. -/
theorem q_ne_t : q ≠ t := fun h =>
  absurd (IsFractionRing.injective (MvPolynomial (Fin 3) ℚ) _ h) (by simp [X_injective.eq_iff])

/-- `q` and `a` are different variables. -/
theorem q_ne_a : q ≠ a := fun h =>
  absurd (IsFractionRing.injective (MvPolynomial (Fin 3) ℚ) _ h) (by simp [X_injective.eq_iff])

/-- `t` and `a` are different variables. -/
theorem t_ne_a : t ≠ a := fun h =>
  absurd (IsFractionRing.injective (MvPolynomial (Fin 3) ℚ) _ h) (by simp [X_injective.eq_iff])

/-- At the point `x` the variable `q` takes the value `x 0`. -/
theorem q_evalsTo (x : Fin 3 → ℚ) : EvalsTo (MvPolynomial.eval x) q (x 0) := by
  simpa [q] using evalsTo_algebraMap (K := FractionRing (MvPolynomial (Fin 3) ℚ))
    (MvPolynomial.eval x) (X 0)

/-- At the point `x` the variable `t` takes the value `x 1`. -/
theorem t_evalsTo (x : Fin 3 → ℚ) : EvalsTo (MvPolynomial.eval x) t (x 1) := by
  simpa [t] using evalsTo_algebraMap (K := FractionRing (MvPolynomial (Fin 3) ℚ))
    (MvPolynomial.eval x) (X 1)

/-- At the point `x` the variable `a` takes the value `x 2`. -/
theorem a_evalsTo (x : Fin 3 → ℚ) : EvalsTo (MvPolynomial.eval x) a (x 2) := by
  simpa [a] using evalsTo_algebraMap (K := FractionRing (MvPolynomial (Fin 3) ℚ))
    (MvPolynomial.eval x) (X 2)

/-! ### The coefficient semiring -/

/-- `t⁻¹` is a coefficient. -/
theorem inv_t_mem : t⁻¹ ∈ coeffSemiring :=
  inv_t_mem_coeffSemiring

/-- The series of the unknot, `(1 + a) / (1 - q)`, is a coefficient. -/
theorem unknot_mem : (1 + a) / (1 - q) ∈ coeffSemiring :=
  unknot_mem_coeffSemiring

/-- Every coefficient takes a non-negative value at `(q, t, a) = (1/2, 1, 1)`. -/
theorem coeffSemiring_le_nonneg :
    coeffSemiring ≤ nonneg (MvPolynomial.eval (![1 / 2, 1, 1] : Fin 3 → ℚ)) := by
  refine Subsemiring.closure_le.mpr ?_
  rintro x (rfl | rfl | rfl | rfl | rfl)
  · exact ⟨_, by norm_num, q_evalsTo _⟩
  · exact ⟨_, by norm_num, t_evalsTo _⟩
  · exact ⟨_, by norm_num, (t_evalsTo _).inv (by norm_num)⟩
  · exact ⟨_, by simp, a_evalsTo _⟩
  · exact ⟨_, by norm_num, ((evalsTo_one _).sub (q_evalsTo _)).inv (by norm_num)⟩

/-- The coefficients do not form a ring: `-1` is not one of them. -/
theorem neg_one_notMem : (-1 : FractionRing (MvPolynomial (Fin 3) ℚ)) ∉ coeffSemiring := by
  intro h
  obtain ⟨c, hc, hc'⟩ := coeffSemiring_le_nonneg h
  have h1 : c = -1 := hc'.unique (evalsTo_one _).neg
  rw [h1] at hc
  norm_num at hc

/-- Only `t` and `1 - q` are inverted: every coefficient has a value at each point `(q, t, a)` with
`q ≠ 1` and `t ≠ 0`. -/
theorem coeffSemiring_le_evaluable (x : Fin 3 → ℚ) (hq : x 0 ≠ 1) (ht : x 1 ≠ 0) :
    coeffSemiring ≤ (evaluable (MvPolynomial.eval x)).toSubsemiring := by
  refine Subsemiring.closure_le.mpr ?_
  rintro y (rfl | rfl | rfl | rfl | rfl)
  · exact ⟨_, q_evalsTo _⟩
  · exact ⟨_, t_evalsTo _⟩
  · exact ⟨_, (t_evalsTo _).inv ht⟩
  · exact ⟨_, a_evalsTo _⟩
  · exact ⟨_, ((evalsTo_one _).sub (q_evalsTo _)).inv (sub_ne_zero.2 hq.symm)⟩

/-- `q` is not inverted: `q⁻¹` is not a coefficient. -/
theorem inv_q_notMem : q⁻¹ ∉ coeffSemiring := by
  intro h
  obtain ⟨c, hc⟩ := coeffSemiring_le_evaluable ![0, 1, 0] (by simp) (by simp) h
  have h1 := (q_evalsTo (![0, 1, 0] : Fin 3 → ℚ)).mul hc
  rw [mul_inv_cancel₀ q_ne_zero] at h1
  have h2 := h1.unique (evalsTo_one _)
  norm_num at h2

/-- `a` is not inverted: `a⁻¹` is not a coefficient. -/
theorem inv_a_notMem : a⁻¹ ∉ coeffSemiring := by
  intro h
  obtain ⟨c, hc⟩ := coeffSemiring_le_evaluable ![0, 1, 0] (by simp) (by simp) h
  have h1 := (a_evalsTo (![0, 1, 0] : Fin 3 → ℚ)).mul hc
  rw [mul_inv_cancel₀ a_ne_zero] at h1
  have h2 := h1.unique (evalsTo_one _)
  simp at h2

/-- The coefficients are the polynomials in `q`, `t`, `t⁻¹`, `a` and `(1 - q)⁻¹` over the natural
numbers. -/
theorem mem_coeffSemiring_iff {x : FractionRing (MvPolynomial (Fin 3) ℚ)} :
    x ∈ coeffSemiring ↔
      ∃ P : MvPolynomial (Fin 5) ℕ, MvPolynomial.aeval ![q, t, t⁻¹, a, (1 - q)⁻¹] P = x := by
  constructor
  · refine fun hx => Subsemiring.closure_le (t := (MvPolynomial.aeval (R := ℕ)
      ![q, t, t⁻¹, a, (1 - q)⁻¹]).range.toSubsemiring) |>.2 ?_ hx
    rintro y (rfl | rfl | rfl | rfl | rfl)
    exacts [⟨X 0, by simp⟩, ⟨X 1, by simp⟩, ⟨X 2, by simp⟩, ⟨X 3, by simp⟩, ⟨X 4, by simp⟩]
  · rintro ⟨P, rfl⟩
    induction P using MvPolynomial.induction_on with
    | C n => simp
    | add P Q hP hQ => simpa using add_mem hP hQ
    | mul_X P i hP =>
      rw [map_mul, aeval_X]
      refine mul_mem hP (Subsemiring.subset_closure ?_)
      fin_cases i <;> simp

/-- `1 / 2` is not a coefficient: the coefficients are natural numbers at `(0, 1, 0)`. -/
theorem two_inv_notMem : (2⁻¹ : FractionRing (MvPolynomial (Fin 3) ℚ)) ∉ coeffSemiring := by
  have hval : ∀ x ∈ coeffSemiring,
      ∃ n : ℕ, EvalsTo (MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℚ)) x n := fun x hx => by
    induction hx using Subsemiring.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by simpa using q_evalsTo ![0, 1, 0]⟩
      · exact ⟨1, by simpa using t_evalsTo ![0, 1, 0]⟩
      · exact ⟨1, by simpa using (t_evalsTo ![0, 1, 0]).inv (by simp)⟩
      · exact ⟨0, by simpa using a_evalsTo ![0, 1, 0]⟩
      · exact ⟨1, by simpa using ((evalsTo_one _).sub (q_evalsTo ![0, 1, 0])).inv (by simp)⟩
    | zero => exact ⟨0, by simpa using evalsTo_zero _⟩
    | one => exact ⟨1, by simpa using evalsTo_one _⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨m, hm⟩, n, hn⟩ := hx, hy
      exact ⟨m + n, by simpa using hm.add hn⟩
    | mul x y _ _ hx hy =>
      obtain ⟨⟨m, hm⟩, n, hn⟩ := hx, hy
      exact ⟨m * n, by simpa using hm.mul hn⟩
  intro h
  obtain ⟨n, hn⟩ := hval _ h
  have h2 := (evalsTo_one (K := FractionRing (MvPolynomial (Fin 3) ℚ))
    (MvPolynomial.eval (![0, 1, 0] : Fin 3 → ℚ))).add (evalsTo_one _)
  rw [one_add_one_eq_two, one_add_one_eq_two] at h2
  have h3 := h2.mul hn
  rw [mul_inv_cancel₀ (h2.ne (evalsTo_zero _) two_ne_zero)] at h3
  have h4 := h3.unique (evalsTo_one _)
  norm_cast at h4
  omega

/-! ### Values of the family -/

/-- `p(∅, ∅) = 1`. -/
theorem poly_nil_nil : poly [] [] = 1 :=
  poly_nil

/-- Relation (1): `p(0ᵐ, ∅) = ((1 + a) / (1 - q))ᵐ`. -/
theorem poly_zeros_nil (m : ℕ) :
    poly (List.replicate m false) [] = ((1 + a) / (1 - q)) ^ m := by
  simp [poly_nil_right]

/-- Relation (1): `p(∅, 0ⁿ) = ((1 + a) / (1 - q))ⁿ`. -/
theorem poly_nil_zeros (n : ℕ) :
    poly [] (List.replicate n false) = ((1 + a) / (1 - q)) ^ n := by
  simp [poly_nil_left]

/-- `p(1, 1) = 1 + a`. -/
theorem poly_one_one : poly [true] [true] = 1 + a :=
  poly_singleton_true

/-- `p(11, 11) = (t + a)(1 + a)`. -/
theorem poly_oneone_oneone : poly [true, true] [true, true] = (t + a) * (1 + a) :=
  poly_pair_true

/-- The unknot `T(1, 1)`: `p(0, 0) = (1 + a) / (1 - q)`. -/
theorem poly_unknot : poly [false] [false] = (1 + a) / (1 - q) :=
  poly_singleton_false

/-- `p(01, 01) = (1 + a)² / (1 - q)`. -/
theorem poly_zeroone_zeroone : poly [false, true] [false, true] = (1 + a) ^ 2 / (1 - q) :=
  poly_false_true

/-- `p(10, 10) = t⁻¹ (t + a)(1 + a) + q t⁻¹ (1 + a)² / (1 - q)`. -/
theorem poly_onezero_onezero :
    poly [true, false] [true, false] =
      t⁻¹ * ((t + a) * (1 + a)) + q * t⁻¹ * ((1 + a) ^ 2 / (1 - q)) :=
  poly_true_false

/-- The Hopf link `T(2, 2)`: `p(00, 00) = t⁻¹ (1 + a)(q + t - q t + a) / (1 - q)²`, which is
`t⁻¹` times the series `f_00` of Elias and Hogancamp. -/
theorem poly_hopf :
    poly [false, false] [false, false] =
      t⁻¹ * ((1 + a) * (q + t - q * t + a)) / (1 - q) ^ 2 :=
  poly_pair_false

/-- `p(1, 10ᵏ) = 1 + a` for every `k`. -/
theorem poly_one_one_zeros (k : ℕ) : poly [true] (true :: List.replicate k false) = 1 + a :=
  poly_singleton_true_cons_replicate k

/-- The torus links `T(1, n)` are unknots: `p(0, 0ⁿ) = (1 + a) / (1 - q)` for `n ≥ 1`. -/
theorem poly_one_strand (n : ℕ) :
    poly [false] (List.replicate (n + 1) false) = (1 + a) / (1 - q) :=
  poly_singleton_false_replicate n

/-- `p(10, 100) = t⁻¹ (1 + a)(q + t + a)`. -/
theorem poly_onezero_onezerozero :
    poly [true, false] [true, false, false] = t⁻¹ * ((1 + a) * (q + t + a)) :=
  poly_true_false_true_false_false

/-- The trefoil `T(2, 3)`: `p(00, 000) = t⁻¹ (1 + a)(q + t + a) / (1 - q)`. -/
theorem poly_trefoil :
    poly [false, false] [false, false, false] = t⁻¹ * ((1 + a) * (q + t + a)) / (1 - q) :=
  poly_pair_false_triple_false

/-- Example 4.7 of the source: `p(1ˡ, 1ˡ) = (1 + a)(t + a) ⋯ (tˡ⁻¹ + a)`. -/
theorem poly_ones_ones (l : ℕ) :
    poly (List.replicate l true) (List.replicate l true) = ∏ i ∈ Finset.range l, (t ^ i + a) :=
  poly_replicate_true l

/-- Example 4.7 of the source, as it is printed: the series of the unknot coloured by the
`l`-th symmetric power, with the factor `1 / (1 - q t¹⁻ⁱ)` for `i = 1, …, l`. -/
theorem poly_ones_ones_coloured_unknot (l : ℕ) :
    (∏ i ∈ Finset.range l, (1 - q * t⁻¹ ^ i)⁻¹) *
        poly (List.replicate l true) (List.replicate l true) =
      ∏ i ∈ Finset.range l, (t ^ i + a) / (1 - q * t⁻¹ ^ i) := by
  rw [poly_replicate_true, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [div_eq_mul_inv, mul_comm]

/-- The family is symmetric: `p(v, w) = p(w, v)`. -/
theorem poly_symm (v w : List Bool) (h : v.count true = w.count true) : poly v w = poly w v :=
  poly_comm v w h

/-- Relation (3.8): `p(0ᵐ⁺¹, 0ⁿ⁺¹) = (1 - q)⁻¹ p(10ᵐ, 10ⁿ)`. -/
theorem poly_zeros_succ (m n : ℕ) :
    poly (List.replicate (m + 1) false) (List.replicate (n + 1) false) =
      (1 - q)⁻¹ * poly (true :: List.replicate m false) (true :: List.replicate n false) :=
  poly_replicate_succ m n

/-- The values of the family on pairs with equally many ones are coefficients. -/
theorem poly_mem (v w : List Bool) (h : v.count true = w.count true) :
    poly v w ∈ coeffSemiring :=
  poly_mem_coeffSemiring v w h

/-! ### Admissible assignments -/

/-- The family is an admissible assignment. -/
theorem poly_admissible : IsAdmissible fun v w _ => poly v w :=
  isAdmissible_poly

/-- The zero assignment is not admissible: it breaks relation (1) at the empty sequences. -/
theorem zero_not_admissible : ¬ IsAdmissible fun _ _ _ => 0 := by
  rintro ⟨-, h1, -⟩
  simpa using h1 0 rfl

/-- The constant assignment `1` is not admissible: it breaks relation (2), as `1 + a ≠ 1`. -/
theorem one_not_admissible : ¬ IsAdmissible fun _ _ _ => 1 := by
  rintro ⟨-, -, -, h2, -⟩
  have h := h2 [] [] rfl rfl
  simp at h
  exact a_ne_zero h

/-- Twice the family is not admissible: it breaks relation (1) at the empty sequences. -/
theorem two_mul_poly_not_admissible : ¬ IsAdmissible fun v w _ => 2 * poly v w := by
  rintro ⟨-, h1, -⟩
  have h := h1 0 rfl
  simp only [List.replicate_zero, poly_nil_nil, pow_zero] at h
  exact one_ne_zero (α := FractionRing (MvPolynomial (Fin 3) ℚ)) (by linear_combination h)

/-- An admissible assignment is the family. -/
theorem admissible_eq_poly
    (p : (v w : List Bool) → v.count true = w.count true → FractionRing (MvPolynomial (Fin 3) ℚ))
    (hp : IsAdmissible p) (v w : List Bool) (h : v.count true = w.count true) :
    p v w h = poly v w :=
  hp.eq_poly v w h

/-- An admissible assignment is symmetric. -/
theorem admissible_symm
    (p : (v w : List Bool) → v.count true = w.count true → FractionRing (MvPolynomial (Fin 3) ℚ))
    (hp : IsAdmissible p) (v w : List Bool) (h : v.count true = w.count true) :
    p v w h = p w v h.symm := by
  rw [hp.eq_poly, hp.eq_poly, poly_comm v w h]

/-- Relation (3.8) for an admissible assignment: `p(0ᵐ⁺¹, 0ⁿ⁺¹) = (1 - q)⁻¹ p(10ᵐ, 10ⁿ)`. -/
theorem admissible_zeros_succ
    (p : (v w : List Bool) → v.count true = w.count true → FractionRing (MvPolynomial (Fin 3) ℚ))
    (hp : IsAdmissible p) (m n : ℕ)
    (h : (List.replicate (m + 1) false).count true = (List.replicate (n + 1) false).count true)
    (h' : (true :: List.replicate m false).count true =
      (true :: List.replicate n false).count true) :
    p (List.replicate (m + 1) false) (List.replicate (n + 1) false) h =
      (1 - q)⁻¹ * p (true :: List.replicate m false) (true :: List.replicate n false) h' := by
  rw [hp.eq_poly, hp.eq_poly, poly_replicate_succ]

/-- An admissible assignment takes the value `(1 + a) / (1 - q)` on the unknot `T(1, 1)`. -/
theorem admissible_unknot
    (p : (v w : List Bool) → v.count true = w.count true → FractionRing (MvPolynomial (Fin 3) ℚ))
    (hp : IsAdmissible p) : p [false] [false] rfl = (1 + a) / (1 - q) := by
  rw [hp.eq_poly, poly_unknot]

/-- An admissible assignment takes the value `t⁻¹ (1 + a)(q + t - q t + a) / (1 - q)²` on the
Hopf link `T(2, 2)`. -/
theorem admissible_hopf
    (p : (v w : List Bool) → v.count true = w.count true → FractionRing (MvPolynomial (Fin 3) ℚ))
    (hp : IsAdmissible p) :
    p [false, false] [false, false] rfl = t⁻¹ * ((1 + a) * (q + t - q * t + a)) / (1 - q) ^ 2 := by
  rw [hp.eq_poly, poly_hopf]

/-- Example 4.7 of the source for an admissible assignment: `p(1ˡ, 1ˡ)` is the product of the
factors `tⁱ + a` for `i = 0, …, l - 1`. -/
theorem admissible_ones_ones
    (p : (v w : List Bool) → v.count true = w.count true → FractionRing (MvPolynomial (Fin 3) ℚ))
    (hp : IsAdmissible p) (l : ℕ) :
    p (List.replicate l true) (List.replicate l true) rfl =
      ∏ i ∈ Finset.range l, (t ^ i + a) := by
  rw [hp.eq_poly, poly_replicate_true]

/-- The values of an admissible assignment are coefficients. -/
theorem admissible_mem
    (p : (v w : List Bool) → v.count true = w.count true → FractionRing (MvPolynomial (Fin 3) ℚ))
    (hp : IsAdmissible p) (v w : List Bool) (h : v.count true = w.count true) :
    p v w h ∈ coeffSemiring :=
  hp.1 v w h

end HogancampMellit
