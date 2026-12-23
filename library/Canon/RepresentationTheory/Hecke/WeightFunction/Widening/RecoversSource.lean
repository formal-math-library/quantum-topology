import Canon.RepresentationTheory.Hecke.WeightFunction.Sanity

noncomputable section
open LaurentPolynomial
namespace CoxeterSystem
section TwoParameter
variable {n : ℕ} {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.B n) W)

/-- Under the source's hypothesis `a, b > 0` the two-parameter weight function takes its values in
`ℕ`, as the source's `L : W_n → ℕ` does: it is `≥ 0` everywhere
and vanishes only at `1`. It assumes `0 < a`, `0 < b`, as the source does; the source's further
assumption that `W_n, L` satisfies §18.1 (bounded, P1–P15) is not
stated here: it bears on the results that use `L`, not on the values of `L`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.11, p. 108.
Catalogue: rt-con-two-parameter-weight-function-l-wn-sanity-4. -/
theorem twoParameterWeight_nonneg_eq_zero_iff {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (w : W) :
    0 ≤ cs.twoParameterWeight a b w ∧ (cs.twoParameterWeight a b w = 0 ↔ w = 1) := by
  have hspec := (cs.exists_isReduced w).choose_spec
  unfold twoParameterWeight
  generalize (cs.exists_isReduced w).choose = ω at hspec ⊢
  obtain ⟨hred, hprod⟩ := hspec
  have h1 : cs.length (cs.wordProd ω) = ω.length := hred
  have hpos : ∀ x ∈ ω.map (fun i : Fin n ↦ if (i : ℕ) + 1 = n then b else a), 0 < x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    split_ifs
    · exact hb
    · exact ha
  rcases ω with _ | ⟨i, t⟩
  · rw [hprod]
    simp
  · have hs := List.sum_pos _ hpos (by simp)
    have hw : w ≠ 1 := by
      intro hw1
      rw [← hprod, hw1, cs.length_one] at h1
      simp at h1
    exact ⟨hs.le, fun h ↦ absurd h hs.ne', fun h ↦ absurd h hw⟩

/-- Outside the source's `a > 0`: in type `B_2` at `a = −1`, `b = 1` the Lean value at `s_1` is
`−1 < 0`, which is not a value of any map `W → ℕ`; the source defines no `L` for such `a`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.11, p. 108.
Catalogue: rt-con-two-parameter-weight-function-l-wn-sanity-5. -/
theorem twoParameterWeight_neg_simple {V : Type*} [Group V]
    (cs' : CoxeterSystem (CoxeterMatrix.B 2) V) :
    cs'.twoParameterWeight (-1) 1 (cs'.simple 0) = -1 := by
  rw [cs'.twoParameterWeight_simple]
  decide

end TwoParameter
end CoxeterSystem
end

noncomputable section
open LaurentPolynomial
namespace MvPolynomial

/-- On the source's regime, the integer of the printed formula: for `n = 3`,
`w = w_0 = s_1 s_2 s_1 = s_2 s_1 s_2`
(`ℓ(w) = 3 = a + b`, `a = 2`, `b = 1`), `κ = ∂_{w_0}(x_1^2 x_3) = −1`, the same through both
reduced expressions of `w_0` (`∂_1 ∂_2 ∂_1(x_1^2 x_3)`: `(x_1 + x_2) x_3`, then `−x_1`, then `−1`);
with `x_2` in place of `x_n = x_3`, or with `x_{i+1} − x_i` as denominator, the value is `+1` (not proved here).
See more: Williamson, *Schubert calculus and torsion explosion*, §1.1, unnumbered displayed
formula, p. 3.
Catalogue: rt-con-integer-built-iterated-divided-difference-operators-sanity-6. -/
theorem dividedDifferenceKappa_longest :
    dividedDifferenceKappa [([(0 : Fin 2), 1, 0], 2, 1)] = -1 ∧
      dividedDifferenceKappa [([(1 : Fin 2), 0, 1], 2, 1)] = -1 := by
  have hl : (Fin.last 2 : Fin 3) = 2 := rfl
  constructor
  · simp only [dividedDifferenceKappa, List.foldl_cons, List.foldl_nil, List.foldr_cons,
      List.foldr_nil, pow_one, mul_one, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.castSucc_one, hl]
    rw [dividedDifference_eq_of_mul_eq (i := (0 : Fin 3)) (j := 1) _ (f := X 0 ^ 2 * X 2)
        (g := (X 0 + X 1) * X 2) (by simp [Equiv.swap_apply_def]; ring),
      dividedDifference_eq_of_mul_eq (i := (1 : Fin 3)) (j := 2) _ (f := (X 0 + X 1) * X 2)
        (g := -X 0) (by simp [Equiv.swap_apply_def]; ring),
      dividedDifference_eq_of_mul_eq (i := (0 : Fin 3)) (j := 1) _ (f := -X 0)
        (g := -1) (by simp; ring)]
    simp
  · simp only [dividedDifferenceKappa, List.foldl_cons, List.foldl_nil, List.foldr_cons,
      List.foldr_nil, pow_one, mul_one, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.castSucc_one, hl]
    rw [dividedDifference_eq_of_mul_eq (i := (1 : Fin 3)) (j := 2) _ (f := X 0 ^ 2 * X 2)
        (g := -X 0 ^ 2) (by simp [Equiv.swap_apply_def]; ring),
      dividedDifference_eq_of_mul_eq (i := (0 : Fin 3)) (j := 1) _ (f := -X 0 ^ 2)
        (g := -(X 0 + X 1)) (by simp; ring),
      dividedDifference_eq_of_mul_eq (i := (1 : Fin 3)) (j := 2) _ (f := -(X 0 + X 1))
        (g := -1) (by simp [Equiv.swap_apply_def]; ring)]
    simp

/-- Outside the source's regime the value is the fallback: for `n = 2` and the datum `(e, 1, 0)`
(`Σ ℓ(w_i) = 0 ≠ 1 = a + b`) the iterated expression is `x_1`, which is not an integer, and
`dividedDifferenceKappa` returns its constant coefficient `0`; the source assumes the degree
condition and defines no integer `κ` there.
See more: Williamson, *Schubert calculus and torsion explosion*, §1.1, unnumbered displayed
formula, p. 3.
Catalogue: rt-con-integer-built-iterated-divided-difference-operators-sanity-7. -/
theorem dividedDifferenceKappa_off_regime :
    dividedDifferenceKappa ([([], 1, 0)] : List (List (Fin 1) × ℕ × ℕ)) = 0 ∧
      ∀ z : ℤ, (X 0 : MvPolynomial (Fin 2) ℤ) ≠ C z := by
  refine ⟨by simp [dividedDifferenceKappa], fun z h ↦ ?_⟩
  have h' := congrArg (coeff (Finsupp.single 0 1)) h
  rw [coeff_X, coeff_C, if_pos rfl, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero).symm] at h'
  exact one_ne_zero h'

/-- Wider input: the `w_i` are passed as words, and on a word that is not reduced the Lean
operator is that of the word, not of its product: for `n = 2`, the word `s_1 s_1` (product `e`,
`ℓ(e) = 0 = a + b`) gives `∂_1 ∂_1 (1) = 0`, whereas `∂_e(1) = 1`. The source takes `w_i ∈ S_n`
through reduced expressions only; there the two agree.
See more: Williamson, *Schubert calculus and torsion explosion*, §1.1, unnumbered displayed
formula, p. 3.
Catalogue: rt-con-integer-built-iterated-divided-difference-operators-sanity-8. -/
theorem dividedDifferenceKappa_nonreduced :
    dividedDifferenceKappa ([([0, 0], 0, 0)] : List (List (Fin 1) × ℕ × ℕ)) = 0 ∧
      dividedDifferenceKappa ([([], 0, 0)] : List (List (Fin 1) × ℕ × ℕ)) = 1 := by
  refine ⟨?_, by simp [dividedDifferenceKappa]⟩
  simp only [dividedDifferenceKappa, List.foldl_cons, List.foldl_nil, List.foldr_cons,
    List.foldr_nil, pow_zero, mul_one, Fin.castSucc_zero, Fin.succ_zero_eq_one]
  rw [dividedDifference_one, map_zero, coeff_zero]

end MvPolynomial
end
