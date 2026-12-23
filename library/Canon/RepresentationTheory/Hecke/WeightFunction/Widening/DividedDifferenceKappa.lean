import Canon.RepresentationTheory.Hecke.WeightFunction

noncomputable section

namespace DividedDifferenceKappaWidening

open MvPolynomial

/-- The swap `(k, k+1)` of `Fin (m + 1)`, `k : Fin m` (letter `k` is `s_{k+1}`), as
`dividedDifferenceKappa`
reads its letters.

See more: Williamson, *Schubert calculus and torsion explosion*, §1.1, p. 3.
Catalogue: rt-con-integer-built-iterated-divided-difference-operators. -/
def simpleTransposition {m : ℕ} (k : Fin m) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.swap k.castSucc k.succ

/-- `∂_{ij}(1) = 0` in `ℤ[x]` for `i ≠ j`: `(x_i − x_j) ∂_{ij}(1) = 1 − 1 = 0`.

See more: Williamson, *Schubert calculus and torsion explosion*, §1.1, p. 3.
Catalogue: rt-con-integer-built-iterated-divided-difference-operators. -/
theorem dividedDifference_one {σ : Type*} [DecidableEq σ] {i j : σ} (hij : i ≠ j) :
    dividedDifference i j hij (1 : MvPolynomial σ ℤ) = 0 := by
  have hs : (1 : MvPolynomial σ ℤ) - rename (Equiv.swap i j) 1 =
      (X i - X j) * dividedDifference i j hij 1 :=
    Classical.choose_spec (p := fun g ↦ (1 : MvPolynomial σ ℤ) - rename (Equiv.swap i j) 1 =
      (X i - X j) * g) _
  have hne : (X i - X j : MvPolynomial σ ℤ) ≠ 0 :=
    fun h ↦ hij (X_injective (sub_eq_zero.mp h))
  rw [map_one, sub_self] at hs
  exact (mul_eq_zero.mp hs.symm).resolve_left hne

/-- The expression `s_1 s_1` of `S_2` is not reduced: some word with the same product (the empty
word) has fewer than its two letters.
See more: Williamson, *Schubert calculus and torsion explosion*, §1.1, p. 3.
Catalogue: rt-con-integer-built-iterated-divided-difference-operators. -/
theorem not_reduced_zero_zero :
    ¬ ∀ ω : List (Fin 1), (ω.map simpleTransposition).prod =
      (([0, 0] : List (Fin 1)).map simpleTransposition).prod → 2 ≤ ω.length := by
  intro h
  have h0 := h [] (by simp [simpleTransposition])
  simp at h0

/-- The widening: at the non-reduced expression `s_1 s_1` (`n = 2`, `a = b = 0`) the declaration
gives `0` (as `∂_1 ∂_1 (1) = 0`); the print, at `w = s_1 s_1 = e`, gives `∂_e(1) = 1`.
See more: Williamson, *Schubert calculus and torsion explosion*, §1.1, p. 3.
Catalogue: rt-con-integer-built-iterated-divided-difference-operators. -/
theorem dividedDifferenceKappa_zero_zero :
    dividedDifferenceKappa [(([0, 0] : List (Fin 1)), 0, 0)] = 0 := by
  simp only [dividedDifferenceKappa, List.foldl_cons, List.foldl_nil, List.foldr_cons,
    List.foldr_nil, pow_zero, mul_one, dividedDifference_one, map_zero, coeff_zero]

/-- The print's case given back: at the reduced (empty) expression of the same `w = e`,
`a = b = 0`, the declaration gives `∂_e(1) = 1`, and `s_1 s_1 = e` in `S_2`.
See more: Williamson, *Schubert calculus and torsion explosion*, §1.1, p. 3.
Catalogue: rt-con-integer-built-iterated-divided-difference-operators. -/
theorem dividedDifferenceKappa_nil_zero_zero :
    dividedDifferenceKappa [(([] : List (Fin 1)), 0, 0)] = 1 ∧
      (([0, 0] : List (Fin 1)).map simpleTransposition).prod = 1 := by
  refine ⟨?_, by simp [simpleTransposition]⟩
  simp [dividedDifferenceKappa]

end DividedDifferenceKappaWidening
