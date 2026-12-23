/-
The arrow polynomial at `K_i = 1` is the bracket: proof.
-/
import Canon.Virtual.ArrowPolynomial.Statements

/-!
# Specialisation of the arrow polynomial

Every loop value becomes `1` at `K_i = 1`, so in each state only the power of `A` and the power of
`d` by the number of loops remain.
-/

open LaurentPolynomial

namespace Virtual.OrientedDiagram

/-- At `K_i = 1` the value of every state is `1`. -/
theorem eval_one_stateValue (X : OrientedDiagram) (s : X.State) :
    MvPolynomial.eval (fun _ : ℕ+ => (1 : ℤ[T;T⁻¹])) (X.stateValue s) = 1 := by
  rw [stateValue, map_prod]
  refine Finset.prod_eq_one fun d _ => ?_
  unfold loopValue
  split_ifs
  · exact MvPolynomial.eval_X _
  · exact map_one _

/-- At `K_i = 1` for all `i` the arrow polynomial becomes the bracket of the virtual diagram, for
the unnormalised and for the normalised polynomials.

Route: elementary, as the source's remark after the definition, which cites no result; invariance
is not used, and a state is compared term by term
(`Virtual.OrientedDiagram.eval_one_stateValue`). -/
theorem eval_one_arrowPolynomial_proved (X : OrientedDiagram) :
    MvPolynomial.eval (fun _ : ℕ+ => (1 : ℤ[T;T⁻¹])) X.arrowBracket = X.bracket ∧
      MvPolynomial.eval (fun _ : ℕ+ => (1 : ℤ[T;T⁻¹])) X.arrowPolynomial = X.normalizedBracket := by
  have h : MvPolynomial.eval (fun _ : ℕ+ => (1 : ℤ[T;T⁻¹])) X.arrowBracket = X.bracket :=
      by
    rw [arrowBracket, LinkDiagram.bracket, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, MvPolynomial.eval_C, eval_one_stateValue, mul_one]
  refine ⟨h, ?_⟩
  rw [arrowPolynomial, normalizedBracket, map_mul, MvPolynomial.eval_C, h]

end Virtual.OrientedDiagram
