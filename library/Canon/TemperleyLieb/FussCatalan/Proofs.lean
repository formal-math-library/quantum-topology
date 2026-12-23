/-
Proof of the generic dimension of the Fuss–Catalan box spaces.
-/
import Canon.Lemmas.LinearAlgebra.DominantDiagonalPolynomial
import Canon.Lemmas.TemperleyLieb.FussCatalan.BoundaryWord
import Canon.Lemmas.TemperleyLieb.FussCatalan.GramExponent
import Canon.TemperleyLieb.FussCatalan.Statements

/-!
# Proof: the generic dimension of the Fuss–Catalan box spaces

The diagrams are counted by their boundary words.  A Gram entry is a monomial whose degree in
each loop value is at most `n`, with equality in both only on the diagonal, so the determinant is
not zero, and where it does not vanish the form has no radical.
-/

open TemperleyLiebB

namespace TemperleyLiebB.FussCatalan

/-- The generic dimension of the Fuss–Catalan box spaces.

Route: as in the source, which refers to Bisch and Jones, the diagrams are counted:
`TemperleyLiebB.FussCatalan.natCard_colouredDiagram_two`, with the recursion for the partner of the
first point of the boundary. Departure: the structure of the algebras for generic loop values, which
Bisch and Jones obtain by the middle pattern analysis, is not used to see that the form has no
radical. Instead a Gram entry is a monomial of degree at most `n` in each loop value
(`TemperleyLiebB.FussCatalan.gramExponent_le`), with equality in both on the diagonal
(`TemperleyLiebB.FussCatalan.gramExponent_self`) and nowhere else
(`TemperleyLiebB.FussCatalan.eq_of_forall_gramExponent_eq`), so the determinant is not zero
(`Matrix.det_monomial_ne_zero_of_degree_lt`). -/
theorem natCard_and_det_gram_ne_zero_proved (n : ℕ) :
    Nat.card (AdmissibleDiagram 2 n) * (2 * n + 1) = (3 * n).choose n ∧
      (gram ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ), MvPolynomial.X 1] n).det ≠ 0 ∧
      ∀ a b : ℂ,
        MvPolynomial.eval ![a, b]
            (gram ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ), MvPolynomial.X 1] n).det ≠ 0 →
          Module.finrank ℂ ((AdmissibleDiagram 2 n → ℂ) ⧸
              LinearMap.ker (gram ![a, b] n).toLin') * (2 * n + 1) = (3 * n).choose n := by
  have hcard : Nat.card (AdmissibleDiagram 2 n) * (2 * n + 1) = (3 * n).choose n := by
    rw [Nat.mul_comm]
    exact natCard_colouredDiagram_two n
  refine ⟨hcard, ?_, fun a b hab => ?_⟩
  · have hentry : gram ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ), MvPolynomial.X 1] n =
        Matrix.of fun x y : AdmissibleDiagram 2 n =>
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ gramExponent 0 x y *
            MvPolynomial.X 1 ^ gramExponent 1 x y := by
      ext x y : 1
      exact gram_apply _ x y
    rw [hentry]
    refine Matrix.det_monomial_ne_zero_of_degree_lt _ _ (n + n) (fun x => ?_) fun x y hxy => ?_
    · exact congrArg₂ (· + ·) (gramExponent_self 0 x) (gramExponent_self 1 x)
    · have h0 := gramExponent_le 0 x y
      have h1 := gramExponent_le 1 x y
      refine lt_of_le_of_ne (add_le_add h0 h1) fun he => hxy ?_
      exact eq_of_forall_gramExponent_eq fun i => by fin_cases i <;> simp <;> omega
  · have heval : (MvPolynomial.eval ![a, b]).mapMatrix
        (gram ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ), MvPolynomial.X 1] n) =
          gram ![a, b] n := by
      ext x y
      refine (congrArg (MvPolynomial.eval ![a, b]) (gram_apply _ x y)).trans
        (Eq.trans ?_ (gram_apply _ x y).symm)
      simp
    rw [RingHom.map_det, heval] at hab
    have hker : LinearMap.ker (gram ![a, b] n).toLin' = ⊥ :=
      LinearMap.ker_eq_bot'.2 fun v hv => Matrix.eq_zero_of_mulVec_eq_zero hab hv
    rw [(Submodule.quotEquivOfEqBot _ hker).finrank_eq, Module.finrank_pi,
      ← Nat.card_eq_fintype_card]
    exact hcard

end TemperleyLiebB.FussCatalan
