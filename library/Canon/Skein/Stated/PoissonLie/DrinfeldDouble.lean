/-
The Drinfeld double of SL₂ as a Poisson-Lie group.
-/
import Canon.Lemmas.ComplementaryLemmas.DrinfeldDouble.Jacobi
import Canon.Skein.Stated.PoissonLie

/-!
# The Drinfeld double of `SL₂`

The Poisson-Lie group `D(SL₂) = X(D₁)` on `SL₂ × SL₂`: all pairs of the two matrices of coordinates
get their bracket from the classical r-matrix `r₊` by a commutator. This bracket vanishes at the
identity, and the sum of the diagonal entries of `N(1)⁻¹ N(0)` commutes with every function, so it
is nowhere symplectic. The Poisson structure on `SL₂ × SL₂` that is symplectic at almost every point
is the Heisenberg double `Matrix.SpecialLinearGroup.heisenbergDoublePoissonAlgebra`.

## Main definitions

* `ComplementaryLemmas.drinfeldDoubleBracket`: the bracket on the functions of two matrices.
* `ComplementaryLemmas.drinfeldDoublePoissonAlgebra`: the Poisson algebra of functions on `SL₂ × SL₂`.
-/

noncomputable section

open MvPolynomial Matrix.SpecialLinearGroup LieAlgebra.SpecialLinear

namespace ComplementaryLemmas

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- The bracket of the Drinfeld double on the functions of two matrices `N(0)` and `N(1)`:
`{N(a) ⊗ N(b)} = r₊ (N(a) ⊗ N(b)) − (N(a) ⊗ N(b)) r₊` for `(a, b) = (0, 0), (1, 1), (0, 1)`. -/
def drinfeldDoubleBracket : MvPolynomial (Fin 2 × Fin 2 × Fin 2) R →ₗ[R]
    MvPolynomial (Fin 2 × Fin 2 × Fin 2) R →ₗ[R] MvPolynomial (Fin 2 × Fin 2 × Fin 2) R :=
  bivectorBracket (sklyaninBivector (Fin 2) R (tensorToMatrix R (classicalRPlus R)))

namespace DrinfeldDouble

/-- The bracket of two coordinates with the first matrix not after the second. -/
theorem bracket_X_X {a b : Fin 2} (h : a ≤ b) (i j k l : Fin 2) :
    drinfeldDoubleBracket R (X (a, i, j)) (X (b, k, l)) =
      (if i = k then (if j = l then 0 else X (a, i, j) * X (b, k, l))
        else (if j = l then -(X (a, i, j) * X (b, k, l)) else 0)) +
        (if i = 1 ∧ k = 0 then 2 * (X (a, 0, j) * X (b, 1, l)) else 0) -
        (if j = 0 ∧ l = 1 then 2 * (X (a, i, 1) * X (b, k, 0)) else 0) := by
  rw [drinfeldDoubleBracket, bivectorBracket_X_X, Aux.sklyaninBivector_classicalRPlus, if_pos h]

/-- The bracket is antisymmetric. -/
theorem bracket_swap (f g : MvPolynomial (Fin 2 × Fin 2 × Fin 2) R) :
    drinfeldDoubleBracket R g f = -drinfeldDoubleBracket R f g :=
  bivectorBracket_swap (Aux.sklyaninBivector_swap R) f g

/-- The bracket as a biadditive map, for `ComplementaryLemmas.DrinfeldDouble.cyclic_sum`. -/
theorem exists_biadditive : ∃ B : MvPolynomial (Fin 2 × Fin 2 × Fin 2) R →+
      MvPolynomial (Fin 2 × Fin 2 × Fin 2) R →+ MvPolynomial (Fin 2 × Fin 2 × Fin 2) R,
    ∀ f g, B f g = drinfeldDoubleBracket R f g :=
  ⟨LinearMap.toAddMonoidHom'.comp (drinfeldDoubleBracket R).toAddMonoidHom, fun _ _ => rfl⟩

/-- The Jacobi identity for `ComplementaryLemmas.drinfeldDoubleBracket`. -/
theorem bracket_jacobi (f g k : MvPolynomial (Fin 2 × Fin 2 × Fin 2) R) :
    drinfeldDoubleBracket R f (drinfeldDoubleBracket R g k) =
      drinfeldDoubleBracket R (drinfeldDoubleBracket R f g) k +
        drinfeldDoubleBracket R g (drinfeldDoubleBracket R f k) := by
  refine bivectorBracket_jacobi (Aux.sklyaninBivector_swap R)
    (fun x => 4 * x.1.val + 2 * x.2.1.val + x.2.2.val) ?_ (fun x y z _ _ => ?_) f g k
  · rintro ⟨a, i, j⟩ ⟨b, k, l⟩ h
    have := a.isLt; have := i.isLt; have := j.isLt; have := b.isLt; have := k.isLt
    have := l.isLt
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
  · obtain ⟨B, hB⟩ := exists_biadditive R
    have h := cyclic_sum (B := B) (x := fun a i j => X (a, i, j))
      (fun f g h => by simp only [hB, drinfeldDoubleBracket, bivectorBracket_mul_right])
      (fun a i j k l => by rw [hB, bracket_X_X R le_rfl])
      (fun i j k l => by rw [hB, bracket_X_X R (Fin.zero_le 1)])
      (fun i j k l => by rw [hB, hB, bracket_swap])
      x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2 z.1 z.2.1 z.2.2
    simp only [hB] at h
    exact h

end DrinfeldDouble

/-- The Drinfeld double of `SL₂` as a Poisson algebra: the functions on `SL₂ × SL₂` with the bracket
induced by `ComplementaryLemmas.drinfeldDoubleBracket`, for which both determinants are Casimirs. -/
def drinfeldDoublePoissonAlgebra : PoissonAlgebra R (CoordinateRing (Fin 2) R) where
  bracket := Ideal.Quotient.liftBiderivation (drinfeldDoubleBracket R)
    (Set.range fun a => (coordMatrix (Fin 2) R a).det - 1)
    (bivectorBracket_mul_left _) (bivectorBracket_mul_right _)
    (by rintro _ ⟨a, rfl⟩; exact bivectorBracket_eq_zero_of_X_right fun y =>
      (Aux.bivectorBracket_sklyaninBivector_det_sub_one R a y).1)
    (by rintro _ ⟨a, rfl⟩; exact bivectorBracket_eq_zero_of_X_left fun y =>
      (Aux.bivectorBracket_sklyaninBivector_det_sub_one R a y).2)
  bracket_self := Ideal.Quotient.liftBiderivation_self _ _ _ _ _ _
    (bivectorBracket_self (Aux.sklyaninBivector_swap R))
  jacobi := Ideal.Quotient.liftBiderivation_jacobi _ _ _ _ _ _ (DrinfeldDouble.bracket_jacobi R)
  leibniz := Ideal.Quotient.liftBiderivation_leibniz _ _ _ _ _ _

end ComplementaryLemmas
