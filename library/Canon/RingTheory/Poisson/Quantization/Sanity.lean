/-
Tests for quantizations of a Poisson algebra.
-/
import Canon.RingTheory.Poisson.Quantization
import Canon.Lemmas.Poisson.Moyal
import Canon.Lemmas.Poisson.PlaneBracket
import Canon.Lemmas.Poisson.SmallQuantization

/-!
# Tests for `PoissonAlgebra.Quantization`

* In a quantization the commutator of two elements is `h c` for exactly one `c`, and the bracket
  of two elements of `A₀` is the reduction of the commutator of any two lifts divided by `h`;
  the result does not depend on the lifts.
* A quantization determines the Poisson bracket; a commutative one quantizes only the zero
  bracket.
* A quantization is a deformation quantization inducing the bracket, in the sense of
  `DeformationQuantization.InducesBracket`.
* Example: the algebra over `k⟦h⟧` with basis `1, X, Y` and `X Y = h X`, `Y X = 0`,
  `X² = 0`, `Y² = h Y` is a noncommutative quantization of the three-dimensional algebra
  `k ⊕ k x ⊕ k y` with `x² = x y = y² = 0` and `{x, y} = x`; the bracket that it quantizes has
  `{x, y} = x`, and no other multiple of `x`.
* Example: in characteristic zero the power series over `k[x, y]` with the Moyal–Weyl product are
  a quantization of the plane with `{x, y} = 1`.
* Example: the commutative algebra `A₀⟦h⟧` is a quantization of `A₀` with the zero bracket.
* Non-example: the commutative algebra of power series over `k ⊕ k x ⊕ k y` is not a
  quantization of the bracket `{x, y} = x`.
-/

namespace PoissonAlgebra

namespace QuantizationSanity

open PowerSeries

universe u v w

variable {k : Type u} {A₀ : Type v} [Field k] [CommRing A₀] [Algebra k A₀]
  {P : PoissonAlgebra k A₀} {A : Type w} [Ring A] [Algebra k⟦X⟧ A]

/-- A quantization has no `h`-torsion. -/
theorem eq_zero_of_smul_eq_zero (Q : P.Quantization A) {c : A} (h : (X : k⟦X⟧) • c = 0) :
    c = 0 := by
  obtain ⟨e⟩ := Q.topologicallyFree
  have h1 : (X : A₀⟦X⟧) * e c = X * 0 := by
    rw [mul_zero, ← map_X (algebraMap k A₀), ← algebraMap_apply'', ← Algebra.smul_def,
      ← map_smul, h, map_zero]
  exact e.map_eq_zero_iff.mp (X_mul_cancel h1)

/-- In a quantization the commutator of two elements is `h c` for exactly one `c`: the
commutator can be divided by `h`. -/
theorem existsUnique_commutator_eq_smul (Q : P.Quantization A) (a b : A) :
    ∃! c : A, a * b - b * a = (X : k⟦X⟧) • c := by
  have h0 : Q.reduction (a * b - b * a) = 0 := by
    rw [map_sub, map_mul, map_mul, mul_comm, sub_self]
  obtain ⟨c, hc⟩ := (Q.reduction_eq_zero_iff _).mp h0
  refine ⟨c, hc, fun c' hc' => ?_⟩
  have h1 : (X : k⟦X⟧) • (c' - c) = 0 := by rw [smul_sub, ← hc, ← hc', sub_self]
  exact sub_eq_zero.mp (eq_zero_of_smul_eq_zero Q h1)

/-- The bracket of a quantized Poisson algebra is computed in the quantization: any two elements
`x`, `y` of `A₀` have lifts `a`, `b` whose commutator is `h c` with `{x, y}` the reduction of
`c`. -/
theorem exists_lifts_bracket_eq (Q : P.Quantization A) (x y : A₀) :
    ∃ a b c : A, Q.reduction a = x ∧ Q.reduction b = y ∧
      a * b - b * a = (X : k⟦X⟧) • c ∧ P.bracket x y = Q.reduction c := by
  obtain ⟨a, rfl⟩ := Q.reduction_surjective x
  obtain ⟨b, rfl⟩ := Q.reduction_surjective y
  obtain ⟨c, hc, -⟩ := existsUnique_commutator_eq_smul Q a b
  exact ⟨a, b, c, rfl, rfl, hc, Q.inducesBracket a b c hc⟩

/-- The induced bracket does not depend on the lifts: if `a`, `a'` have the same reduction, and
`b`, `b'` too, then the commutators of `a`, `b` and of `a'`, `b'`, divided by `h`, have the same
reduction. -/
theorem reduction_eq_of_commutator (Q : P.Quantization A) {a a' b b' c c' : A}
    (ha : Q.reduction a = Q.reduction a') (hb : Q.reduction b = Q.reduction b')
    (h : a * b - b * a = (X : k⟦X⟧) • c) (h' : a' * b' - b' * a' = (X : k⟦X⟧) • c') :
    Q.reduction c = Q.reduction c' := by
  rw [← Q.inducesBracket a b c h, ← Q.inducesBracket a' b' c' h', ha, hb]

/-- A quantization determines the Poisson bracket: two Poisson structures on `A₀` that are
quantized by the same algebra with the same reduction are equal. -/
theorem eq_of_reduction_eq {P P' : PoissonAlgebra k A₀} (Q : P.Quantization A)
    (Q' : P'.Quantization A) (h : ∀ a, Q.reduction a = Q'.reduction a) : P = P' := by
  have hb : P.bracket = P'.bracket := by
    ext x y
    obtain ⟨a, b, c, rfl, rfl, hc, hxy⟩ := exists_lifts_bracket_eq Q x y
    rw [hxy, h a, h b, h c]
    exact (Q'.inducesBracket a b c hc).symm
  cases P
  cases P'
  simp only at hb
  subst hb
  rfl

/-- A commutative quantization only quantizes the zero bracket. -/
theorem bracket_eq_zero_of_mul_comm (Q : P.Quantization A) (hA : ∀ a b : A, a * b = b * a)
    (x y : A₀) : P.bracket x y = 0 := by
  obtain ⟨a, rfl⟩ := Q.reduction_surjective x
  obtain ⟨b, rfl⟩ := Q.reduction_surjective y
  have h := Q.inducesBracket a b 0 (by rw [hA a b, sub_self, smul_zero])
  rw [h, map_zero]

/-- A quantization of a Poisson algebra is the same as a deformation quantization of the
underlying commutative algebra that induces the bracket. -/
theorem nonempty_quantization_iff :
    Nonempty (P.Quantization A) ↔ ∃ Q : DeformationQuantization k A₀ A, Q.InducesBracket P :=
  ⟨fun ⟨Q⟩ => ⟨Q.toDeformationQuantization, Q.inducesBracket⟩, fun ⟨Q, hQ⟩ => ⟨⟨Q, hQ⟩⟩⟩

/-- Example: the noncommutative algebra over `k⟦h⟧` with basis `1, X, Y` and products
`X Y = h X`, `Y X = 0`, `X² = 0`, `Y² = h Y` is a quantization of the three-dimensional algebra
`k ⊕ k x ⊕ k y` with `{x, y} = x`, reduction taking constant coefficients. -/
theorem exists_quantization_small :
    ∃ Q : (SmallPoisson.bracket k 1).Quantization (SmallPoisson.Quantum k),
      ∀ p, Q.reduction p = SmallPoisson.reduction k p :=
  ⟨⟨SmallPoisson.quantization k, (SmallPoisson.inducesBracket_iff 1).mpr rfl⟩, fun _ => rfl⟩

/-- The quantization of the example is not commutative. -/
theorem exists_mul_ne_mul_small : ∃ a b : SmallPoisson.Quantum k, a * b ≠ b * a :=
  ⟨_, _, SmallPoisson.Quantum.mul_ne_mul⟩

/-- Value: a Poisson structure on `k ⊕ k x ⊕ k y` that the algebra of the example quantizes,
with its reduction, has `{x, y} = x`. -/
theorem bracket_x_y_of_quantization_small (P : PoissonAlgebra k (SmallPoisson.Classical k))
    (Q : P.Quantization (SmallPoisson.Quantum k))
    (hQ : ∀ p, Q.reduction p = SmallPoisson.reduction k p) :
    P.bracket (SmallPoisson.x k) (SmallPoisson.y k) = SmallPoisson.x k := by
  have h := Q.inducesBracket ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ ⟨0, 1, 0⟩
    ((SmallPoisson.commutator_eq_smul_iff _ _ _).mpr (by ext : 1 <;> simp))
  rwa [hQ, hQ, SmallPoisson.reduction_x, SmallPoisson.reduction_y] at h

/-- The algebra of the example, with its reduction, quantizes the bracket `{x, y} = s x` only
for `s = 1`. -/
theorem eq_one_of_quantization_small (s : k)
    (Q : (SmallPoisson.bracket k s).Quantization (SmallPoisson.Quantum k))
    (hQ : ∀ p, Q.reduction p = SmallPoisson.reduction k p) : s = 1 := by
  have h := bracket_x_y_of_quantization_small _ Q hQ
  rw [SmallPoisson.bracket_x_y] at h
  have h2 := congrArg (fun t : SmallPoisson.Classical k => t.snd.1) h
  simpa [SmallPoisson.x] using h2

open MvPolynomial (pderiv) in
/-- **The Moyal–Weyl product.** Example: over a field of characteristic zero the plane with the
bracket `{x, y} = 1` is quantized by the power series in `h` over `k[x, y]` in which the product of
two polynomials `f` and `g` is the sum over `i` and `j` of
`(h / 2) ^ (i + j) * (-1) ^ j / (i! * j!) * (∂x ^ i ∂y ^ j f) * (∂y ^ i ∂x ^ j g)`, reduction taking
the constant coefficient. -/
theorem exists_quantization_moyalWeyl [CharZero k] :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra k⟦X⟧ A)
      (e : (MvPolynomial (Fin 2) k)⟦X⟧ ≃ₗ[k⟦X⟧] A)
      (Q : (PoissonPlane.planeBracket (1 : MvPolynomial (Fin 2) k)).Quantization A),
      (∀ f, Q.reduction (e f) = constantCoeff f) ∧
      ∀ f g : MvPolynomial (Fin 2) k, e (C f) * e (C g) = e (PowerSeries.mk fun n =>
        ∑ p ∈ Finset.antidiagonal n, ((-1) ^ p.2 / (2 ^ n * p.1.factorial * p.2.factorial) : k) •
          ((pderiv 0)^[p.1] ((pderiv 1)^[p.2] f) * (pderiv 1)^[p.1] ((pderiv 0)^[p.2] g))) := by
  refine ⟨(StarProduct.moyalPlane k).Series (StarProduct.isUnital_moyalPlane k), _, _,
    LinearEquiv.refl _ _, ⟨_, StarProduct.inducesBracket_moyalPlane k⟩, fun _ => rfl, fun f g => ?_⟩
  have h : (StarProduct.moyalPlane k).mulHom (C f) (C g) = PowerSeries.mk fun n =>
      (StarProduct.moyalPlane k).coeff n f g :=
    PowerSeries.ext fun n => by rw [StarProduct.coeff_C_mulHom_C, coeff_mk]
  simp only [StarProduct.coeff_moyalPlane_apply] at h
  exact h

/-- Example: the commutative algebra `A₀⟦h⟧` is a quantization of `A₀` with the zero bracket,
reduction taking the constant coefficient. -/
theorem exists_quantization_zeroBracket (k : Type u) (A₀ : Type v) [Field k] [CommRing A₀]
    [Algebra k A₀] :
    ∃ Q : (PoissonPlane.zeroBracket k A₀).Quantization A₀⟦X⟧,
      ∀ a, Q.reduction a = constantCoeff a := by
  refine ⟨⟨DeformationQuantization.powerSeries k A₀, fun a b c h => ?_⟩, fun _ => rfl⟩
  have h1 : (X : k⟦X⟧) • c = (X : k⟦X⟧) • (0 : A₀⟦X⟧) := by
    rw [← h, mul_comm, sub_self, smul_zero]
  have hX (d : A₀⟦X⟧) : (X : k⟦X⟧) • d = X * d := by
    rw [Algebra.smul_def, algebraMap_apply'', map_X]
  rw [hX, hX] at h1
  rw [X_mul_cancel h1, map_zero]
  rfl

/-- Non-example: the commutative algebra of power series over `k ⊕ k x ⊕ k y` is not a
quantization of the bracket `{x, y} = x`. -/
theorem isEmpty_quantization_powerSeries_small :
    IsEmpty ((SmallPoisson.bracket k 1).Quantization (SmallPoisson.Classical k)⟦X⟧) := by
  refine ⟨fun Q => ?_⟩
  have h := bracket_eq_zero_of_mul_comm Q mul_comm (SmallPoisson.x k) (SmallPoisson.y k)
  rw [SmallPoisson.bracket_x_y, one_smul] at h
  exact SmallPoisson.x_ne_zero k h

end QuantizationSanity

end PoissonAlgebra
