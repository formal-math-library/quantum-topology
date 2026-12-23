/-
Tests for the initial toric frame.
-/
import Canon.Published3.Cluster.InitialToricFrame
import Canon.Cluster.ToricFrame
import Canon.Lemmas.LaurentPolynomial.Units

/-!
# Tests for `Published3.initialToricFrame`

* The monomials form a toric frame, and every toric frame in this skew field is obtained from it by
  an automorphism and a change of basis of the lattice.
* They multiply by the rule of the quantum torus; the variables quasi-commute with the exponents
  given by the matrix.
* They form a basis of the quantum torus, whose fractions fill the skew field.
* Example: for the matrix with the rows `(0, 1)` and `(-1, 0)` the two variables `X₀`, `X₁` satisfy
  `X₀ X₁ = q X₁ X₀`, and they do not commute.
-/

namespace Published3
namespace InitialToricFrameSanity

open Skein Matrix

variable {R : Type*} [CommRing R] [IsDomain R] (v : Rˣ) {ι : Type*} [Fintype ι] (Λ : Matrix ι ι ℤ)

/-- Property: the toric frames with values in the skew field of fractions of the quantum torus of
`Λ` are the initial one, changed by an automorphism of the field and an isomorphism of lattices. -/
theorem isToricFrame_iff {κ : Type*}
    (M : (κ → ℤ) → QuantumTorus.FractionField R v (Cluster.quiverForm Λ)) :
    Cluster.IsToricFrame v (Cluster.quiverForm Λ) M ↔
      ∃ (φ : QuantumTorus.FractionField R v (Cluster.quiverForm Λ) ≃ₐ[R]
          QuantumTorus.FractionField R v (Cluster.quiverForm Λ)) (η : (κ → ℤ) ≃+ (ι → ℤ)),
        ∀ c, M c = φ (initialToricFrame v Λ (η c)) :=
  Iff.rfl

/-- Property: the monomials multiply by the rule of the quantum torus of `Λ`. -/
theorem mul_eq (a b : ι → ℤ) : initialToricFrame v Λ a * initialToricFrame v Λ b =
    (v ^ (a ⬝ᵥ Λ *ᵥ b)) • initialToricFrame v Λ (a + b) :=
  Cluster.TorusModel.monomial_mul v Λ a b

/-- Property: the variables `X i`, the monomials of the unit vectors, quasi-commute:
`X i * X j = q ^ (Λ i j) • (X j * X i)` for a skew-symmetric matrix and `v = q ^ (1 / 2)`. -/
theorem single_mul_single [DecidableEq ι] (hΛ : ∀ i j, Λ i j = -Λ j i) (i j : ι) :
    initialToricFrame v Λ (Pi.single i 1) * initialToricFrame v Λ (Pi.single j 1) =
      ((v ^ 2) ^ Λ i j) •
        (initialToricFrame v Λ (Pi.single j 1) * initialToricFrame v Λ (Pi.single i 1)) := by
  rw [mul_eq, mul_eq, smul_smul, add_comm (Pi.single j 1)]
  congr 1
  rw [← zpow_natCast v 2, ← zpow_mul, ← zpow_add]
  congr 1
  simp [hΛ j i]
  ring

/-- Property: the monomials are linearly independent, and their fractions fill the skew field. -/
theorem linearIndependent_and_exists_fraction : LinearIndependent R (initialToricFrame v Λ) ∧
    ∀ x, ∃ a ∈ Submodule.span R (Set.range (initialToricFrame v Λ)),
      ∃ b ∈ Submodule.span R (Set.range (initialToricFrame v Λ)), a ≠ 0 ∧ x = a⁻¹ * b :=
  ⟨Cluster.TorusModel.linearIndependent_monomial v Λ, Cluster.TorusModel.exists_fraction v Λ⟩

/-- Example: the quantum plane over `ℚ` at `q = 4`, with `v = 2`.  For the matrix with the rows
`(0, 1)` and `(-1, 0)` the two variables satisfy `X₀ X₁ = 4 X₁ X₀`. -/
theorem quantumPlane :
    initialToricFrame (Units.mk0 (2 : ℚ) two_ne_zero) !![0, 1; -1, 0] ![1, 0] *
        initialToricFrame (Units.mk0 (2 : ℚ) two_ne_zero) !![0, 1; -1, 0] ![0, 1] =
      (4 : ℚ) • (initialToricFrame (Units.mk0 (2 : ℚ) two_ne_zero) !![0, 1; -1, 0] ![0, 1] *
        initialToricFrame (Units.mk0 (2 : ℚ) two_ne_zero) !![0, 1; -1, 0] ![1, 0]) := by
  rw [mul_eq, mul_eq, show ![0, 1] + ![1, 0] = ![1, 0] + ![(0 : ℤ), 1] from add_comm _ _,
    show ![(1 : ℤ), 0] ⬝ᵥ !![0, 1; -1, 0] *ᵥ ![0, 1] = 1 by decide,
    show ![(0 : ℤ), 1] ⬝ᵥ !![0, 1; -1, 0] *ᵥ ![1, 0] = -1 by decide, Units.smul_def,
    Units.smul_def, smul_smul]
  congr 1
  norm_num

/-- Non-example: the two variables of the quantum plane at `q = 4` do not commute. -/
theorem quantumPlane_not_commute :
    ¬ Commute (initialToricFrame (Units.mk0 (2 : ℚ) two_ne_zero) !![0, 1; -1, 0] ![1, 0])
      (initialToricFrame (Units.mk0 (2 : ℚ) two_ne_zero) !![0, 1; -1, 0] ![0, 1]) := by
  intro h
  have h1 := quantumPlane.symm.trans h.eq
  have h2 : ((4 : ℚ) - 1) • (initialToricFrame (Units.mk0 (2 : ℚ) two_ne_zero)
      !![0, 1; -1, 0] ![0, 1] * initialToricFrame (Units.mk0 (2 : ℚ) two_ne_zero)
        !![0, 1; -1, 0] ![1, 0]) = 0 := by rw [sub_smul, h1, one_smul, sub_self]
  have h3 (c : Fin 2 → ℤ) :=
    (linearIndependent_and_exists_fraction (Units.mk0 (2 : ℚ) two_ne_zero)
      !![0, 1; -1, 0]).1.ne_zero c
  simp [h3] at h2
  norm_num at h2

end InitialToricFrameSanity
end Published3
