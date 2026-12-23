/-
Tests for the Gaussian evaluation.
-/
import Canon.Lemmas.FurtherNotions.FusionRing.NormTwo
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Published3.RootSystem.GaussianEvaluation

/-!
# Tests for the Gaussian evaluation

* For `q = v ^ 2` the value at `e^γ` is `v ^ (-ε (γ, γ))`.
* Habiro and Lê's twist form takes the value `v ^ (2 (γ, ρ) - (γ, γ))` at `K_(2γ)`: it is the
  evaluation of framing `1` after the rescaling of `e^γ` by `v ^ (2 (γ, ρ))`.
* For `𝔰𝔩₂` the value at `e^(n α)` is `q ^ (-ε n ^ 2)`, as for the Laplace transform of Laurent
  polynomials.
* The evaluation is not multiplicative, but `e^β e^γ` has the value of `e^β` times that of `e^γ`
  times `q ^ (-ε (β, γ))`.
* It is invariant under the Weyl group.
-/

namespace Published3.GaussianEvaluationSanity

open QuantumGroup CartanDatum AddMonoidAlgebra

variable {I k : Type*} [Fintype I] [CommRing k] (C : CartanDatum I)

private theorem gaussianEvaluation_single (ε : ℤˣ) (q : kˣ) (γ : I → ℤ) (a : k) :
    gaussianEvaluation C ε q (single γ a) =
      a * ((q ^ (-ε * (C.rootNorm γ / 2)) : kˣ) : k) := by
  simp [gaussianEvaluation]

/-- The value at `e^γ` for `q = v ^ 2`. -/
theorem gaussianEvaluation_sq (ε : ℤˣ) (v : kˣ) (γ : I → ℤ) :
    gaussianEvaluation C ε (v ^ 2) (single γ 1) = ((v ^ (-ε * C.rootNorm γ) : kˣ) : k) := by
  obtain ⟨m, hm⟩ := FurtherNotions.FusionRing.two_dvd_rootNorm C γ
  rw [gaussianEvaluation_single, one_mul, hm, Int.mul_ediv_cancel_left _ two_ne_zero,
    ← zpow_natCast, ← zpow_mul]
  congr 2
  push_cast
  ring

/-- The twist form of Habiro and Lê on the Cartan part. -/
theorem gaussianEvaluation_twistForm (v : kˣ) (γ : I → ℤ) :
    gaussianEvaluation C 1 (v ^ 2) (single γ ((v ^ (2 * C.form γ C.rho) : kˣ) : k)) =
      ((v ^ (2 * C.form γ C.rho - C.rootNorm γ) : kˣ) : k) := by
  have h := gaussianEvaluation_sq C 1 v γ
  rw [gaussianEvaluation_single, one_mul] at h
  rw [gaussianEvaluation_single, h, ← Units.val_mul, ← zpow_add, Units.val_one,
    neg_one_mul, ← sub_eq_add_neg]

/-- The values for `𝔰𝔩₂`: the Laplace transform of Laurent polynomials. -/
theorem gaussianEvaluation_typeA_one (ε : ℤˣ) (q : kˣ) (n : ℤ) :
    gaussianEvaluation (typeA 1) ε q (single (fun _ => n) 1) =
      ((q ^ (-ε * n ^ 2) : kˣ) : k) := by
  have h : (typeA 1).rootNorm (fun _ => n) = 2 * n ^ 2 := by
    have h1 : (fun _ : Fin 1 => n) = n • Pi.single 0 1 := by
      ext i
      rw [Subsingleton.elim i 0, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    rw [h1, rootNorm_smul, rootNorm_single, mul_comm]
    rfl
  rw [gaussianEvaluation_single, one_mul, h, Int.mul_ediv_cancel_left _ two_ne_zero]

/-- The value at a product of two basis elements. -/
theorem gaussianEvaluation_mul (ε : ℤˣ) (q : kˣ) (β γ : I → ℤ) :
    gaussianEvaluation C ε q (single β 1 * single γ 1) =
      gaussianEvaluation C ε q (single β 1) * gaussianEvaluation C ε q (single γ 1) *
        ((q ^ (-ε * C.form β (C.toWeight γ)) : kˣ) : k) := by
  obtain ⟨m, hm⟩ := FurtherNotions.FusionRing.two_dvd_rootNorm C β
  obtain ⟨n, hn⟩ := FurtherNotions.FusionRing.two_dvd_rootNorm C γ
  have h : C.rootNorm (β + γ) = 2 * (m + n + C.form β (C.toWeight γ)) := by
    rw [rootNorm_add, hm, hn]
    ring
  simp only [single_mul_single, gaussianEvaluation_single, one_mul, h, hm, hn,
    Int.mul_ediv_cancel_left _ two_ne_zero, ← Units.val_mul, ← zpow_add]
  congr 2
  ring

/-- The evaluation is invariant under the simple reflections of the root lattice. -/
theorem gaussianEvaluation_of_isSimpleReflection (ε : ℤˣ) (q : kˣ) {β γ : I → ℤ}
    (h : C.IsSimpleReflection β γ) :
    gaussianEvaluation C ε q (single γ 1) = gaussianEvaluation C ε q (single β 1) := by
  classical
  obtain ⟨i, hi, hj⟩ := h
  have h1 : γ = C.rootReflection i β := by
    ext j
    rcases eq_or_ne j i with rfl | hji
    · simp [rootReflection, hi]
    · simp [rootReflection, hj j hji, hji]
  rw [gaussianEvaluation_single, gaussianEvaluation_single, h1, rootNorm_rootReflection]

end Published3.GaussianEvaluationSanity
