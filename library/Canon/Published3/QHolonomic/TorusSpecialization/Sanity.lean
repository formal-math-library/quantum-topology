/-
Tests for the evaluation of the quantum torus at `q = 1`.
-/
import Canon.Lemmas.QHolonomic.TorusEvaluation
import Canon.Published3.QHolonomic.TorusSpecialization

/-!
# Tests for the evaluation of the quantum torus at `q = 1`

The generators and the scalars have the expected values; on the `q`-Weyl algebra the map is the
evaluation `ε` of that algebra, read in Laurent polynomials; it is not injective unless `L` and `M`
commute already; and its values on a left ideal cut out the characteristic variety of the ideal.
-/

noncomputable section

namespace Published3.QHolonomic.TorusSpecializationSanity

open _root_.QHolonomic Skein Skein.QuantumTorus

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (t : Rˣ) (ht : φ t * φ t = 1)

/-- The value on the generator with exponent `(a, b)`, which is `t ^ (-a b) L ^ a M ^ b`. -/
theorem classicalTorus_e (a b : ℤ) : classicalTorus φ t ht (e t detForm (a, b)) =
    AddMonoidAlgebra.single (a, b) (φ ((t ^ (-(a * b)) : Rˣ) : R)) := by
  let _ := ((algebraMap S (AddMonoidAlgebra S (ℤ × ℤ))).comp φ).toAlgebra
  have hs : Units.map (φ : R →* S) t ^ (2 : ℤ) = 1 := Units.ext ((pow_two _).trans ht)
  have h : Units.map (φ : R →* S) t ^ (a * b) = Units.map (φ : R →* S) (t ^ (-(a * b))) := by
    rw [map_zpow, ← mul_one (_ ^ (-(a * b))), ← one_zpow (a * b), ← hs, ← zpow_mul, ← zpow_add]
    congr 1
    ring
  exact (lift_e _ _ _ (a, b)).trans (congrArg (AddMonoidAlgebra.single (a, b)) (congrArg _ h))

/-- The scalars are evaluated by `φ`. -/
theorem classicalTorus_algebraMap (r : R) :
    classicalTorus φ t ht (algebraMap R (QuantumTorus R t detForm) r) =
      AddMonoidAlgebra.single 0 (φ r) := by
  let _ := ((algebraMap S (AddMonoidAlgebra S (ℤ × ℤ))).comp φ).toAlgebra
  exact AlgHom.commutes _ r

/-- The generators `L` and `M` go to the variables. -/
theorem classicalTorus_variables :
    classicalTorus φ t ht (e t detForm (1, 0)) = AddMonoidAlgebra.single (1, 0) 1 ∧
      classicalTorus φ t ht (e t detForm (0, 1)) = AddMonoidAlgebra.single (0, 1) 1 := by
  constructor <;> rw [classicalTorus_e] <;> simp

/-- Two values over the integers at `t = -1`. -/
theorem classicalTorus_int
    (ht : RingHom.id ℤ ((-1 : ℤˣ) : ℤ) * RingHom.id ℤ ((-1 : ℤˣ) : ℤ) = 1) :
    classicalTorus (RingHom.id ℤ) (-1) ht (e (-1) detForm (1, 0)) =
        AddMonoidAlgebra.single (1, 0) 1 ∧
      classicalTorus (RingHom.id ℤ) (-1) ht (e (-1) detForm (1, 1)) =
        AddMonoidAlgebra.single (1, 1) (-1) := by
  constructor <;> rw [classicalTorus_e] <;> simp

/-- On the `q`-Weyl algebra the map is the evaluation `ε` of that algebra. -/
theorem classicalTorus_weylToTorus (hq : φ ((t ^ 2 : Rˣ) : R) = 1)
    (P : QWeylAlgebra R ((t ^ 2 : Rˣ) : R) Unit) :
    classicalTorus φ t ht (weylToTorus t P) =
      MvPolynomial.aeval ![AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) (1 : S),
        AddMonoidAlgebra.single (0, 1) 1] (QWeylAlgebra.specialization φ _ hq P) := by
  induction P using QWeylAlgebra.induction with
  | h_alg r =>
    rw [AlgHom.commutes, classicalTorus_algebraMap, specialization_algebraMap,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rfl
  | hQ i =>
    rw [weylToTorus_Q, (classicalTorus_variables φ t ht).2, specialization_Q, MvPolynomial.aeval_X]
    rfl
  | hE i =>
    rw [weylToTorus_E, (classicalTorus_variables φ t ht).1, specialization_E, MvPolynomial.aeval_X]
    rfl
  | h_add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | h_mul P Q hP hQ => rw [map_mul, map_mul, hP, hQ, map_mul, map_mul]

/-- The map is not injective when `t² ≠ 1`: the commutator of `L` and `M` goes to zero. -/
theorem not_injective_classicalTorus [Nontrivial R] (h : ((t ^ 2 : Rˣ) : R) ≠ 1) :
    ¬ Function.Injective (classicalTorus φ t ht) := by
  intro hinj
  have h1 : e t detForm (1, 0) * e t detForm (0, 1) = e t detForm (0, 1) * e t detForm (1, 0) :=
    hinj (by rw [map_mul, map_mul, mul_comm])
  rw [e_mul_e, e_mul_e] at h1
  have h2 := congrArg (fun x => (basis t detForm).repr x (1, 1)) h1
  simp only [map_smul, Prod.mk_add_mk, zero_add, add_zero, repr_e] at h2
  have h3 : (t : R) = (t⁻¹ : Rˣ) := by simpa [detForm] using h2
  exact h (by rw [pow_two, Units.val_mul]; nth_rewrite 2 [h3]; exact Units.mul_inv t)

/-- The map agrees with the evaluation that is used for characteristic varieties. -/
theorem torusSpecialization_eq : torusSpecialization φ t ht = classicalTorus φ t ht := by
  let _ := (AddMonoidAlgebra.singleZeroRingHom.comp φ :
    R →+* AddMonoidAlgebra S (ℤ × ℤ)).toAlgebra
  refine RingHom.ext fun P => ?_
  have hP : P ∈ Submodule.span R (Set.range (e t detForm)) := by
    rw [span_e]
    exact Submodule.mem_top
  induction hP using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨p, rfl⟩ := h
    rw [classicalTorus_e]
    exact lift_e _ _ _ p
  | zero => rw [map_zero, map_zero]
  | add P Q _ _ hP hQ => rw [map_add, map_add, hP, hQ]
  | smul r P _ hP =>
    rw [Algebra.smul_def, map_mul, map_mul, hP, classicalTorus_algebraMap]
    exact congrArg (· * _) (AlgHom.commutes _ r)

/-- The value of a Laurent polynomial in two variables at a point with invertible coordinates `x`
and `y`. -/
def laurentValue (x y : Sˣ) (f : AddMonoidAlgebra S (ℤ × ℤ)) : S :=
  f.coeff.sum fun p c => c * ((x ^ p.1 * y ^ p.2 : Sˣ) : S)

/-- The characteristic variety of a left ideal is the set of common zeros in the torus of the
Laurent polynomials that the elements of the ideal become. -/
theorem characteristicVariety_eq_zeros (φ : R →+* ℂ) (t : Rˣ) (ht : φ t * φ t = 1)
    (I : Ideal (QuantumTorus R t detForm)) :
    characteristicVariety φ t ht I = {p : Fin 2 → ℂ | ∃ x y : ℂˣ, p 0 = x ∧ p 1 = y ∧
      ∀ P ∈ I, laurentValue x y (classicalTorus φ t ht P) = 0} := by
  rw [characteristicVariety_eq, ← torusSpecialization_eq]
  rfl

end Published3.QHolonomic.TorusSpecializationSanity

end
