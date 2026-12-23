import Canon.Lemmas.Links3.QuantumGroup.SlTwoExample
import Canon.Published3.QuantumGroup.WeightRepEvaluation

/-!
# The evaluations of functionals, tested

* The evaluations are the evaluations of functionals, with values on the vector representation of
  quantum `sl₂`.
* For the vector representation `V` at `q = 2` the evaluation `v ⊗ f ↦ f v` is no morphism on
  `V ⊗ V^*`: the second dual is needed.
-/

namespace Published3.QuantumGroup.WeightRepEvaluationTest

universe u

open _root_.QuantumGroup WeightRep CategoryTheory MonoidalCategory TensorProduct

section General

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ} (M : WeightRep D k q)

/-- The evaluation of the dual evaluates a functional at a vector. -/
theorem evaluation_tmul [Module.Finite k M.V] (f : Module.Dual k M.V) (v : M.V) :
    (evaluation M).1 (f ⊗ₜ[k] v) = f v :=
  rfl

/-- The evaluation of the dual on the other side evaluates a functional at a vector. -/
theorem leftEvaluation_tmul [Module.Finite k M.V] (v : M.V) (f : Module.Dual k M.V) :
    (leftEvaluation M).1 (v ⊗ₜ[k] f) = f v :=
  rfl

end General

/-- On the vector representation the first coordinate has the value `1` at the first basis vector.
-/
theorem evaluation_vector (k : Type u) [CommRing k] (q : kˣ) :
    (evaluation (vectorRep k q)).1 (firstCoord k q ⊗ₜ[k] (![1, 0] : Fin 2 → k)) = (1 : k) :=
  rfl

/-- The same value for the evaluation on the other side. -/
theorem leftEvaluation_vector (k : Type u) [CommRing k] (q : kˣ) :
    (leftEvaluation (vectorRep k q)).1 ((![1, 0] : Fin 2 → k) ⊗ₜ[k] firstCoord k q) = (1 : k) :=
  rfl

/-- For the vector representation `V` of quantum `sl₂` at `q = 2` no morphism `V ⊗ V^* ⟶ 𝟙` sends
every `v ⊗ f` to `f v`. -/
theorem not_exists_evaluation : ¬ ∃ g : vectorRep ℚ (Units.mk0 2 two_ne_zero) ⊗
    (vectorRep ℚ (Units.mk0 2 two_ne_zero)).dual ⟶ 𝟙_ _,
      ∀ (v : Fin 2 → ℚ) (f : Module.Dual ℚ (Fin 2 → ℚ)), g.1 (v ⊗ₜ[ℚ] f) = f v := by
  rintro ⟨g, hg⟩
  let V := vectorRep ℚ (Units.mk0 2 two_ne_zero)
  let A : Module.End ℚ (Module.Dual ℚ (Fin 2 → ℚ)) :=
    V.dual.K ((CartanDatum.rankOne 1 Nat.one_pos).d () • AddMonoidHom.id ℤ)
  let B : Module.End ℚ (Module.Dual ℚ (Fin 2 → ℚ)) := V.dualE ()
  let f : Module.Dual ℚ (Fin 2 → ℚ) := LinearMap.proj 0
  let v : Fin 2 → ℚ := ![0, 1]
  have h0 : g.1 ((V.E () v : Fin 2 → ℚ) ⊗ₜ[ℚ] A f) + g.1 (v ⊗ₜ[ℚ] B f) = 0 :=
    (map_add g.1 _ _).symm.trans (LinearMap.congr_fun (g.2.1 ()) (v ⊗ₜ[ℚ] f))
  have hA : A f (V.E () v) = (2 : ℚ)⁻¹ := by
    have e : A = (V.K (-((CartanDatum.rankOne 1 Nat.one_pos).d () • AddMonoidHom.id ℤ))).dualMap :=
      V.dual_K _
    rw [e, vectorRep_K_eq, vectorRep_E_eq]
    exact (mul_one _).trans (by simp [CartanDatum.rankOne])
  have hB : B f v = -2 := by
    have e : B = (-(V.E () *
        V.K (-((CartanDatum.rankOne 1 Nat.one_pos).d () • AddMonoidHom.id ℤ)))).dualMap := rfl
    rw [e, vectorRep_K_eq, vectorRep_E_eq]
    exact congrArg Neg.neg ((mul_one _).trans (by simp [CartanDatum.rankOne]))
  have h1 : A f (V.E () v) + B f v = 0 :=
    (congrArg₂ (· + ·) (hg (V.E () v) (A f)) (hg v (B f))).symm.trans h0
  rw [hA, hB] at h1
  norm_num at h1

end Published3.QuantumGroup.WeightRepEvaluationTest
