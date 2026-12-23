/-
Tests for the counit of the h-adic quantum group.
-/
import Canon.QuantumGroup.UhHopf.Counit
import Canon.Hadic.Completion
import Canon.Lemmas.Hadic.Completion
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.UhCharacter

/-!
# Tests for the counit of `U_h(𝔤)`

* The values on the generators and on `K_i`; it is the only algebra map to `k⟦X⟧`.
* It is the identity on the scalars `k⟦X⟧`, so that `ε(h) = h ≠ 0`; for `U_h(𝔰𝔩₂)` at `q = e^h`
  it is not injective.
* The counit axioms `(ε ⊗̂ id) ∘ Δ = id = (id ⊗̂ ε) ∘ Δ`, for every algebra map `Δ` to the
  completed tensor square with `Δ(E_i) = E_i ⊗̂ 1 + K_i ⊗̂ E_i`, `Δ(F_i) = F_i ⊗̂ K_i⁻¹ + 1 ⊗̂ F_i`
  and `Δ(H_i) = H_i ⊗̂ 1 + 1 ⊗̂ H_i`.
-/

namespace QuantumGroup

namespace UhB

open PowerSeries

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

/-- The counit vanishes on the generators. -/
theorem counit_generators (i : I) : counit k C t (E k C t i) = 0 ∧
    counit k C t (F k C t i) = 0 ∧ counit k C t (H k C t i) = 0 :=
  ⟨lift_E _ _ _ _ i, lift_F _ _ _ _ i, lift_H _ _ _ _ i⟩

/-- `ε(K_i) = 1`. -/
theorem counit_K_eq (i : I) : counit k C t (K k C t i : UhB k C t) = 1 := by
  have h := cartanEval_algebraMap_exp (B := k⟦X⟧) (C.d i • t) (0 : k)
  rw [map_zero, map_zero, zero_mul, exp_subst_zero, map_one] at h
  rw [K_eq_cartanEval, map_cartanEval, (counit_generators k C t i).2.2, h]

/-- `ε(K_i⁻¹) = 1`. -/
theorem counit_K_inv_eq (i : I) :
    counit k C t (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) = 1 := by
  have h := (map_mul (counit k C t) (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t)
    (K k C t i : UhB k C t)).symm
  rwa [Units.inv_mul, map_one, counit_K_eq, mul_one] at h

/-- The counit is the only homomorphism of `k⟦X⟧`-algebras from `U_h(𝔤)` to `k⟦X⟧`. -/
theorem algHom_eq_counit (φ : UhB k C t →ₐ[k⟦X⟧] k⟦X⟧) : φ = counit k C t :=
  hom_ext (fun i => by rw [algHom_E_eq_zero, algHom_E_eq_zero])
    (fun i => by rw [algHom_F_eq_zero, algHom_F_eq_zero])
    fun i => by rw [algHom_H_eq_zero, algHom_H_eq_zero]

/-- The counit is a retraction of the unit map `k⟦X⟧ → U_h(𝔤)`: `ε(r • 1) = r` for every scalar
`r`. -/
theorem counit_algebraMap (r : k⟦X⟧) : counit k C t (algebraMap k⟦X⟧ (UhB k C t) r) = r :=
  AlgHom.commutes _ r

/-- The counit takes its values in `k⟦X⟧`, not in the residue field `k`: it does not kill `h`. -/
theorem counit_X_smul_one_ne_zero [Nontrivial k] :
    counit k C t ((X : k⟦X⟧) • (1 : UhB k C t)) ≠ 0 := by
  rw [map_smul, map_one, smul_eq_mul, mul_one]
  exact X_ne_zero

/-- The counit of `U_h(𝔰𝔩₂)` over `ℚ` at `q = e^h` is not injective: it kills `E ≠ 0`. -/
theorem counit_not_injective :
    ¬ Function.Injective (counit ℚ (CartanDatum.typeA 1) 1) := fun h => by
  have hE : E ℚ (CartanDatum.typeA 1) 1 0 = 0 :=
    h ((counit_generators ℚ (CartanDatum.typeA 1) 1 0).1.trans (map_zero _).symm)
  have h1 := congrArg (rankOneRep ℚ (CartanDatum.typeA 1) 1) hE
  rw [rankOneRep_E, map_zero] at h1
  simpa using congrFun (congrFun h1 0) 1

section Axioms

variable (Δ : UhB k C t →ₐ[k⟦X⟧] Hadic.completedTensor k (UhB k C t) (UhB k C t))
  (hE : ∀ i, Δ (E k C t i) =
    Hadic.tmul k (E k C t i) 1 + Hadic.tmul k (K k C t i : UhB k C t) (E k C t i))
  (hF : ∀ i, Δ (F k C t i) =
    Hadic.tmul k (F k C t i) (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) +
      Hadic.tmul k 1 (F k C t i))
  (hH : ∀ i, Δ (H k C t i) = Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i))

include hE hF hH

/-- The counit axiom `(ε ⊗̂ id) ∘ Δ = id` for the coproduct of `U_h(𝔤)`, given by its values on
the generators: the composite of `Δ` with the algebra map `a ⊗̂ b ↦ ε(a) b` is the identity. -/
theorem counit_axiom_left (x : UhB k C t) :
    Hadic.completionLift k
      ((Algebra.TensorProduct.lid k⟦X⟧ (UhB k C t)).toAlgHom.comp
        (Algebra.TensorProduct.map (counit k C t) (AlgHom.id k⟦X⟧ (UhB k C t))))
      (Δ x) = x := by
  have hμ (a b : UhB k C t) : Hadic.completionLift k
      ((Algebra.TensorProduct.lid k⟦X⟧ (UhB k C t)).toAlgHom.comp
        (Algebra.TensorProduct.map (counit k C t) (AlgHom.id k⟦X⟧ (UhB k C t))))
      (Hadic.tmul k a b) = counit k C t a • b := by
    rw [Hadic.tmul, Hadic.completionLift_toCompletion]
    simp
  refine AlgHom.congr_fun (φ₁ := (Hadic.completionLift k _).comp Δ) (φ₂ := AlgHom.id _ _)
    (hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_) x
  · rw [AlgHom.comp_apply, hE, map_add, hμ, hμ, (counit_generators k C t i).1, counit_K_eq,
      zero_smul, one_smul, zero_add, AlgHom.id_apply]
  · rw [AlgHom.comp_apply, hF, map_add, hμ, hμ, (counit_generators k C t i).2.1, map_one,
      zero_smul, one_smul, zero_add, AlgHom.id_apply]
  · rw [AlgHom.comp_apply, hH, map_add, hμ, hμ, (counit_generators k C t i).2.2, map_one,
      zero_smul, one_smul, zero_add, AlgHom.id_apply]

/-- The counit axiom `(id ⊗̂ ε) ∘ Δ = id` for the coproduct of `U_h(𝔤)`, given by its values on
the generators: the composite of `Δ` with the algebra map `a ⊗̂ b ↦ ε(b) a` is the identity. -/
theorem counit_axiom_right (x : UhB k C t) :
    Hadic.completionLift k
      ((Algebra.TensorProduct.rid k⟦X⟧ k⟦X⟧ (UhB k C t)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k⟦X⟧ (UhB k C t)) (counit k C t)))
      (Δ x) = x := by
  have hμ (a b : UhB k C t) : Hadic.completionLift k
      ((Algebra.TensorProduct.rid k⟦X⟧ k⟦X⟧ (UhB k C t)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k⟦X⟧ (UhB k C t)) (counit k C t)))
      (Hadic.tmul k a b) = counit k C t b • a := by
    rw [Hadic.tmul, Hadic.completionLift_toCompletion]
    simp
  refine AlgHom.congr_fun (φ₁ := (Hadic.completionLift k _).comp Δ) (φ₂ := AlgHom.id _ _)
    (hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_) x
  · rw [AlgHom.comp_apply, hE, map_add, hμ, hμ, (counit_generators k C t i).1, map_one,
      zero_smul, one_smul, add_zero, AlgHom.id_apply]
  · rw [AlgHom.comp_apply, hF, map_add, hμ, hμ, (counit_generators k C t i).2.1, counit_K_inv_eq,
      zero_smul, one_smul, add_zero, AlgHom.id_apply]
  · rw [AlgHom.comp_apply, hH, map_add, hμ, hμ, (counit_generators k C t i).2.2, map_one,
      zero_smul, one_smul, add_zero, AlgHom.id_apply]

end Axioms

end UhB

end QuantumGroup
