/-
Tests for the classical limit of the h-adic quantized enveloping algebra.
-/
import Canon.Published3.QuantumGroup.UhClassicalLimit
import Canon.QuantumGroup.UhHopf

/-!
# Tests for the classical limit of `U_h(𝔤)`

* The values of the reduction modulo `h` on the generators, on the elements `K_i` and on multiples
  by power series (`toEnveloping_generators`, `toEnveloping_K`, `toEnveloping_smul`).
* It is surjective and not injective, and its kernel is `h U_h(𝔤)` (`toEnveloping_surjective`,
  `not_injective_toEnveloping`, `toEnveloping_eq_zero_iff`).
* The isomorphism on the quotient is induced by it (`modHEquiv_toModH`), and its inverse sends the
  Chevalley generators to the classes of the generators (`modHEquiv_symm_generators`).
* The reduction is the only homomorphism with its values (`eq_toEnveloping`).
-/

noncomputable section

namespace Published3.DrinfeldJimbo

open PowerSeries QuantumGroup QuantumGroup.ReductiveDatum.lieAlgebra

variable (k : Type*) [Field k] [Algebra ℚ k] {I : Type*} [DecidableEq I] (C : CartanDatum I)
  (t : k⟦X⟧)

/-- The generators `E_i`, `F_i`, `H_i` reduce to the Chevalley generators `e_i`, `f_i`, `h_i`. -/
theorem toEnveloping_generators (i : I) :
    toEnveloping k C t (UhB.E k C t i) =
        UniversalEnvelopingAlgebra.ι k (serreE k C.cartan i) ∧
      toEnveloping k C t (UhB.F k C t i) =
        UniversalEnvelopingAlgebra.ι k (serreF k C.cartan i) ∧
      toEnveloping k C t (UhB.H k C t i) =
        UniversalEnvelopingAlgebra.ι k (serreH k C.cartan i) :=
  ⟨evalConstantCoeff_C_ι _ _ _ _, evalConstantCoeff_C_ι _ _ _ _, evalConstantCoeff_C_ι _ _ _ _⟩

/-- The isomorphism on the quotient is induced by the reduction modulo `h`. -/
theorem modHEquiv_toModH (x : UhB k C t) :
    modHEquiv k C t (UhB.toModH k C t x) = toEnveloping k C t x :=
  rfl

/-- A power series acts through its constant coefficient. -/
theorem toEnveloping_smul (r : k⟦X⟧) (x : UhB k C t) :
    toEnveloping k C t (r • x) = constantCoeff r • toEnveloping k C t x := by
  rw [← modHEquiv_toModH, ← modHEquiv_toModH, UhB.toModH_smul, map_smul]

/-- The elements `K_i = e^{d_i t h H_i}` reduce to `1`. -/
theorem toEnveloping_K (i : I) : toEnveloping k C t (UhB.K k C t i : UhB k C t) = 1 := by
  rw [← modHEquiv_toModH, UhB.toModH_K, map_one]

/-- The reduction modulo `h` is surjective. -/
theorem toEnveloping_surjective : Function.Surjective (toEnveloping k C t) :=
  (modHEquiv k C t).surjective.comp UhB.toModH_surjective

/-- The kernel of the reduction consists of the multiples of `h`. -/
theorem toEnveloping_eq_zero_iff (x : UhB k C t) :
    toEnveloping k C t x = 0 ↔ ∃ y, x = (X : k⟦X⟧) • y := by
  rw [← modHEquiv_toModH, map_eq_zero_iff _ (modHEquiv k C t).injective,
    ← map_zero (UhB.toModH k C t), UhB.toModH_eq_iff]
  simp only [sub_zero]

/-- The inverse sends the Chevalley generators to the classes of the generators. -/
theorem modHEquiv_symm_generators (i : I) :
    (modHEquiv k C t).symm (UniversalEnvelopingAlgebra.ι k (serreE k C.cartan i)) =
        UhB.toModH k C t (UhB.E k C t i) ∧
      (modHEquiv k C t).symm (UniversalEnvelopingAlgebra.ι k (serreF k C.cartan i)) =
        UhB.toModH k C t (UhB.F k C t i) ∧
      (modHEquiv k C t).symm (UniversalEnvelopingAlgebra.ι k (serreH k C.cartan i)) =
        UhB.toModH k C t (UhB.H k C t i) := by
  obtain ⟨h1, h2, h3⟩ := toEnveloping_generators k C t i
  exact ⟨(AlgEquiv.symm_apply_eq _).2 h1.symm, (AlgEquiv.symm_apply_eq _).2 h2.symm,
    (AlgEquiv.symm_apply_eq _).2 h3.symm⟩

/-- A homomorphism that sends the generators to the Chevalley generators and the multiples of `h` to
zero is the reduction modulo `h`. -/
theorem eq_toEnveloping
    (φ : UhB k C t →ₐ[k] UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan))
    (hE : ∀ i, φ (UhB.E k C t i) = UniversalEnvelopingAlgebra.ι k (serreE k C.cartan i))
    (hF : ∀ i, φ (UhB.F k C t i) = UniversalEnvelopingAlgebra.ι k (serreF k C.cartan i))
    (hX : ∀ x, φ ((X : k⟦X⟧) • x) = 0) : φ = toEnveloping k C t := by
  have hφ : ∀ {x y : UhB k C t}, UhB.hCon k C t x y → φ x = φ y := fun {x y} ⟨z, hz⟩ => by
    rw [← sub_eq_zero, ← map_sub, hz, hX]
  let ψ : UhB.ModH k C t →ₐ[k] UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) :=
    { (UhB.hCon k C t).lift (φ : UhB k C t →+* _) fun _ _ hxy =>
        (RingCon.ker_apply _).2 (hφ hxy) with
      commutes' := fun c => by exact φ.commutes c }
  have h1 : ψ.comp (modHEquiv k C t).symm.toAlgHom = AlgHom.id k _ :=
    ChevalleySerre.hom_ext
      (fun i => by exact (congrArg ψ (modHEquiv_symm_generators k C t i).1).trans (hE i))
      fun i => by exact (congrArg ψ (modHEquiv_symm_generators k C t i).2.1).trans (hF i)
  refine AlgHom.ext fun x => ?_
  have h2 := AlgHom.congr_fun h1 (toEnveloping k C t x)
  rw [← modHEquiv_toModH] at h2
  exact (congrArg ψ ((modHEquiv k C t).symm_apply_apply (UhB.toModH k C t x))).symm.trans h2

/-- The reduction modulo `h` is not injective: `h` itself is not zero in `U_h(𝔤)`. -/
theorem not_injective_toEnveloping : ¬ Function.Injective (toEnveloping k C t) := by
  intro h
  have h0 : (X : k⟦X⟧) • (1 : UhB k C t) = 0 :=
    h (((toEnveloping_eq_zero_iff k C t _).2 ⟨1, rfl⟩).trans (map_zero _).symm)
  have h1 := congrArg (UhB.counit k C t) h0
  rw [map_smul, map_one, map_zero, smul_eq_mul, mul_one] at h1
  exact X_ne_zero h1

end Published3.DrinfeldJimbo

end
