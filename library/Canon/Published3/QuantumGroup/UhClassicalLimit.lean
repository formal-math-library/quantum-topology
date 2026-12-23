/-
The classical limit of the h-adic quantized enveloping algebra.
-/
import Canon.Lemmas.Links3.QuantumGroup.ChevalleySerre
import Canon.Lemmas.QuantumGroup.HadicPBW.BaseAlgebra
import Canon.Lemmas.QuantumGroup.HadicPBW.ClassicalLift

/-!
# The classical limit of `U_h(𝔤)`

The quantized enveloping algebra `U_h(𝔤)` of a Cartan datum is an algebra over the power series in
`h`.  Modulo `h` it is the enveloping algebra of the Lie algebra `𝔤` with the Cartan matrix of the
datum, presented by the Chevalley generators and the relations of Chevalley and Serre.

## Main definitions

* `Published3.DrinfeldJimbo.toEnveloping`: the reduction modulo `h`, a homomorphism from `U_h(𝔤)`
  onto `U(𝔤)`.
* `Published3.DrinfeldJimbo.modHEquiv`: the isomorphism of `U_h(𝔤) / h U_h(𝔤)` with `U(𝔤)`.
-/

noncomputable section

namespace Published3.DrinfeldJimbo

open PowerSeries QuantumGroup QuantumGroup.ReductiveDatum.lieAlgebra

section Lift

variable {k : Type*} [Field k] {I A : Type*} [Ring A] [Algebra k A] (e f h : I → A)

/-- The value at elements `e i`, `f i`, `h i` of an algebra over `k` of the constant coefficient of
a power series over the free algebra on the letters `E_i`, `F_i`, `H_i`. -/
def evalConstantCoeff : UhB.Pre k I →+* A :=
  (FreeAlgebra.lift k (Sum.elim e (Sum.elim f h)) : FreeAlgebra k (I ⊕ I ⊕ I) →+* A).comp
    constantCoeff

/-- The value at a letter. -/
theorem evalConstantCoeff_C_ι (x : I ⊕ I ⊕ I) :
    evalConstantCoeff e f h (PowerSeries.C (FreeAlgebra.ι k x)) =
      Sum.elim e (Sum.elim f h) x := by
  rw [evalConstantCoeff, RingHom.comp_apply, constantCoeff_C]
  exact FreeAlgebra.lift_ι_apply _ _

variable [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧} {e f h}
  (hrel : ∀ p q, UhB.mk k C t p = UhB.mk k C t q →
    evalConstantCoeff e f h p = evalConstantCoeff e f h q)

/-- The homomorphism from `U_h(𝔤)` to an algebra over `k` given by elements `e i`, `f i`, `h i` that
satisfy the relations of `U_h(𝔤)` modulo `h`: the class of a power series over the free algebra on
the letters `E_i`, `F_i`, `H_i` goes to the value at these elements of its constant coefficient. -/
def classicalLift : UhB k C t →ₐ[k] A :=
  { (UhB.ideal k t C).ringCon.lift (evalConstantCoeff e f h) fun p q hpq =>
      (RingCon.ker_apply _).2 (hrel p q ((RingCon.eq _).2 hpq)) with
    commutes' := fun c => by
      have h1 : evalConstantCoeff e f h (UhB.preScalar k (PowerSeries.C c)) = algebraMap k A c := by
        rw [evalConstantCoeff, UhB.preScalar, PowerSeries.map_C, RingHom.comp_apply,
          constantCoeff_C]
        exact AlgHom.commutes _ c
      exact h1 }

theorem classicalLift_eq_of_hCon {x y : UhB k C t} (hxy : UhB.hCon k C t x y) :
    classicalLift hrel x = classicalLift hrel y := by
  obtain ⟨z, hz⟩ := hxy
  obtain ⟨p, rfl⟩ := UhB.mk_surjective k C t z
  rw [← sub_eq_zero, ← map_sub, hz, ← one_mul (UhB.mk k C t p), ← smul_mul_assoc, ← UhB.mk_X,
    ← map_mul]
  change evalConstantCoeff e f h (X * p) = 0
  rw [evalConstantCoeff, RingHom.comp_apply, map_mul, constantCoeff_X, zero_mul, map_zero]

/-- The homomorphism induced on the quotient of `U_h(𝔤)` by the multiples of `h`. -/
def modHLift : UhB.ModH k C t →ₐ[k] A :=
  { (UhB.hCon k C t).lift (classicalLift hrel : UhB k C t →+* A) fun _ _ hxy =>
      (RingCon.ker_apply _).2 (classicalLift_eq_of_hCon hrel hxy) with
    commutes' := fun c => by exact (classicalLift hrel).commutes c }

end Lift

variable (k : Type*) [Field k] [Algebra ℚ k] {I : Type*} [DecidableEq I] (C : CartanDatum I)
  (t : k⟦X⟧)

/-- The Chevalley generators of the enveloping algebra satisfy the relations of `U_h(𝔤)` modulo
`h`. -/
theorem evalConstantCoeff_serre (p q : UhB.Pre k I) (hpq : UhB.mk k C t p = UhB.mk k C t q) :
    evalConstantCoeff (fun i => UniversalEnvelopingAlgebra.ι k (serreE k C.cartan i))
        (fun i => UniversalEnvelopingAlgebra.ι k (serreF k C.cartan i))
        (fun i => UniversalEnvelopingAlgebra.ι k (serreH k C.cartan i)) p =
      evalConstantCoeff (fun i => UniversalEnvelopingAlgebra.ι k (serreE k C.cartan i))
        (fun i => UniversalEnvelopingAlgebra.ι k (serreF k C.cartan i))
        (fun i => UniversalEnvelopingAlgebra.ι k (serreH k C.cartan i)) q :=
  ChevalleySerre.eval_constantCoeff_eq t (ChevalleySerre.isChevalleyFamily k C) hpq

/-- The **reduction modulo `h`** of the quantized enveloping algebra `U_h(𝔤)` of a Cartan datum: the
homomorphism of `k`-algebras onto the enveloping algebra `U(𝔤)` of the Lie algebra with the Cartan
matrix of the datum that sends `E_i`, `F_i`, `H_i` to the Chevalley generators `e_i`, `f_i`, `h_i`
and the multiples of `h` to zero.

See more: standard notion (V. G. Drinfeld, Quantum groups; Etingof and Semenyakin, A brief introduction to
quantum groups, arXiv:2106.05252, Section 4.2.1, Definition 4.5)
Convention: `𝔤` is given by Serre's presentation over a field of characteristic zero, with one `h_i` for each index; the parameter of `U_h(𝔤)` is `q = e^{t h}` for a power series `t`. -/
def toEnveloping :
    UhB k C t →ₐ[k] UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) :=
  classicalLift (evalConstantCoeff_serre k C t)

theorem bijective_modHLift : Function.Bijective (modHLift (evalConstantCoeff_serre k C t)) := by
  obtain ⟨ψ, hE, hF, hH⟩ := ChevalleySerre.exists_algHom k C
    (UhB.isChevalleyFamily_toModH (k := k) (C := C) (t := t))
  have h1 : (modHLift (evalConstantCoeff_serre k C t)).comp ψ = AlgHom.id k _ := by
    refine ChevalleySerre.hom_ext (fun i => ?_) fun i => ?_
    · rw [AlgHom.comp_apply, hE]
      exact evalConstantCoeff_C_ι _ _ _ _
    · rw [AlgHom.comp_apply, hF]
      exact evalConstantCoeff_C_ι _ _ _ _
  have h2 : ψ.comp (modHLift (evalConstantCoeff_serre k C t)) = AlgHom.id k _ := by
    refine AlgHom.ext_of_adjoin_eq_top UhB.adjoin_toModH_eq_top ?_
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact (congrArg ψ (evalConstantCoeff_C_ι _ _ _ _)).trans (hE i)
    · exact (congrArg ψ (evalConstantCoeff_C_ι _ _ _ _)).trans (hF i)
    · exact (congrArg ψ (evalConstantCoeff_C_ι _ _ _ _)).trans (hH i)
  exact ⟨Function.LeftInverse.injective (g := ψ) (AlgHom.congr_fun h2),
    Function.RightInverse.surjective (g := ψ) (AlgHom.congr_fun h1)⟩

/-- The **classical limit** of the quantized enveloping algebra `U_h(𝔤)` of a Cartan datum: the
isomorphism of `k`-algebras from the quotient `U_h(𝔤) / h U_h(𝔤)` to the enveloping algebra `U(𝔤)`
of the Lie algebra with the Cartan matrix of the datum that sends the classes of `E_i`, `F_i`, `H_i`
to the Chevalley generators `e_i`, `f_i`, `h_i`.

See more: standard notion (V. G. Drinfeld, Quantum groups; Etingof and Semenyakin, A brief introduction to
quantum groups, arXiv:2106.05252, Section 4.2.1, Definition 4.5)
Convention: `𝔤` is given by Serre's presentation over a field of characteristic zero, with one `h_i` for each index; the parameter of `U_h(𝔤)` is `q = e^{t h}` for a power series `t`. -/
def modHEquiv :
    UhB.ModH k C t ≃ₐ[k] UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) :=
  AlgEquiv.ofBijective (modHLift (evalConstantCoeff_serre k C t)) (bijective_modHLift k C t)

end Published3.DrinfeldJimbo

end
