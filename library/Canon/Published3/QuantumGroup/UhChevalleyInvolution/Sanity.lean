/-
Tests for the Chevalley involution of the h-adic quantized enveloping algebra.
-/
import Canon.Lemmas.Links3.QuantumGroup.UhChevalleyInvolution
import Canon.Published3.QuantumGroup.UhChevalleyInvolution
import Canon.Published3.QuantumGroup.UhClassicalLimit

/-!
# Tests for the Chevalley involution of `U_h(𝔤)`

* The values on the generators and on the elements `K_i`, and uniqueness
  (`chevalleyInvolution_generators`, `chevalleyInvolution_K`, `eq_chevalleyInvolution`).
* It is an involution (`chevalleyInvolution_chevalleyInvolution`), and not the identity
  (`exists_chevalleyInvolution_ne`).
* It is the Chevalley involution of `U_q(𝔤)` at `q = e^h` (`map_chevalleyInvolution_toHadic`).
-/

noncomputable section

namespace Published3.DrinfeldJimbo

open PowerSeries QuantumGroup QuantumGroup.ReductiveDatum.lieAlgebra

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

/-- The involution exchanges `E_i` and `F_i` and changes the sign of `H_i`. -/
theorem chevalleyInvolution_generators (i : I) :
    chevalleyInvolution k C t (UhB.E k C t i) = UhB.F k C t i ∧
      chevalleyInvolution k C t (UhB.F k C t i) = UhB.E k C t i ∧
      chevalleyInvolution k C t (UhB.H k C t i) = -UhB.H k C t i :=
  ⟨UhB.omegaHom_E k C t i, UhB.omegaHom_F k C t i, UhB.omegaHom_H k C t i⟩

/-- The involution inverts `K_i`. -/
theorem chevalleyInvolution_K (i : I) :
    chevalleyInvolution k C t (UhB.K k C t i : UhB k C t) =
      ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) :=
  UhB.omegaHom_K k C t i

/-- An algebra homomorphism with these values on the generators is the involution. -/
theorem eq_chevalleyInvolution (φ : UhB k C t →ₐ[k⟦X⟧] UhB k C t)
    (hE : ∀ i, φ (UhB.E k C t i) = UhB.F k C t i) (hF : ∀ i, φ (UhB.F k C t i) = UhB.E k C t i)
    (hH : ∀ i, φ (UhB.H k C t i) = -UhB.H k C t i) (x : UhB k C t) :
    φ x = chevalleyInvolution k C t x := by
  have h : φ = (chevalleyInvolution k C t : UhB k C t →ₐ[k⟦X⟧] UhB k C t) :=
    UhB.hom_ext (fun i => (hE i).trans (UhB.omegaHom_E k C t i).symm)
      (fun i => (hF i).trans (UhB.omegaHom_F k C t i).symm)
      fun i => (hH i).trans (UhB.omegaHom_H k C t i).symm
  exact AlgHom.congr_fun h x

/-- Twice the involution is the identity. -/
theorem chevalleyInvolution_chevalleyInvolution (x : UhB k C t) :
    chevalleyInvolution k C t (chevalleyInvolution k C t x) = x :=
  AlgHom.congr_fun (UhB.omegaHom_comp_omegaHom k C t) x

/-- For `𝔰𝔩₂` the involution is not the identity: `E` and `F` differ modulo `h`. -/
theorem exists_chevalleyInvolution_ne (k : Type*) [Field k] [Algebra ℚ k] :
    ∃ C : CartanDatum Unit, ∀ t : k⟦X⟧, ∃ x, chevalleyInvolution k C t x ≠ x := by
  obtain ⟨C, φ, hE, hF, -⟩ := ChevalleySerre.exists_vectorRep k
  refine ⟨C, fun t => ⟨UhB.E k C t (), fun h => ?_⟩⟩
  have h1 := congrArg (fun x => φ (toEnveloping k C t x))
    ((chevalleyInvolution_generators k C t ()).1.symm.trans h)
  have h2 := congrFun (congrFun ((hF.symm.trans ((congrArg φ
    (evalConstantCoeff_C_ι _ _ _ _).symm).trans (h1.trans (congrArg φ
      (evalConstantCoeff_C_ι _ _ _ _))))).trans hE) 0) 1
  simp at h2

/-- The comparison homomorphism `U_q(𝔤) → U_h(𝔤)` at `q = e^h` carries the Chevalley involution of
the generic quantum group to this one. -/
theorem map_chevalleyInvolution_toHadic (k : Type*) [Field k] [Algebra ℚ k] {I : Type*}
    (C : CartanDatum I) (x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) :
    Algebra.TensorProduct.map (AlgHom.id (FractionRing k⟦X⟧) (FractionRing k⟦X⟧))
        (chevalleyInvolution k C 1 : UhB k C 1 →ₐ[k⟦X⟧] UhB k C 1) (Uq.toHadic k C x) =
      Uq.toHadic k C (Published3.chevalleyInvolution _ _ _ x) :=
  map_toHadic k C x

end Published3.DrinfeldJimbo

end
