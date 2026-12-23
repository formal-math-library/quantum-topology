import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Links3.Hopf.AdjacentOperator
import Canon.Lemmas.Links3.YangBaxter.AdjacentOperator
import Canon.QuantumGroup.Hopf
import Mathlib.RepresentationTheory.Basic

/-!
# The braid group on singular vectors

Let `L` and `Z` be modules over the quantum group `U_q(𝔤)`, and let `c` be an automorphism of the
module `Z ⊗ Z` that solves the Yang–Baxter equation, as a braiding does. The braid group on `N`
strands acts on `L ⊗ Z^{⊗N}` by exchanges of neighbouring factors `Z`. The action commutes with the
quantum group, so the singular vectors of each weight are a representation of the braid group.

## Main definitions

* `Published3.QuantumGroup.singularVectors ρ χ`: the singular vectors of weight `χ`.
* `Published3.QuantumGroup.singularExchange π σ hc hYB χ N`: the braid group acting on the singular
  vectors of weight `χ` of `L ⊗ Z^{⊗N}`.
-/

open QuantumGroup TensorProduct

namespace Published3.QuantumGroup

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  {R : LatticeDatum C Λ} {L Z : Type*} [AddCommGroup L] [Module k L] [AddCommGroup Z] [Module k Z]

/-- The space of the singular vectors of weight `χ` of a module over `U_q(𝔤)`, which acts through
`ρ`: the vectors that every `E i` kills and that every `K μ` multiplies by the scalar `χ μ`. -/
noncomputable def singularVectors (ρ : Uq k q R →ₐ[k] Module.End k L) (χ : Λ → k) :
    Submodule k L :=
  (⨅ i, LinearMap.ker (ρ (Uq.E k q R i))) ⊓ ⨅ μ, (ρ (Uq.K k q R μ)).eigenspace (χ μ)

/-- The operator by which an endomorphism `f` of a module over `U_q(𝔤)` acts on the singular vectors
of weight `χ`. -/
noncomputable def singularMap {ρ : Uq k q R →ₐ[k] Module.End k L} {f : Module.End k L}
    (hf : Hopf.IsRepHom ρ ρ f) (χ : Λ → k) : Module.End k (singularVectors ρ χ) :=
  f.restrict fun v hv => by
    simp only [singularVectors, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
      Module.End.mem_eigenspace_iff, ← hf.apply] at hv ⊢
    exact ⟨fun i => by rw [hv.1, map_zero], fun μ => by rw [hv.2, map_smul]⟩

/-- On two neighbouring factors of `L ⊗ Z^{⊗N}`, an automorphism of `Z ⊗ Z` cancels its inverse. -/
theorem adjacentOperator_symm (c : (Z ⊗[k] Z) ≃ₗ[k] (Z ⊗[k] Z)) (N : ℕ) (i : Fin (N - 1))
    (v : L ⊗[k] ⨂[k]^N Z) : (TensorPower.adjacentOperator k Z N i c.toLinearMap).lTensor L
      ((TensorPower.adjacentOperator k Z N i c.symm.toLinearMap).lTensor L v) = v := by
  have h := map_mul (YangBaxter.adjacentHom k Z N i) c.toLinearMap c.symm.toLinearMap
  rw [Module.End.mul_eq_comp c.toLinearMap, c.comp_symm, ← Module.End.one_eq_id, map_one] at h
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  exact LinearMap.congr_fun
    ((congrArg (LinearMap.lTensor L) h.symm).trans (LinearMap.lTensor_id L _)) v

/-- The **representation of the braid group on singular vectors**. Let `c` be an automorphism of the
module `Z ⊗ Z` over `U_q(𝔤)` that solves the Yang–Baxter equation. The braid group on `N` strands
acts on the singular vectors of weight `χ` of the module `L ⊗ Z^{⊗N}`: the generator `σ i` acts by
`c` on the factors `i` and `i + 1` of `Z^{⊗N}`.

See more: jackson-kerler-lkb-representations-braid p.10 ; standard (Kohno, Monodromy representations of braid groups and Yang–Baxter equations)
Convention: factors are numbered from 0. The first source has `L` trivial, `Z` the generic Verma module of quantum `𝔰𝔩₂` and `c` its braiding; here `c` is any solution of the Yang–Baxter equation that commutes with the quantum group. -/
noncomputable def singularExchange (π : Uq k q R →ₐ[k] Module.End k L)
    (σ : Uq k q R →ₐ[k] Module.End k Z) {c : (Z ⊗[k] Z) ≃ₗ[k] (Z ⊗[k] Z)}
    (hc : Hopf.IsRepHom (Hopf.tensorRep σ σ) (Hopf.tensorRep σ σ) c.toLinearMap)
    (hYB : (TensorProduct.assoc k Z Z Z).conj (c.toLinearMap.rTensor Z) * c.toLinearMap.lTensor Z *
        (TensorProduct.assoc k Z Z Z).conj (c.toLinearMap.rTensor Z) =
      c.toLinearMap.lTensor Z * (TensorProduct.assoc k Z Z Z).conj (c.toLinearMap.rTensor Z) *
        c.toLinearMap.lTensor Z) (χ : Λ → k) (N : ℕ) :
    Representation k (Braid.BraidGroup N)
      (singularVectors (Hopf.tensorRep π (Hopf.tensorPowerRep σ N)) χ) :=
  (Units.coeHom _).comp <| Braid.BraidGroup.lift
    (fun i =>
      { val := singularMap ((Hopf.IsRepHom.id π).tensor (Hopf.isRepHom_adjacentOperator hc N i)) χ
        inv := singularMap
          ((Hopf.IsRepHom.id π).tensor (Hopf.isRepHom_adjacentOperator hc.symm N i)) χ
        val_inv := LinearMap.ext fun v => Subtype.ext (adjacentOperator_symm c N i v.1)
        inv_val := LinearMap.ext fun v => Subtype.ext (adjacentOperator_symm c.symm N i v.1) })
    (fun i j hij => by
      have h := congrArg (LinearMap.lTensor L)
        (TensorPower.adjacentOperator_comm i j hij c.toLinearMap c.toLinearMap)
      simp only [LinearMap.lTensor_mul] at h
      exact Units.ext (LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun h v.1)))
    (fun i j hij => by
      have h := congrArg (LinearMap.lTensor L)
        (TensorPower.adjacentOperator_braid i j hij.symm c.toLinearMap hYB)
      simp only [LinearMap.lTensor_mul] at h
      exact Units.ext (LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun h v.1)))

end Published3.QuantumGroup
