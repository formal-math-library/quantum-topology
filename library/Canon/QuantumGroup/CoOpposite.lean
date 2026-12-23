/-
The comultiplication and counit of Berenstein–Zelevinsky on the quantum group.
-/
import Canon.QuantumGroup.Basic
import Canon.Lemmas.QuantumGroup.HopfOpposite

/-!
# The comultiplication and counit of `U_q(𝔤)` in the convention of Berenstein–Zelevinsky

The algebra `QuantumGroup.Uq k q R` is a bialgebra in two common ways, which differ by the
exchange of the two tensor factors of the comultiplication.  Berenstein and Zelevinsky use the
comultiplication with

* `Δ E_i = E_i ⊗ 1 + K_{α_i} ⊗ E_i`, `Δ F_i = F_i ⊗ K_{-α_i} + 1 ⊗ F_i`, `Δ K_λ = K_λ ⊗ K_λ`,

and the counit with `ε E_i = ε F_i = 0`, `ε K_λ = 1`.

## Main definitions

* `QuantumGroup.Uq.bialgebraCop k q R`: the bialgebra structure on `U_q(𝔤)` with this
  comultiplication and this counit.  Both maps are algebra maps, given on the generators
  through the universal property `Uq.lift`.

It is not an instance: the instance of `Canon.QuantumGroup.Hopf` is the structure of
Etingof–Gelaki–Nikshych–Ostrik, with `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, whose comultiplication is
this one followed by the exchange of the two tensor factors.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The **comultiplication and counit** of the quantized enveloping algebra `U = U_q(𝔤)` in the
convention of Berenstein–Zelevinsky, as a bialgebra structure on the algebra `U`:

* the comultiplication `Δ : U → U ⊗ U` is the algebra map with
  `Δ E_i = E_i ⊗ 1 + K_{α_i} ⊗ E_i`, `Δ F_i = F_i ⊗ K_{-α_i} + 1 ⊗ F_i` and `Δ K_λ = K_λ ⊗ K_λ`;
* the counit `ε : U → k` is the algebra map with `ε E_i = 0`, `ε F_i = 0` and `ε K_λ = 1`.

Here `K_{α_i} = K (R.root i)` and `K_{-α_i} = K (-R.root i)`.  Both maps are given by the
universal property `Uq.lift` of the generators and relations, and an algebra map out of `U` is
determined by its values on the generators.

See more: berenstein-zelevinsky-quantum-cluster p.30
See more: berenstein-zelevinsky-quantum-cluster p.31
See more: berenstein-zelevinsky-quantum-cluster p.31
Convention: any field `k` and any unit `q` of `k` replace `ℚ(q)` and its indeterminate; the Cartan matrix with its symmetrizers is the Cartan datum, and the lattice of the `K_λ` with the simple roots `α_i = R.root i` is the lattice datum `R`; the comultiplication is the opposite (tensor factors exchanged) of that of Etingof–Gelaki–Nikshych–Ostrik, which is the instance of this library. -/
@[reducible]
noncomputable def bialgebraCop : Bialgebra k (Uq k q R) :=
  Bialgebra.ofAlgHom
    (lift (fun i => E k q R i ⊗ₜ[k] (1 : Uq k q R) + K k q R (R.root i) ⊗ₜ[k] E k q R i)
      (fun i => F k q R i ⊗ₜ[k] K k q R (-R.root i) + (1 : Uq k q R) ⊗ₜ[k] F k q R i)
      (fun μ => K k q R μ ⊗ₜ[k] K k q R μ)
      comulK_zero comulK_mul_comulK comulK_mul_comulOpE comulK_mul_comulOpF
      comulOpE_mul_comulOpF_sub (fun _ _ => comulOpE_mul_comulOpF_comm)
      (fun _ _ => qSerre_comulOpE) (fun _ _ => qSerre_comulOpF))
    (lift (fun _ => 0) (fun _ => 0) (fun _ => 1) rfl (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp [qSerre]) (by simp [qSerre]))
    comulOp_coassoc counit_rTensor_comulOp counit_lTensor_comulOp

end Uq

end QuantumGroup
