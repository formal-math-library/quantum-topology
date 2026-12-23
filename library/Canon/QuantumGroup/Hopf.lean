/-
The Hopf algebra structure of the quantum group.
-/
import Canon.QuantumGroup.Basic
import Canon.Lemmas.QuantumGroup.Hopf
import Canon.Lemmas.QuantumGroup.HopfUnique
import Canon.Lemmas.Hopf.AntipodeUnique

/-!
# The Hopf algebra `U_q(𝔤)`

The Drinfeld–Jimbo quantum group `QuantumGroup.Uq k q R` is a Hopf algebra, in exactly one way
with the standard values of the coproduct, the counit and the antipode on the generators.

## Main definitions

* `QuantumGroup.Uq.hopfAlgebra k q R`: the Hopf algebra structure.  Its coproduct, counit and
  antipode are the algebra maps (to the tensor square, to the ground field, to the opposite
  algebra) given on the generators, through the universal property `Uq.lift`, by

  * `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`, `Δ K_μ = K_μ ⊗ K_μ`;
  * `ε E_i = 0`, `ε F_i = 0`, `ε K_μ = 1`;
  * `S E_i = -E_i K_i⁻¹`, `S F_i = -K_i F_i`, `S K_μ = K_(-μ)`.

  It is the element of `QuantumGroup.Uq.uniqueHopfAlgebra k q R`, which records that the Hopf
  algebra structures on the algebra `U_q(𝔤)` with these values on the generators form a type
  with exactly one element.

* the instance `HopfAlgebra k (Uq k q R)` given by it.

The three maps are the maps `Uq.comul`, `Uq.counit` and `Uq.antipode` of
`Canon.Lemmas.QuantumGroup.Hopf`; that the values respect the defining relations of `U_q(𝔤)` is
proved in `Canon.Lemmas.QuantumGroup.HopfRelations`, the Hopf algebra axioms in
`Canon.Lemmas.QuantumGroup.Hopf`, and the uniqueness in `Canon.Lemmas.QuantumGroup.HopfUnique`
and `Canon.Lemmas.Hopf.AntipodeUnique`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- Existence and uniqueness of the Hopf algebra structure of `U_q(𝔤)`: the Hopf algebra
structures `H` on `U_q(𝔤)` over `k` whose algebra structure is the given one and whose
coproduct, counit and antipode have the values

* `Δ K_μ = K_μ ⊗ K_μ`, `ε K_μ = 1`, `S K_μ = K_(-μ)` for every `μ`,
* `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`,
* `ε E_i = 0`, `ε F_i = 0`, `S E_i = -E_i K_i⁻¹`, `S F_i = -K_i F_i` for every `i`,

where `K_i = K (R.root i)` and `K_i⁻¹ = K (-R.root i)`, form a type with exactly one element.
That element is built from the algebra maps that the universal property `Uq.lift` gives for
these values: the coproduct to the tensor square, the counit to `k`, and the antipode to the
opposite algebra.  It is the only one because the coproduct and the counit of a bialgebra are
algebra maps, which are determined by their values on the generators, and a bialgebra has at
most one antipode. -/
@[reducible]
noncomputable def uniqueHopfAlgebra :
    Unique { H : HopfAlgebra k (Uq k q R) //
      H.toAlgebra = Uq.instAlgebra k q R ∧
        letI := H.toAlgebra
        (∀ μ : Λ, H.comul (K k q R μ) = K k q R μ ⊗ₜ[k] K k q R μ ∧
          H.counit (K k q R μ) = 1 ∧ H.antipode (K k q R μ) = K k q R (-μ)) ∧
        ∀ i : I,
          H.comul (E k q R i) =
            E k q R i ⊗ₜ[k] K k q R (R.root i) + (1 : Uq k q R) ⊗ₜ[k] E k q R i ∧
          H.comul (F k q R i) =
            F k q R i ⊗ₜ[k] (1 : Uq k q R) + K k q R (-R.root i) ⊗ₜ[k] F k q R i ∧
          H.counit (E k q R i) = 0 ∧ H.counit (F k q R i) = 0 ∧
          H.antipode (E k q R i) = -(E k q R i * K k q R (-R.root i)) ∧
          H.antipode (F k q R i) = -(K k q R (R.root i) * F k q R i) } where
  default :=
    ⟨{ Bialgebra.ofAlgHom
        (lift (fun i => E k q R i ⊗ₜ[k] K k q R (R.root i) + (1 : Uq k q R) ⊗ₜ[k] E k q R i)
          (fun i => F k q R i ⊗ₜ[k] (1 : Uq k q R) + K k q R (-R.root i) ⊗ₜ[k] F k q R i)
          (fun μ => K k q R μ ⊗ₜ[k] K k q R μ)
          comulK_zero comulK_mul_comulK comulK_mul_comulE comulK_mul_comulF
          comulE_mul_comulF_sub (fun _ _ => comulE_mul_comulF_comm)
          (fun _ _ => qSerre_comulE) (fun _ _ => qSerre_comulF))
        (lift (fun _ => 0) (fun _ => 0) (fun _ => 1) rfl (by simp) (by simp) (by simp) (by simp)
          (by simp) (by simp [qSerre]) (by simp [qSerre]))
        comul_coassoc counit_rTensor counit_lTensor with
      antipode := Hopf.antiHomLinear
        (lift (fun i => MulOpposite.op (-(E k q R i * K k q R (-R.root i))))
          (fun i => MulOpposite.op (-(K k q R (R.root i) * F k q R i)))
          (fun μ => MulOpposite.op (K k q R (-μ)))
          antipodeK_zero antipodeK_mul_antipodeK antipodeK_mul_antipodeE antipodeK_mul_antipodeF
          antipodeE_mul_antipodeF_sub (fun _ _ => antipodeE_mul_antipodeF_comm)
          (fun _ _ => qSerre_antipodeE) (fun _ _ => qSerre_antipodeF))
      mul_antipode_rTensor_comul := LinearMap.ext antipode_left
      mul_antipode_lTensor_comul := LinearMap.ext antipode_right },
      rfl,
      fun μ => ⟨lift_K .., lift_K .., congrArg MulOpposite.unop (lift_K ..)⟩,
      fun i => ⟨lift_E .., lift_F .., lift_E .., lift_F ..,
        congrArg MulOpposite.unop (lift_E ..), congrArg MulOpposite.unop (lift_F ..)⟩⟩
  uniq := by
    rintro ⟨H, hA, hK, hEF⟩
    refine Subtype.ext (Hopf.hopfAlgebra_ext ?_)
    cases H with | @mk s l r =>
    cases s with | @mk B S =>
    cases B with | @mk alg coalg b1 b2 b3 b4 =>
    have hA' : alg = Uq.instAlgebra k q R := hA
    subst hA'
    exact bialgebra_mk_eq_ofAlgHom_lift (fun i => (hEF i).1) (fun i => (hEF i).2.1)
      (fun μ => (hK μ).1) (fun i => (hEF i).2.2.1) (fun i => (hEF i).2.2.2.1) (fun μ => (hK μ).2.1)

/-- The Hopf algebra structure of the quantum group `U_q(𝔤)`, on top of its algebra structure:
the one Hopf algebra structure on this algebra for which

* the coproduct has the values `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`
  and `Δ K_μ = K_μ ⊗ K_μ`;
* the counit has the values `ε E_i = ε F_i = 0` and `ε K_μ = 1`;
* the antipode has the values `S E_i = -E_i K_i⁻¹`, `S F_i = -K_i F_i` and `S K_μ = K_(-μ)`.

Here `K_i = K (R.root i)` and `K_i⁻¹ = K (-R.root i)`.  It is the element of
`Uq.uniqueHopfAlgebra`, whose coproduct and counit are algebra maps and whose antipode is a
linear map that reverses products, all three given by the universal property of `U_q(𝔤)`.

See more: egno-tensor-categories p.120
Convention: the coproduct of Etingof–Gelaki–Nikshych–Ostrik, Theorem 5.7.2, with `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`; other authors use the opposite coproduct, or exchange `K_i` and `K_i⁻¹`; the torus part is any `K_μ`, `μ : Λ`, the source's being the root lattice with `K_i = K (root i)`. -/
@[reducible]
noncomputable def hopfAlgebra : HopfAlgebra k (Uq k q R) :=
  (uniqueHopfAlgebra k q R).default.1

/-- The quantum group `U_q(𝔤)` is a Hopf algebra, with the structure `Uq.hopfAlgebra`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra k (Uq k q R) :=
  hopfAlgebra k q R

end Uq

end QuantumGroup
