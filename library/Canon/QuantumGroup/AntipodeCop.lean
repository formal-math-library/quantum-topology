/-
The antipode of Berenstein–Zelevinsky on the quantum group.
-/
import Canon.QuantumGroup.CoOpposite

/-!
# The antipode of `U_q(𝔤)` in the convention of Berenstein–Zelevinsky

Berenstein and Zelevinsky equip the algebra `QuantumGroup.Uq k q R` with the comultiplication
and the counit of `QuantumGroup.Uq.bialgebraCop`,

* `Δ E_i = E_i ⊗ 1 + K_{α_i} ⊗ E_i`, `Δ F_i = F_i ⊗ K_{-α_i} + 1 ⊗ F_i`, `Δ K_λ = K_λ ⊗ K_λ`,
* `ε E_i = ε F_i = 0`, `ε K_λ = 1`.

The antipode for them is the linear map that reverses products and has the values

* `S E_i = -K_{-α_i} E_i`, `S F_i = -F_i K_{α_i}`, `S K_λ = K_{-λ}`.

## Main definitions

* `QuantumGroup.Uq.antipodeCop k q R`: this antipode, a linear endomorphism of `U_q(𝔤)`.  It is
  the element of `QuantumGroup.Uq.uniqueAntipodeCop k q R`, which records that exactly one
  linear map reverses products, fixes `1`, has these values on the generators and satisfies the
  two antipode identities for the comultiplication and the counit of `Uq.bialgebraCop`.

The antipode of the instance `Uq.hopfAlgebra` of `Canon.QuantumGroup.Hopf` is another map: it
belongs to the comultiplication with the two tensor factors exchanged, and it is the inverse of
this one.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- Existence and uniqueness of the antipode of Berenstein–Zelevinsky on `U = U_q(𝔤)`: the
`k`-linear maps `S : U → U` such that

* `S (x * y) = S y * S x` for all `x`, `y`, and `S 1 = 1`;
* `S E_i = -K_{-α_i} E_i`, `S F_i = -F_i K_{α_i}` and `S K_λ = K_{-λ}`, where
  `K_{α_i} = K (R.root i)` and `K_{-α_i} = K (-R.root i)`;
* `∑ S(a₁) a₂ = ε(a) 1 = ∑ a₁ S(a₂)` for every `a`, where `Δ a = ∑ a₁ ⊗ a₂` is the
  comultiplication and `ε` the counit of the bialgebra structure `Uq.bialgebraCop`,

form a type with exactly one element.  That element is the algebra map from `U` to its opposite
algebra which the universal property `Uq.lift` gives for these values on the generators, read
as a linear map from `U` to `U`.  It is the only one because a linear map that reverses
products and fixes `1` is determined by its values on the generators. -/
@[reducible]
noncomputable def uniqueAntipodeCop :
    Unique { S : Uq k q R →ₗ[k] Uq k q R //
      (∀ x y, S (x * y) = S y * S x) ∧ S 1 = 1 ∧
      (∀ i, S (E k q R i) = -(K k q R (-R.root i) * E k q R i)) ∧
      (∀ i, S (F k q R i) = -(F k q R i * K k q R (R.root i))) ∧
      (∀ μ, S (K k q R μ) = K k q R (-μ)) ∧
      ∀ a,
        LinearMap.mul' k (Uq k q R) (S.rTensor (Uq k q R) ((bialgebraCop k q R).comul a)) =
            algebraMap k (Uq k q R) ((bialgebraCop k q R).counit a) ∧
          LinearMap.mul' k (Uq k q R) (S.lTensor (Uq k q R) ((bialgebraCop k q R).comul a)) =
            algebraMap k (Uq k q R) ((bialgebraCop k q R).counit a) } where
  default :=
    ⟨(MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ
        (lift (fun i => MulOpposite.op (-(K k q R (-R.root i) * E k q R i)))
          (fun i => MulOpposite.op (-(F k q R i * K k q R (R.root i))))
          (fun μ => MulOpposite.op (K k q R (-μ)))
          antipodeK_zero antipodeK_mul_antipodeK antipodeK_mul_antipodeOpE
          antipodeK_mul_antipodeOpF antipodeOpE_mul_antipodeOpF_sub
          (fun _ _ => antipodeOpE_mul_antipodeOpF_comm) (fun _ _ => qSerre_antipodeOpE)
          (fun _ _ => qSerre_antipodeOpF)).toLinearMap,
      fun x y => congrArg MulOpposite.unop (map_mul (antipodeOp k q R) x y),
      congrArg MulOpposite.unop (map_one (antipodeOp k q R)),
      fun i => congrArg MulOpposite.unop (antipodeOp_E i),
      fun i => congrArg MulOpposite.unop (antipodeOp_F i),
      fun μ => congrArg MulOpposite.unop (antipodeOp_K μ),
      fun a => ⟨antipodeOp_left a, antipodeOp_right a⟩⟩
  uniq := by
    rintro ⟨S, hmul, hone, hE, hF, hK, -⟩
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    induction x using induction_on with
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hone]
      exact congrArg (r • ·) (congrArg MulOpposite.unop (map_one (antipodeOp k q R))).symm
    | E i => exact (hE i).trans (congrArg MulOpposite.unop (antipodeOp_E i)).symm
    | F i => exact (hF i).trans (congrArg MulOpposite.unop (antipodeOp_F i)).symm
    | K μ => exact (hK μ).trans (congrArg MulOpposite.unop (antipodeOp_K μ)).symm
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | mul x y hx hy =>
      rw [hmul, hx, hy]
      exact (congrArg MulOpposite.unop (map_mul (antipodeOp k q R) x y)).symm

/-- The **antipode** of the quantized enveloping algebra `U = U_q(𝔤)` in the convention of
Berenstein–Zelevinsky: the `k`-linear map `S : U → U` that reverses products,
`S (x * y) = S y * S x` and `S 1 = 1`, and has the values

* `S E_i = -K_{-α_i} E_i`, `S F_i = -F_i K_{α_i}`, `S K_λ = K_{-λ}`

on the generators, where `K_{α_i} = K (R.root i)` and `K_{-α_i} = K (-R.root i)`.  It satisfies
`∑ S(a₁) a₂ = ε(a) 1 = ∑ a₁ S(a₂)` for the comultiplication `Δ a = ∑ a₁ ⊗ a₂` and the counit
`ε` of the bialgebra structure `Uq.bialgebraCop`.  It is the element of
`Uq.uniqueAntipodeCop`, the one linear map with these properties.

See more: berenstein-zelevinsky-quantum-cluster p.31
See more: berenstein-zelevinsky-quantum-cluster p.31
Convention: any field `k` and any unit `q` of `k` replace `ℚ(q)` and its indeterminate; the Cartan matrix with its symmetrizers is the Cartan datum, and the lattice of the `K_λ` with the simple roots `α_i = R.root i` is the lattice datum `R`; the comultiplication and the counit are those of Berenstein–Zelevinsky (`Uq.bialgebraCop`), the comultiplication being the opposite (tensor factors exchanged) of that of the instance of this library, whose antipode is the inverse of this map. -/
noncomputable def antipodeCop : Uq k q R →ₗ[k] Uq k q R :=
  (uniqueAntipodeCop k q R).default.1

end Uq

end QuantumGroup
