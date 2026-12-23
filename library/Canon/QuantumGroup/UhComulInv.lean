/-
The coproduct of the h-adic quantum group in the convention with `K_i⁻¹` in the coproduct of `E_i`.
-/
import Canon.QuantumGroup.UhHopf

/-!
# The coproduct of `U_h(𝔤)` with `Δ E_i = E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`

The h-adic quantum group `QuantumGroup.UhB k C t` has two coproducts in the literature, which
differ by the exchange of `K_i` and `K_i⁻¹`.  The file `Canon.QuantumGroup.UhHopf` has the one
with `Δ E_i = E_i ⊗̂ 1 + K_i ⊗̂ E_i`.  This file has the other one, which is Lyubashenko's for
`K_i = e^{h d_i H_i}`: the algebra at the parameter `t` and the algebra at `-t` have the same
relations and inverse elements `K_i`, and the coproduct here is the coproduct of the algebra at
`-t` read in the algebra at `t`.

## Main definitions

* `QuantumGroup.UhB.comulInv`: the coproduct `Δ : U_h(𝔤) → U_h(𝔤) ⊗̂ U_h(𝔤)` with
  `Δ(H_i) = H_i ⊗̂ 1 + 1 ⊗̂ H_i`, `Δ(E_i) = E_i ⊗̂ 1 + K_i⁻¹ ⊗̂ E_i` and
  `Δ(F_i) = F_i ⊗̂ K_i + 1 ⊗̂ F_i`.
-/

open scoped TensorProduct

open PowerSeries

namespace QuantumGroup

variable {I : Type*}

namespace UhB

variable (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- The value `E_i ⊗̂ 1 + K_i⁻¹ ⊗̂ E_i` of the coproduct `comulInv` on `E_i`. -/
noncomputable def comulInvE (i : I) : Hadic.completedTensor k (UhB k C t) (UhB k C t) :=
  Hadic.tmul k (E k C t i) 1 +
    Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (E k C t i)

/-- The value `F_i ⊗̂ K_i + 1 ⊗̂ F_i` of the coproduct `comulInv` on `F_i`. -/
noncomputable def comulInvF (i : I) : Hadic.completedTensor k (UhB k C t) (UhB k C t) :=
  Hadic.tmul k (F k C t i) (K k C t i : UhB k C t) + Hadic.tmul k 1 (F k C t i)

/-- The values `E_i ⊗̂ 1 + K_i⁻¹ ⊗̂ E_i`, `F_i ⊗̂ K_i + 1 ⊗̂ F_i` and `H_i ⊗̂ 1 + 1 ⊗̂ H_i` satisfy
the defining relations of `U_h(𝔤)`. -/
theorem comulInv_relations :
    ∀ r ∈ relators k t C, preEval k (comulInvE k C t) (comulInvF k C t) (comulH k C t) r = 0 :=
  preEval_eq_zero_of_tensor_inv (Hadic.toCompletion k (UhB k C t ⊗[k⟦X⟧] UhB k C t)) _ _ _
    (fun _ => (map_add _ _ _).symm) (fun _ => (map_add _ _ _).symm)
    (fun _ => (map_add _ _ _).symm)

/-- The coproduct `Δ : U_h(𝔤) → U_h(𝔤) ⊗̂ U_h(𝔤)` of the h-adic quantum group **in the convention
of Lyubashenko**, with values in the completed tensor square: the algebra map over `k⟦X⟧` with

* `Δ(H_i) = H_i ⊗̂ 1 + 1 ⊗̂ H_i`,
* `Δ(E_i) = E_i ⊗̂ 1 + K_i⁻¹ ⊗̂ E_i`,
* `Δ(F_i) = F_i ⊗̂ K_i + 1 ⊗̂ F_i`,

where `K_i = e^{d_i t h H_i}` is the unit `UhB.K k C t i`; at the parameter `t = 1` it is
`K_i = e^{h d_i H_i}`.  These values determine the map, because the generators `H_i`, `E_i`, `F_i`
generate the algebra topologically.  With the counit of `U_h(𝔤)` it makes `U_h(𝔤)` a topological
Hopf algebra, whose antipode has `S(E_i) = -K_i E_i`, `S(F_i) = -F_i K_i⁻¹`, `S(H_i) = -H_i`.
It differs from `UhB.comul`, which has `K_i` where this has `K_i⁻¹`.

See more: lyubashenko-invariants-mcg p.4
Convention: the algebra is `UhB k C t` for any commutative `ℚ`-algebra `k`, Cartan datum `C` and parameter `t`, with `q = e^{t h}`; the source's case is `k = ℂ`, a datum of finite type and `t = 1`, where `K_i = e^{h d_i H_i}`. Tensor products are completed in the `h`-adic topology. The `H_i` are the coroot generators, `[H_i, E_j] = a_ij E_j`. -/
noncomputable def comulInv :
    UhB k C t →ₐ[k⟦X⟧] Hadic.completedTensor k (UhB k C t) (UhB k C t) :=
  lift k C t (comulInvE k C t) (comulInvF k C t) (comulH k C t) (comulInv_relations k C t)

end UhB

end QuantumGroup
