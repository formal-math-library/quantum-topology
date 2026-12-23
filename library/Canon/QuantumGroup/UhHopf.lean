/-
The coproduct and the antipode of the h-adic quantum group, with its counit.
-/
import Canon.QuantumGroup.UhHopf.Counit
import Canon.QuantumGroup.UhLift
import Canon.Hadic.Completion
import Canon.Lemmas.Hadic.Completion
import Canon.Lemmas.QuantumGroup.UhRelations

/-!
# The coproduct, the counit and the antipode of `U_h(𝔤)`

The algebra `QuantumGroup.UhB k C t` is a topological Hopf algebra over `k⟦X⟧`: its coproduct
takes values in the completed tensor square.  This file defines the coproduct and the antipode
by the universal property of `U_h(𝔤)`, as `Canon.QuantumGroup.UhHopf.Counit` does for the counit.

## Main definitions

* `QuantumGroup.UhB.comul`: the coproduct `Δ : U_h(𝔤) → U_h(𝔤) ⊗̂ U_h(𝔤)`, with
  `Δ(H_i) = H_i ⊗̂ 1 + 1 ⊗̂ H_i`, `Δ(E_i) = E_i ⊗̂ 1 + K_i ⊗̂ E_i` and
  `Δ(F_i) = F_i ⊗̂ K_i⁻¹ + 1 ⊗̂ F_i`.
* `QuantumGroup.UhB.antipode`: the antipode `S : U_h(𝔤) → U_h(𝔤)`, which reverses products, with
  `S(H_i) = -H_i`, `S(E_i) = -K_i⁻¹ E_i` and `S(F_i) = -F_i K_i`.
-/

open scoped TensorProduct

open PowerSeries

namespace QuantumGroup

variable {I : Type*}

namespace UhB

variable (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- The value `E_i ⊗̂ 1 + K_i ⊗̂ E_i` of the coproduct on `E_i`. -/
noncomputable def comulE (i : I) : Hadic.completedTensor k (UhB k C t) (UhB k C t) :=
  Hadic.tmul k (E k C t i) 1 + Hadic.tmul k (K k C t i : UhB k C t) (E k C t i)

/-- The value `F_i ⊗̂ K_i⁻¹ + 1 ⊗̂ F_i` of the coproduct on `F_i`. -/
noncomputable def comulF (i : I) : Hadic.completedTensor k (UhB k C t) (UhB k C t) :=
  Hadic.tmul k (F k C t i) (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) +
    Hadic.tmul k 1 (F k C t i)

/-- The value `H_i ⊗̂ 1 + 1 ⊗̂ H_i` of the coproduct on `H_i`. -/
noncomputable def comulH (i : I) : Hadic.completedTensor k (UhB k C t) (UhB k C t) :=
  Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i)

/-- The values of the coproduct on the generators satisfy the defining relations. -/
theorem comul_relations :
    ∀ r ∈ relators k t C, preEval k (comulE k C t) (comulF k C t) (comulH k C t) r = 0 :=
  preEval_eq_zero_of_tensor (Hadic.toCompletion k (UhB k C t ⊗[k⟦X⟧] UhB k C t)) _ _ _
    (fun _ => (map_add _ _ _).symm) (fun _ => (map_add _ _ _).symm)
    (fun _ => (map_add _ _ _).symm)

/-- The coproduct `Δ : U_h(𝔤) → U_h(𝔤) ⊗̂ U_h(𝔤)` of the h-adic quantum group, with values in
the completed tensor square: the algebra map over `k⟦X⟧` with
`Δ(H_i) = H_i ⊗̂ 1 + 1 ⊗̂ H_i`, `Δ(E_i) = E_i ⊗̂ 1 + K_i ⊗̂ E_i` and
`Δ(F_i) = F_i ⊗̂ K_i⁻¹ + 1 ⊗̂ F_i`.

See more: habiro-le-unified-simple-lie p.37
See more: lyubashenko-invariants-mcg p.4
Convention: Habiro–Lê's formulas at `t = 1/2` (`K_α = e^{h H_α / 2}`); at `t = -1`, where `K_i = e^{-d_i h H_i}` is the inverse of Lyubashenko's `e^{h d_i H_i}`, they are his `Δ E_i = E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`, `Δ F_i = F_i ⊗ K_i + 1 ⊗ F_i`. -/
noncomputable def comul : UhB k C t →ₐ[k⟦X⟧] Hadic.completedTensor k (UhB k C t) (UhB k C t) :=
  lift k C t (comulE k C t) (comulF k C t) (comulH k C t) (comul_relations k C t)

/-- The value `-K_i⁻¹ E_i` of the antipode on `E_i`, in the opposite algebra. -/
noncomputable def antipodeE (i : I) : (UhB k C t)ᵐᵒᵖ :=
  MulOpposite.op (-((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i))

/-- The value `-F_i K_i` of the antipode on `F_i`, in the opposite algebra. -/
noncomputable def antipodeF (i : I) : (UhB k C t)ᵐᵒᵖ :=
  MulOpposite.op (-(F k C t i * (K k C t i : UhB k C t)))

/-- The value `-H_i` of the antipode on `H_i`, in the opposite algebra. -/
noncomputable def antipodeH (i : I) : (UhB k C t)ᵐᵒᵖ :=
  MulOpposite.op (-H k C t i)

/-- The values of the antipode on the generators satisfy the defining relations in the
opposite algebra. -/
theorem antipode_relations :
    ∀ r ∈ relators k t C,
      preEval k (antipodeE k C t) (antipodeF k C t) (antipodeH k C t) r = 0 :=
  preEval_eq_zero_of_antipode (fun _ => 1) _ _ _
    (fun _ => by rw [antipodeE, Units.val_one, one_smul])
    (fun _ => by rw [antipodeF, inv_one, Units.val_one, one_smul]) (fun _ => rfl)

/-- The antipode of `U_h(𝔤)` as an algebra map to the opposite algebra: the map over `k⟦X⟧`
that sends `E_i`, `F_i`, `H_i` to the classes of `-K_i⁻¹ E_i`, `-F_i K_i`, `-H_i`. -/
noncomputable def antipodeHom : UhB k C t →ₐ[k⟦X⟧] (UhB k C t)ᵐᵒᵖ :=
  lift k C t (antipodeE k C t) (antipodeF k C t) (antipodeH k C t) (antipode_relations k C t)

/-- The antipode `S : U_h(𝔤) → U_h(𝔤)` of the h-adic quantum group: the `k⟦X⟧`-linear map that
sends `1` to `1`, reverses products, and has `S(E_i) = -K_i⁻¹ E_i`, `S(F_i) = -F_i K_i` and
`S(H_i) = -H_i`.

See more: habiro-le-unified-simple-lie p.37 -/
noncomputable def antipode : UhB k C t →ₗ[k⟦X⟧] UhB k C t :=
  (MulOpposite.opLinearEquiv k⟦X⟧).symm.toLinearMap ∘ₗ (antipodeHom k C t).toLinearMap

end UhB

end QuantumGroup
