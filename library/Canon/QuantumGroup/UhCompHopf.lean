/-
The coproduct, the counit and the antipode of the h-adic quantum group of an invariant inner
product.
-/
import Canon.Lemmas.QuantumGroup.UhComp.Lift
import Canon.Hadic.Completion
import Canon.Lemmas.Hadic.Completion
import Canon.Lemmas.QuantumGroup.UhComp.Relations

/-!
# The coproduct, the counit and the antipode of the quantum group `UhComp`

For an invariant inner product `B` on the simple roots of a Cartan datum `C` the algebra
`QuantumGroup.UhComp k C B` is a topological Hopf algebra over `k⟦X⟧`; its coproduct takes
values in the completed tensor square.  The formulas make sense in the presentation
`QuantumGroup.UhComp.ofSeries k C t` of any family `t` of power series, with the parameter
`t_i = t (C.component i)` at the node `i`; there they are defined by the universal property of
the algebra, and the maps of `UhComp k C B` are those of the family `C.formConstant k B`.

## Main definitions

* `QuantumGroup.UhComp.comul`: the coproduct `Δ`, with `Δ(H_i) = H_i ⊗̂ 1 + 1 ⊗̂ H_i`,
  `Δ(E_i) = E_i ⊗̂ 1 + K_i ⊗̂ E_i` and `Δ(F_i) = F_i ⊗̂ K_i⁻¹ + 1 ⊗̂ F_i`.
* `QuantumGroup.UhComp.antipode`: the antipode `S`, which reverses products, with
  `S(H_i) = -H_i`, `S(E_i) = -K_i⁻¹ E_i` and `S(F_i) = -F_i K_i`.
* `QuantumGroup.UhComp.ofSeries.comul`, `QuantumGroup.UhComp.ofSeries.counit`,
  `QuantumGroup.UhComp.ofSeries.antipode`: the coproduct, the counit `ε`, which vanishes on the
  generators, and the antipode for a family of power series.
-/

open scoped TensorProduct

open PowerSeries

namespace QuantumGroup

variable {I : Type*}

namespace UhComp.ofSeries

variable (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : C.Component → k⟦X⟧)

/-- The value `E_i ⊗̂ 1 + K_i ⊗̂ E_i` of the coproduct on `E_i`. -/
noncomputable def comulE (i : I) : Hadic.completedTensor k (ofSeries k C t) (ofSeries k C t) :=
  Hadic.tmul k (E k C t i) 1 + Hadic.tmul k (K k C t i : ofSeries k C t) (E k C t i)

/-- The value `F_i ⊗̂ K_i⁻¹ + 1 ⊗̂ F_i` of the coproduct on `F_i`. -/
noncomputable def comulF (i : I) : Hadic.completedTensor k (ofSeries k C t) (ofSeries k C t) :=
  Hadic.tmul k (F k C t i) (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) +
    Hadic.tmul k 1 (F k C t i)

/-- The value `H_i ⊗̂ 1 + 1 ⊗̂ H_i` of the coproduct on `H_i`. -/
noncomputable def comulH (i : I) : Hadic.completedTensor k (ofSeries k C t) (ofSeries k C t) :=
  Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i)

/-- The values of the coproduct on the generators satisfy the defining relations. -/
theorem comul_relations :
    ∀ r ∈ relators k C t, UhB.preEval k (comulE k C t) (comulF k C t) (comulH k C t) r = 0 :=
  preEval_eq_zero_of_tensor (Hadic.toCompletion k (ofSeries k C t ⊗[k⟦X⟧] ofSeries k C t)) _ _ _
    (fun _ => (map_add _ _ _).symm) (fun _ => (map_add _ _ _).symm)
    (fun _ => (map_add _ _ _).symm)

/-- The coproduct on the algebra `UhComp.ofSeries k C t` of a family `t` of power series, with
values in the completed tensor square: the algebra map over `k⟦X⟧` with
`Δ(H_i) = H_i ⊗̂ 1 + 1 ⊗̂ H_i`, `Δ(E_i) = E_i ⊗̂ 1 + K_i ⊗̂ E_i` and
`Δ(F_i) = F_i ⊗̂ K_i⁻¹ + 1 ⊗̂ F_i`, where `K_i = e^{d_i t_i h H_i}` and `t_i` is the parameter of
the component of `i`.  For a constant family it is the coproduct of `UhB k C t`. -/
noncomputable def comul :
    ofSeries k C t →ₐ[k⟦X⟧] Hadic.completedTensor k (ofSeries k C t) (ofSeries k C t) :=
  lift k C t (comulE k C t) (comulF k C t) (comulH k C t) (comul_relations k C t)

/-- The values `0` of the counit on the generators satisfy the defining relations. -/
theorem counit_relations :
    ∀ r ∈ relators k C t,
      UhB.preEval k (fun _ : I => (0 : k⟦X⟧)) (fun _ => 0) (fun _ => 0) r = 0 :=
  preEval_eq_zero_of_relations _ _ _ (fun _ _ => rfl) (fun _ _ => by simp) (fun _ _ => by simp)
    (fun _ => by rw [UhB.cartanEval_zero_cartanSeries]; simp) (fun _ _ _ => rfl)
    (fun _ _ _ => by simp [qSerre]) (fun _ _ _ => by simp [qSerre])

/-- The counit `ε` of the algebra `UhComp.ofSeries k C t`: the algebra map over `k⟦X⟧` to
`k⟦X⟧` with `ε(E_i) = ε(F_i) = ε(H_i) = 0`.  It is the only algebra map to `k⟦X⟧`, and for a
constant family it is the counit of `UhB k C t`. -/
noncomputable def counit : ofSeries k C t →ₐ[k⟦X⟧] k⟦X⟧ :=
  lift k C t (fun _ => 0) (fun _ => 0) (fun _ => 0) (counit_relations k C t)

/-- The value `-K_i⁻¹ E_i` of the antipode on `E_i`, in the opposite algebra. -/
noncomputable def antipodeE (i : I) : (ofSeries k C t)ᵐᵒᵖ :=
  MulOpposite.op (-((((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) * E k C t i))

/-- The value `-F_i K_i` of the antipode on `F_i`, in the opposite algebra. -/
noncomputable def antipodeF (i : I) : (ofSeries k C t)ᵐᵒᵖ :=
  MulOpposite.op (-(F k C t i * (K k C t i : ofSeries k C t)))

/-- The value `-H_i` of the antipode on `H_i`, in the opposite algebra. -/
noncomputable def antipodeH (i : I) : (ofSeries k C t)ᵐᵒᵖ :=
  MulOpposite.op (-H k C t i)

/-- The values of the antipode on the generators satisfy the defining relations in the
opposite algebra. -/
theorem antipode_relations :
    ∀ r ∈ relators k C t,
      UhB.preEval k (antipodeE k C t) (antipodeF k C t) (antipodeH k C t) r = 0 :=
  preEval_eq_zero_of_antipode (fun _ => 1) _ _ _
    (fun _ => by rw [antipodeE, Units.val_one, one_smul])
    (fun _ => by rw [antipodeF, inv_one, Units.val_one, one_smul]) (fun _ => rfl)

/-- The antipode of the quantum group `UhComp.ofSeries` as an algebra map to the opposite algebra:
the map over `k⟦X⟧` that sends `E_i`, `F_i`, `H_i` to the classes of `-K_i⁻¹ E_i`, `-F_i K_i`,
`-H_i`. -/
noncomputable def antipodeHom : ofSeries k C t →ₐ[k⟦X⟧] (ofSeries k C t)ᵐᵒᵖ :=
  lift k C t (antipodeE k C t) (antipodeF k C t) (antipodeH k C t) (antipode_relations k C t)

/-- The antipode on the algebra `UhComp.ofSeries k C t` of a family `t` of power series: the
`k⟦X⟧`-linear map that sends `1` to `1`, reverses products, and has `S(E_i) = -K_i⁻¹ E_i`,
`S(F_i) = -F_i K_i` and `S(H_i) = -H_i`, where `K_i = e^{d_i t_i h H_i}` and `t_i` is the
parameter of the component of `i`.  For a constant family it is the antipode of `UhB k C t`. -/
noncomputable def antipode : ofSeries k C t →ₗ[k⟦X⟧] ofSeries k C t :=
  (MulOpposite.opLinearEquiv k⟦X⟧).symm.toLinearMap ∘ₗ (antipodeHom k C t).toLinearMap

end UhComp.ofSeries

namespace UhComp

variable (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (B : {B : I → I → k // (∀ i j, B i j = B j i) ∧
    (∀ i j, 2 * B i j = B i i * C.cartan i j) ∧ ∀ i, IsUnit (B i i)})

/-- The coproduct `Δ` of the h-adic quantum group `UhComp k C B` of an invariant inner product
`B`, with values in the completed tensor square: the continuous algebra map over `k⟦X⟧` with
`Δ(E_i) = E_i ⊗̂ 1 + K_i ⊗̂ E_i`, `Δ(F_i) = F_i ⊗̂ K_i⁻¹ + 1 ⊗̂ F_i` and
`Δ(H_i) = H_i ⊗̂ 1 + 1 ⊗̂ H_i`, where `K_i = e^{h (B i i / 4) H_i}`.  These are the formulas of
Habiro and Lê, whose `H_α` is `(B i i / 2) H i` and so is primitive as well, and whose
`K_α = e^{h H_α / 2}` is `K_i`.

See more: habiro-le-unified-simple-lie p.37
Convention: the quantum group is `UhComp k C B`, that of the source for any invariant inner product `(α_i, α_j) = B i j`; `H i` is the coroot, so `K_α = exp(h H_α / 2)` with `H_α = (B i i / 2) H i`. -/
noncomputable def comul :
    UhComp k C B →ₐ[k⟦X⟧] Hadic.completedTensor k (UhComp k C B) (UhComp k C B) :=
  ofSeries.comul k C (C.formConstant k B)

/-- The antipode `S` of the h-adic quantum group `UhComp k C B` of an invariant inner product
`B`: the `k⟦X⟧`-linear map that sends `1` to `1`, reverses products, and has
`S(E_i) = -K_i⁻¹ E_i`, `S(F_i) = -F_i K_i` and `S(H_i) = -H_i`, where
`K_i = e^{h (B i i / 4) H_i}`; so `S(H_α) = -H_α` for `H_α = (B i i / 2) H i`.

See more: habiro-le-unified-simple-lie p.37
Convention: the quantum group is `UhComp k C B`, that of the source for any invariant inner product `(α_i, α_j) = B i j`; `H i` is the coroot, so `K_α = exp(h H_α / 2)` with `H_α = (B i i / 2) H i`. -/
noncomputable def antipode : UhComp k C B →ₗ[k⟦X⟧] UhComp k C B :=
  ofSeries.antipode k C (C.formConstant k B)

end UhComp

end QuantumGroup
