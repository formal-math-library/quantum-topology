/-
The bar involution of the quantum group of `sl₂` over `ℚ(q)`.
-/
import Canon.QuantumGroup.BarField
import Canon.QuantumGroup.IntegralForm
import Canon.QuantumGroup.QuantumSlTwo
import Canon.Lemmas.QuantumGroup.QuantumSlTwo.Bar

/-!
# The bar involution `ψ` of `U_q(sl₂)`

Let `U` be the quantum group of `sl₂` over the field `ℚ(q)` of rational functions, with the
indeterminate `q` as parameter.  The field `ℚ(q)` has the involution `f ↦ f̄` that fixes `ℚ` and
sends `q` to `q⁻¹`.  The bar involution of `U` is the ring automorphism `ψ` that fixes `E` and
`F`, sends `K` to `K⁻¹`, and is antilinear: `ψ (f x) = f̄ ψ (x)`.

## Main definitions

* `QuantumGroup.QuantumSlTwo.barHom`: the ring endomorphism `ψ` of `U`, from the presentation.
* `QuantumGroup.QuantumSlTwo.barInvolution`: `ψ` as a ring automorphism of `U`.
-/

namespace QuantumGroup

namespace QuantumSlTwo

/-- The ring endomorphism `ψ` of the quantum group of `sl₂` over `ℚ(q)` that sends the generators
`E`, `F`, `K`, `K⁻¹` to `E`, `F`, `K⁻¹`, `K` and is semilinear along the bar involution
`ratFuncBar` of `ℚ(q)`. -/
noncomputable def barHom :
    QuantumSlTwo (genericParameter ℚ) →+* QuantumSlTwo (genericParameter ℚ) :=
  semilinearLift (genericParameter ℚ) ratFuncBar
    (E (genericParameter ℚ)) (F (genericParameter ℚ))
    (Kinv (genericParameter ℚ)) (K (genericParameter ℚ))
    (Kinv_mul_K _) (K_mul_Kinv _) bar_conj_E bar_conj_F bar_commutator

/-- The ring endomorphism `ψ` is its own inverse. -/
theorem barHom_barHom (x : QuantumSlTwo (genericParameter ℚ)) : barHom (barHom x) = x := by
  have h : barHom.comp barHom = RingHom.id (QuantumSlTwo (genericParameter ℚ)) :=
    ringHom_ext_of_semilinear (σ := RingHom.id (RatFunc ℚ))
      (fun c y => by simp [barHom, semilinearLift_smul]) (fun c y => by simp)
      (by simp [barHom]) (by simp [barHom]) (by simp [barHom])
  exact congrArg (fun f : QuantumSlTwo (genericParameter ℚ) →+* _ => f x) h

/-- The bar involution `ψ` of the quantum group `U = U_q(sl₂)` over the field `ℚ(q)` of rational
functions in an indeterminate `q`: the bijective ring homomorphism `U → U` with `ψ E = E`,
`ψ F = F` and `ψ K = K⁻¹` that is antilinear over `ℚ(q)`, that is `ψ (f • x) = f̄ • ψ x`, where
`f ↦ f̄` is the involution `QuantumGroup.ratFuncBar` of `ℚ(q)` that fixes `ℚ` and sends `q` to
`q⁻¹`.  It is the ring map `barHom`, which is its own inverse.

See more: lauda-categorification-quantum-sl2 p.9
Convention: `ℚ(q)` is `RatFunc ℚ`, the parameter is its indeterminate `QuantumGroup.genericParameter ℚ`, and `U` is `QuantumGroup.QuantumSlTwo` at this parameter, where the inverse of `K` is a fourth generator. -/
noncomputable def barInvolution :
    QuantumSlTwo (genericParameter ℚ) ≃+* QuantumSlTwo (genericParameter ℚ) :=
  RingEquiv.ofRingHom barHom barHom (RingHom.ext barHom_barHom) (RingHom.ext barHom_barHom)

end QuantumSlTwo

end QuantumGroup
