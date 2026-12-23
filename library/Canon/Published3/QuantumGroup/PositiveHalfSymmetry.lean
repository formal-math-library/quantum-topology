/-
Two symmetries of the positive half of a quantum group: the adjoint action of the torus, and the
antiautomorphism that fixes the generators.
-/
import Canon.Published3.QuantumGroup.PositiveHalf
import Canon.Lemmas.QuantumGroup.PBW.Rescaling
import Canon.Lemmas.QuantumGroup.SerreTwisted

/-!
# Symmetries of the positive half

Let `U⁺` be the positive half of a quantum group: the algebra presented by generators `θ_i` and
the quantum Serre relations.

## Main definitions

* `Published3.QuantumGroup.PositiveHalf.torusAct k q R μ`: the adjoint action of the torus element
  `K_μ` on `U⁺`, the automorphism `θ_i ↦ q ^ (μ, α_i) θ_i`.
* `Published3.QuantumGroup.PositiveHalf.sigma k q C`: the antiautomorphism of `U⁺` that fixes every
  generator `θ_i`.
-/

noncomputable section

namespace Published3.QuantumGroup.PositiveHalf

open _root_.QuantumGroup

variable {I Λ : Type*} [AddCommGroup Λ] (k : Type*) [Field k] (q : kˣ)

/-- The algebra map `θ_i ↦ g i`, for elements `g i` that satisfy the quantum Serre relations. -/
def lift (C : CartanDatum I) {B : Type*} [Ring B] [Algebra k B] (g : I → B)
    (hg : ∀ i j, i ≠ j → qSerre k (q ^ C.d i) (C.serreExp i j) (g i) (g j) = 0) :
    PositiveHalf k q C →ₐ[k] B :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k g, by
    rintro x y ⟨i, j, hij, rfl, rfl⟩
    rw [map_qSerre, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, map_zero, hg i j hij]⟩

theorem lift_theta (C : CartanDatum I) {B : Type*} [Ring B] [Algebra k B] (g : I → B) (hg) (i : I) :
    lift k q C g hg (theta k q C i) = g i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

variable {k q} in
theorem hom_ext {C : CartanDatum I} {B : Type*} [Ring B] [Algebra k B]
    {f g : PositiveHalf k q C →ₐ[k] B} (h : ∀ i, f (theta k q C i) = g (theta k q C i)) : f = g :=
  RingQuot.ringQuot_ext' k _ _ (FreeAlgebra.hom_ext (funext h))

theorem qSerre_theta {C : CartanDatum I} {i j : I} (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (theta k q C i) (theta k q C j) = 0 :=
  Uq.qSerre_serreGen hij

/-- The algebra map `θ_i ↦ q ^ (μ, α_i) θ_i`. -/
def torusActHom {C : CartanDatum I} (R : LatticeDatum C Λ) (μ : Λ) :
    PositiveHalf k q C →ₐ[k] PositiveHalf k q C :=
  lift k q C (fun i => ((q ^ R.pairing i μ : kˣ) : k) • theta k q C i) fun i j hij => by
    rw [qSerre_smul_smul, qSerre_theta k q hij, smul_zero]

theorem torusActHom_neg_comp {C : CartanDatum I} (R : LatticeDatum C Λ) (μ : Λ) :
    (torusActHom k q R (-μ)).comp (torusActHom k q R μ) = AlgHom.id k _ :=
  hom_ext fun i => by
    rw [AlgHom.comp_apply, torusActHom, torusActHom, lift_theta, map_smul, lift_theta, smul_smul,
      ← Units.val_mul, ← zpow_add, ← map_add, add_neg_cancel, map_zero, zpow_zero, Units.val_one,
      one_smul, AlgHom.id_apply]

/-- The adjoint action of the torus element `K_μ` on the positive half `U⁺` of a quantum group: the
automorphism of the algebra `U⁺` with `θ_i ↦ K_μ θ_i K_μ⁻¹ = q ^ (μ, α_i) θ_i`, where `(μ, α_i)` is
the pairing `R.pairing i μ` of `μ` with the simple root `α_i`.

See more: balagovic-kolb-universal-k-matrix p.12 -/
def torusAct {C : CartanDatum I} (R : LatticeDatum C Λ) (μ : Λ) :
    PositiveHalf k q C ≃ₐ[k] PositiveHalf k q C :=
  AlgEquiv.ofAlgHom (torusActHom k q R μ) (torusActHom k q R (-μ))
    (by simpa using torusActHom_neg_comp k q R (-μ)) (torusActHom_neg_comp k q R μ)

/-- The algebra map from `U⁺` to its opposite algebra that fixes the generators. -/
def sigmaHom (C : CartanDatum I) : PositiveHalf k q C →ₐ[k] (PositiveHalf k q C)ᵐᵒᵖ :=
  lift k q C (fun i => MulOpposite.op (theta k q C i)) fun _ _ hij =>
    qSerre_op_eq_zero _ _ (qSerre_theta k q hij)

theorem opComm_sigmaHom_comp (C : CartanDatum I) :
    (AlgHom.opComm (sigmaHom k q C)).comp (sigmaHom k q C) = AlgHom.id k _ :=
  hom_ext fun i => by
    change (sigmaHom k q C (sigmaHom k q C (theta k q C i)).unop).unop = _
    rw [sigmaHom, lift_theta, MulOpposite.unop_op, lift_theta, MulOpposite.unop_op, AlgHom.id_apply]

/-- The antiautomorphism `σ` of the positive half `U⁺` of a quantum group that fixes every
generator `θ_i`: the isomorphism of `k`-algebras from `U⁺` to the opposite algebra with
`σ (θ_i) = θ_i`.  So it is linear and reverses the order of the factors of a product,
`σ (θ_{i₁} θ_{i₂} ⋯ θ_{iₙ}) = θ_{iₙ} ⋯ θ_{i₂} θ_{i₁}`.

See more: khovanov-lauda-i p.45
Convention: over any field and at any unit `q`, where the source has an integral form over the Laurent polynomials in `q`; an antiautomorphism is written as an isomorphism to the opposite algebra. -/
def sigma (C : CartanDatum I) : PositiveHalf k q C ≃ₐ[k] (PositiveHalf k q C)ᵐᵒᵖ :=
  AlgEquiv.ofAlgHom (sigmaHom k q C) (AlgHom.opComm (sigmaHom k q C))
    (AlgHom.ext fun x => MulOpposite.unop_injective
      (DFunLike.congr_fun (opComm_sigmaHom_comp k q C) x.unop)) (opComm_sigmaHom_comp k q C)

end Published3.QuantumGroup.PositiveHalf

end
