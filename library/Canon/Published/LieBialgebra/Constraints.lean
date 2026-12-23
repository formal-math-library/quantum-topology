/-
The constraints of the Drinfeld category of Drinfeld–Yetter modules.
-/
import Canon.Lemmas.DrinfeldCategory.AssociatorEval
import Canon.Lemmas.FormalHom.Basic
import Canon.Published.LieBialgebra.DrinfeldYetter

/-!
# The constraints of the Drinfeld category

The Drinfeld–Yetter modules over a Lie bialgebra, with the series in `ħ` of their morphisms, form a
braided monoidal category for every Drinfeld associator `Φ`: the associativity constraint is
`Φ(ħ Ω₁₂, ħ Ω₂₃)` and the braiding is the flip after `exp(ħ Ω / 2)`, with `Ω` the operator
`DrinfeldYetterModule.casimir`. Here are the series of linear maps; a sequence `f` of linear maps
stands for the series `∑ fₙ ħⁿ`.

## Main definitions

* `Published.LieBialgebra.DrinfeldYetterModule.associatorSeries`: the series `Φ(ħ Ω₁₂, ħ Ω₂₃)`.
* `Published.LieBialgebra.DrinfeldYetterModule.assocHom`, `assocInv`: the associativity constraint
  and its inverse.
* `Published.LieBialgebra.DrinfeldYetterModule.braidHom`, `braidInv`: the braiding and its inverse.
-/

noncomputable section

open FormalHom TensorProduct

namespace Published.LieBialgebra.DrinfeldYetterModule

variable {R L U V W : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [LieRingModule L U] [LieModule R L U]
  [LieRingModule L V] [LieModule R L V] [LieRingModule L W] [LieModule R L W] {B : LieBialgebra R L}

section Associator

variable (Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))) (K : DrinfeldYetterModule B U)
  (M : DrinfeldYetterModule B V) (N : DrinfeldYetterModule B W)

/-- The operator `Ω₁₂` on a tensor product `U ⊗ (V ⊗ W)`: the operator `Ω` of the first two
factors. -/
def casimirOneTwo (W : Type*) [AddCommGroup W] [Module R W] : Module.End R (U ⊗[R] (V ⊗[R] W)) :=
  (TensorProduct.assoc R U V W).conj ((K.casimir M).rTensor W)

/-- The operator `Ω₂₃` on a tensor product `U ⊗ (V ⊗ W)`: the operator `Ω` of the last two
factors. -/
def casimirTwoThree (U : Type*) [AddCommGroup U] [Module R U] : Module.End R (U ⊗[R] (V ⊗[R] W)) :=
  (M.casimir N).lTensor U

/-- The value `Φ(ħ Ω₁₂, ħ Ω₂₃)` of an associator `Φ`, a series in two noncommuting variables, on a
tensor product `U ⊗ (V ⊗ W)` of three Drinfeld–Yetter modules.

See more: etingof-kazhdan-quantization-lie-bialgebras p.6
See more: etingof-kazhdan-quantization-lie-bialgebras p.28 -/
def associatorSeries : PowerSeries (Module.End R (U ⊗[R] (V ⊗[R] W))) :=
  Associator.eval Φ (casimirOneTwo K M W) (casimirTwoThree M N U)

/-- The associativity constraint `(U ⊗ V) ⊗ W → U ⊗ (V ⊗ W)` of the Drinfeld category of an
associator `Φ`: the usual one, followed by `Φ(ħ Ω₁₂, ħ Ω₂₃)`.

See more: etingof-kazhdan-quantization-lie-bialgebras p.6
See more: etingof-kazhdan-quantization-lie-bialgebras p.28 -/
def assocHom : ℕ → ((U ⊗[R] V) ⊗[R] W →ₗ[R] U ⊗[R] (V ⊗[R] W)) :=
  comp (ofSeries (associatorSeries Φ K M N)) (const (TensorProduct.assoc R U V W).toLinearMap)

/-- The inverse `U ⊗ (V ⊗ W) → (U ⊗ V) ⊗ W` of the associativity constraint of the Drinfeld category
of an associator `Φ`: as `Φ(B, A)` is inverse to `Φ(A, B)`, it is `Φ(ħ Ω₂₃, ħ Ω₁₂)`, followed by the
inverse of the usual constraint.

See more: etingof-kazhdan-quantization-lie-bialgebras p.6
See more: etingof-kazhdan-quantization-lie-bialgebras p.28 -/
def assocInv : ℕ → (U ⊗[R] (V ⊗[R] W) →ₗ[R] (U ⊗[R] V) ⊗[R] W) :=
  comp (const (TensorProduct.assoc R U V W).symm.toLinearMap)
    (ofSeries (Associator.eval Φ (casimirTwoThree M N U) (casimirOneTwo K M W)))

variable {Φ} [Algebra ℚ R] {μ : R} (hΦ : Associator.IsDrinfeldAssociator μ Φ)

include hΦ in
/-- The two series are inverse to each other. -/
theorem assocInv_comp_assocHom :
    comp (assocInv Φ K M N) (assocHom Φ K M N) = const LinearMap.id := by
  rw [assocInv, assocHom, associatorSeries, FormalHom.comp_assoc,
    ← FormalHom.comp_assoc (ofSeries _) (ofSeries _), ← ofSeries_mul, hΦ.eval_swap_mul,
    ofSeries_one, const_id_comp, const_comp_const, LinearEquiv.symm_comp]

include hΦ in
/-- The two series are inverse to each other. -/
theorem assocHom_comp_assocInv :
    comp (assocHom Φ K M N) (assocInv Φ K M N) = const LinearMap.id := by
  rw [assocInv, assocHom, associatorSeries, FormalHom.comp_assoc,
    ← FormalHom.comp_assoc (const _) (const _), const_comp_const, LinearEquiv.comp_symm,
    const_id_comp, ← ofSeries_mul, hΦ.eval_swap_mul, ofSeries_one]

end Associator

section Braiding

variable [Algebra ℚ R] (M : DrinfeldYetterModule B V) (N : DrinfeldYetterModule B W)

/-- The braiding `V ⊗ W → W ⊗ V` of the Drinfeld category: `exp(ħ Ω / 2)`, followed by the flip.

See more: etingof-kazhdan-quantization-lie-bialgebras p.6
See more: etingof-kazhdan-quantization-lie-bialgebras p.28 -/
def braidHom : ℕ → (V ⊗[R] W →ₗ[R] W ⊗[R] V) :=
  comp (const (TensorProduct.comm R V W).toLinearMap)
    (ofSeries (PowerSeries.halfExp R (M.casimir N : Module.End R (V ⊗[R] W))))

/-- The inverse `W ⊗ V → V ⊗ W` of the braiding of the Drinfeld category: the flip, followed by
`exp(-ħ Ω / 2)`.

See more: etingof-kazhdan-quantization-lie-bialgebras p.28 -/
def braidInv : ℕ → (W ⊗[R] V →ₗ[R] V ⊗[R] W) :=
  comp (ofSeries (PowerSeries.halfExp R (-M.casimir N : Module.End R (V ⊗[R] W))))
    (const (TensorProduct.comm R V W).symm.toLinearMap)

/-- The two series are inverse to each other. -/
theorem braidInv_comp_braidHom :
    comp (braidInv M N) (braidHom M N) = const LinearMap.id := by
  rw [braidInv, braidHom, FormalHom.comp_assoc, ← FormalHom.comp_assoc (const _) (const _),
    const_comp_const, LinearEquiv.symm_comp, const_id_comp, ← ofSeries_mul,
    PowerSeries.halfExp_neg_mul, ofSeries_one]

/-- The two series are inverse to each other. -/
theorem braidHom_comp_braidInv :
    comp (braidHom M N) (braidInv M N) = const LinearMap.id := by
  rw [braidInv, braidHom, FormalHom.comp_assoc, ← FormalHom.comp_assoc (ofSeries _) (ofSeries _),
    ← ofSeries_mul, PowerSeries.halfExp_mul_neg, ofSeries_one, const_id_comp, const_comp_const,
    LinearEquiv.comp_symm]

end Braiding

end Published.LieBialgebra.DrinfeldYetterModule
