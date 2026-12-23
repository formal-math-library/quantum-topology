import Canon.Hadic.Completion
import Canon.Lemmas.SharedLemmasB.HadicSlTwo.Weights
import Canon.Lemmas.Hadic.ModuleAction
import Canon.Lemmas.RepresentationRing.Coproduct
import Canon.RepresentationTheory.QuantumGroup.SlTwo.RepresentationRing.Irreducible

/-!
# The tensor product of representations of `U_h(sl₂)`

The coproduct `Δ` of `U_h(sl₂)`, with values in the completed tensor square, makes the tensor
product over `ℚ⟦h⟧` of two finite-dimensional representations a representation.

## Main definitions

* `ComparisonTheorems.RepresentationRing.comul`: the coproduct `Δ`.
* `ComparisonTheorems.RepresentationRing.tensor`: the representation `V ⊗ W`.
-/

noncomputable section

open PowerSeries TensorProduct QuantumSl2

universe u v

namespace ComparisonTheorems.RepresentationRing

/-- The values of the coproduct on `H`, `E` and `F`. -/
def comulGen : Fin 1 × Generator → Hadic.completedTensor ℚ Uh Uh
  | (_, .H) => Hadic.tmul ℚ (gen 0 .H) 1 + Hadic.tmul ℚ 1 (gen 0 .H)
  | (_, .E) => Hadic.tmul ℚ (gen 0 .E) 1 + Hadic.tmul ℚ (K 0) (gen 0 .E)
  | (_, .F) => Hadic.tmul ℚ (gen 0 .F) (Kinv 0) + Hadic.tmul ℚ 1 (gen 0 .F)

/-- The values of the coproduct on `H`, `E` and `F` satisfy the relations of `U_h(sl₂)`. -/
theorem evalSeries_comulGen : ∀ r ∈ relations 1, TensorPower.evalSeries comulGen r = 0 :=
  evalSeries_eq_zero_of_comul (Hadic.inl ℚ Uh Uh) (Hadic.inr ℚ Uh Uh)
    (fun x y => (Hadic.inl_mul_inr ℚ x y).trans (Hadic.inr_mul_inl ℚ x y).symm) _ rfl
    (by rw [Hadic.inl_mul_inr]; rfl) (by rw [Hadic.inl_mul_inr]; rfl)

/-- The coproduct `Δ : U_h → U_h ⊗̂ U_h` of `U_h = U_h(sl₂)`: the map of algebras over `ℚ⟦h⟧` with
`Δ(H) = H ⊗ 1 + 1 ⊗ H`, `Δ(E) = E ⊗ 1 + K ⊗ E` and `Δ(F) = F ⊗ K⁻¹ + 1 ⊗ F`.

See more: habiro-unified-wrt p.8 -/
def comul : Uh →ₐ[ℚ⟦X⟧] Hadic.completedTensor ℚ Uh Uh :=
  TensorPower.lift comulGen evalSeries_comulGen

/-- The tensor product `V ⊗ W` over `ℚ⟦h⟧` of two finite-dimensional representations of
`U_h(sl₂)`.  The algebra acts through the coproduct: `a ⊗ b` acts by `v ⊗ w ↦ a v ⊗ b w`, this
extends to the completed tensor square, and `x` acts as `Δ(x)` does.

See more: habiro-le-unified-simple-lie p.15
See more: standard textbooks -/
def tensor (V : FinRep.{u}) (W : FinRep.{v}) : FinRep.{max u v} :=
  ofAlgHom ((Hadic.completionLift ℚ (Hadic.tensorEnd ℚ V W)).comp comul)

end ComparisonTheorems.RepresentationRing

end
