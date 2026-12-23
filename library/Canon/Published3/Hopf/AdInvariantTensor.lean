/-
The adjoint action on the completed tensor powers of a topological Hopf algebra.
-/
import Canon.Hadic.Core
import Canon.Lemmas.Hadic.ModuleAction

/-!
# Ad-invariant elements of completed tensor powers

A topological Hopf algebra `A` over `k⟦X⟧` acts on itself by the adjoint action
`x ▷ y = ∑ x₁ y S(x₂)`, hence through its coproduct on the completed tensor powers `A^{⊗̂ n}`. The
universal invariant of a bottom tangle with `n` components is an element of `A^{⊗̂ n}` on which `A`
acts by its counit.

## Main definitions

* `Published3.TopologicalHopf.adjointPower`: the adjoint action on `A^{⊗̂ n}`.
* `Published3.TopologicalHopf.IsAdInvariant`: the elements on which `A` acts by its counit.
-/

namespace Published3.TopologicalHopf

open PowerSeries TensorProduct

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The algebra map `a ↦ 1 ⊗ ⋯ ⊗ a ⊗ ⋯ ⊗ 1` into the factor `i` of `A^{⊗̂ n}`. -/
noncomputable def leg {n : ℕ} (i : Fin n) : A →ₐ[k⟦X⟧] Hadic.completedPower k A n :=
  (Hadic.toCompletion k _).comp (PiTensorProduct.singleAlgHom (A := fun _ : Fin n => A) i)

variable (Δ : A →ₐ[k⟦X⟧] Hadic.completedTensor k A A) (ε : A →ₐ[k⟦X⟧] k⟦X⟧) (S : A →ₗ[k⟦X⟧] A)

/-- The endomorphisms of a completed tensor power are separated and complete. -/
instance isAdicComplete_end (n : ℕ) :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (Module.End k⟦X⟧ (Hadic.completedPower k A n)) :=
  Hadic.isAdicComplete_linearMap X

/-- The convolution product `x ↦ ∑ f(x₁) g(x₂)`, with `Δ x = ∑ x₁ ⊗ x₂`, of two linear maps to an
algebra that is separated and complete. -/
noncomputable def convolution {E : Type*} [Ring E] [Algebra k⟦X⟧ E]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) E] (f g : A →ₗ[k⟦X⟧] E) : A →ₗ[k⟦X⟧] E :=
  Hadic.completionLinearLift k (LinearMap.mul' k⟦X⟧ E ∘ₗ TensorProduct.map f g) ∘ₗ Δ.toLinearMap

/-- The adjoint action in the factor `i` of `A^{⊗̂ n}`: the element `x` sends `z` to `∑ a z b`,
where `a` and `b` are `x₁` and `S(x₂)` in the factor `i`. -/
noncomputable def adjointLeg {n : ℕ} (i : Fin n) :
    A →ₗ[k⟦X⟧] Module.End k⟦X⟧ (Hadic.completedPower k A n) :=
  convolution k Δ (E := Module.End k⟦X⟧ (Hadic.completedPower k A n))
    (LinearMap.mul k⟦X⟧ (Hadic.completedPower k A n) ∘ₗ (leg k i).toLinearMap)
    ((LinearMap.mul k⟦X⟧ (Hadic.completedPower k A n)).flip ∘ₗ (leg k i).toLinearMap ∘ₗ S)

/-- The **adjoint action** of a topological Hopf algebra `A` on its completed tensor power
`A^{⊗̂ n}`: the element `x` sends `z₁ ⊗ ⋯ ⊗ zₙ` to `∑ (x₁ ▷ z₁) ⊗ ⋯ ⊗ (xₙ ▷ zₙ)`, where
`x ▷ y = ∑ x₁ y S(x₂)`.

See more: habiro-le-unified-simple-lie p.18
Convention: the coproduct `Δ`, the counit `ε` and the antipode `S` are plain data; the axioms of a topological Hopf algebra are not part of the definition. -/
noncomputable def adjointPower (n : ℕ) :
    A →ₗ[k⟦X⟧] Module.End k⟦X⟧ (Hadic.completedPower k A n) :=
  (List.ofFn fun i : Fin n => adjointLeg k Δ S i).foldr
    (convolution k Δ (E := Module.End k⟦X⟧ (Hadic.completedPower k A n)))
    (Algebra.linearMap k⟦X⟧ _ ∘ₗ ε.toLinearMap)

/-- The element `z` of the completed tensor power `A^{⊗̂ n}` of a topological Hopf algebra `A` is
**ad-invariant**: `A` acts on it by the counit, `x ▷ z = ε(x) z` for every `x` in `A`.

See more: habiro-le-unified-simple-lie p.18
Convention: the coproduct `Δ`, the counit `ε` and the antipode `S` are plain data; the axioms of a topological Hopf algebra are not part of the definition. -/
def IsAdInvariant {n : ℕ} (z : Hadic.completedPower k A n) : Prop :=
  ∀ x : A, adjointPower k Δ ε S n x z = ε x • z

end Published3.TopologicalHopf
