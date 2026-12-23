import Canon.Other.Proofs.Skein.QuantumTrace.GluingEmbedding
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Gluing maps of quantum tori are injective

If every edge of the glued surface has an edge of a piece over it, pulling exponents back is
injective, and so is the gluing map, as it carries a basis injectively into a basis.
-/

open scoped TensorProduct

namespace Canon.BasedQuantumTorus

variable {R : Type*} [CommRing R] {ι κ κ₁ κ₂ : Type*}
  [Fintype ι] [Fintype κ] [Fintype κ₁] [Fintype κ₂]
  {u u' u₁ u₂ : Rˣ} {L : Matrix ι ι ℤ} {L' : Matrix κ κ ℤ} {L₁ : Matrix κ₁ κ₁ ℤ}
  {L₂ : Matrix κ₂ κ₂ ℤ}

/-- A linear map that carries a basis injectively into a basis is injective. -/
private theorem injective_of_basis {M N α β : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (b : Module.Basis α R M) (c : Module.Basis β R N) (f : α → β)
    (hf : Function.Injective f) (g : M →ₗ[R] N) (h : ∀ a, g (b a) = c (f a)) :
    Function.Injective g := by
  have e : c.repr.toLinearMap ∘ₗ g = Finsupp.lmapDomain R R f ∘ₗ b.repr.toLinearMap :=
    b.ext fun a => by simp [h]
  refine Function.Injective.of_comp (f := c.repr) ?_
  have := congrArg (fun φ : M →ₗ[R] β →₀ R => (φ : M → β →₀ R)) e
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Finsupp.coe_lmapDomain] at this
  rw [this]
  exact (Finsupp.mapDomain_injective hf).comp b.repr.injective

/-- The gluing map of a self-gluing is injective when every edge has an edge over it. -/
theorem injective_gluingMap {π : κ → ι} (hπ : Function.Surjective π) :
    Function.Injective (gluingMap u L u' L' π) :=
  injective_of_basis (basis u L) (basis u' L') _ hπ.injective_comp_right _ fun a => by simp

/-- The gluing map into two pieces is injective when every edge has an edge over it. -/
theorem injective_gluingMapTensor {π₁ : κ₁ → ι} {π₂ : κ₂ → ι}
    (hπ : Function.Surjective (Sum.elim π₁ π₂)) :
    Function.Injective (gluingMapTensor u L u₁ L₁ u₂ L₂ π₁ π₂) :=
  injective_of_basis (basis u L) ((basis u₁ L₁).tensorProduct (basis u₂ L₂))
    (fun a : ι → ℤ => (a ∘ π₁, a ∘ π₂))
    (fun a b hab => funext fun i => by
      obtain ⟨j | j, rfl⟩ := hπ i
      · exact congr_fun (congr_arg Prod.fst hab) j
      · exact congr_fun (congr_arg Prod.snd hab) j)
    _ fun a => by simp [Module.Basis.tensorProduct_apply]

end Canon.BasedQuantumTorus
