import Canon.Skein.Bigon
import Canon.Skein.GluedModule

/-!
# The coaction of a boundary edge on the stated skein algebra

A bigon cut off from a surface along an arc parallel to a boundary edge leaves a copy of the
surface.  So the splitting homomorphism of the arc makes the stated skein algebra of the surface a
comodule over that of the bigon.

## Main definitions

* `Published2.StatedSkein.IsLeftCoaction φ β K e Δ`: the homomorphism `Δ` is the left coaction of
  the boundary edge `e`.
-/

open scoped Manifold ContDiff TensorProduct
open Set Skein

universe u

namespace Published2.StatedSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {B S : Type u} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {b : Manifold.Orientation I B} {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {r : Rˣ}

/-- The homomorphism of algebras `Δ` is the **left coaction of the boundary edge** `e` on the stated
skein algebra of the surface `S`, with values in its tensor product with the algebra of a bigon `B`,
a surface which `φ` identifies with the standard bigon.

The surface is cut, along an arc parallel to `e`, into a bigon and the rest.  The bigon is embedded
by `β`, with its left edge on `e`.  The rest is a copy of `S`, the image of `K 1` for a proper
isotopy `K` of `S` in itself that starts at the identity and moves no other edge off the boundary.
Then `Δ` is the splitting homomorphism `θ` of this cut, followed by the identification `F` of the
stated skein algebra of the disjoint union of `B` and `S` with the tensor product.

See more: costantino-le-stated-skein p.29
See more: costantino-le-stated-skein p.20
Convention: the cut is given by `β` and `K`; the isotopy makes the identification of the rest with `S` the canonical one of the source. -/
def IsLeftCoaction (φ : B ≃ₘ^∞⟮I, (𝓡∂ 1).prod 𝓘(ℝ, ℝ)⟯ (Icc (0 : ℝ) 1 × ℝ)) (β : B → S)
    (K : Icc (0 : ℝ) 1 → S → S) (e : Set S)
    (Δ : StatedSkein o R r →ₐ[R] StatedSkein b R r ⊗[R] StatedSkein o R r) : Prop :=
  b.Preserves Bigon.orientation φ ∧ β '' (φ ⁻¹' {z | (z.1 : ℝ) = 0}) = e ∧
    K 0 = id ∧ Topology.IsClosedEmbedding (fun p : Icc (0 : ℝ) 1 × S => (p.1, K p.1 p.2)) ∧
    (∀ t, MapsTo (K t) (I.boundary S \ e) (I.boundary S)) ∧
    ∃ (θ : StatedSkein o R r →ₐ[R] StatedSkein (b.sum o) R r)
      (F : StatedSkein (b.sum o) R r →ₗ[R] StatedSkein b R r ⊗[R] StatedSkein o R r),
      IsSplittingHom (Sum.inl '' (φ ⁻¹' {z | (z.1 : ℝ) = 1})) (Sum.inr '' e) (Sum.elim β (K 1)) θ ∧
      (∀ T T₁ T₂, IsGluedModule.IsPart Sum.inl T T₁ → IsGluedModule.IsPart Sum.inr T T₂ →
        F (.mk (b.sum o) R r T) = .mk b R r T₁ ⊗ₜ .mk o R r T₂) ∧
      ∀ x, Δ x = F (θ x)

end Published2.StatedSkein
