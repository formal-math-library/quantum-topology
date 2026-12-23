/-
The developing pair of a hyperbolic structure for another universal covering, followed by an
isometry.
-/
import Canon.Hyperbolic.DevelopingPair
import Canon.Lemmas.Links2.Covering.Equivariant

/-!
# Transport of a developing pair

The developing map of a hyperbolic structure on a 3-manifold depends on the choice of the universal
covering and of the first chart. Another choice of the chart composes it with an isometry `g` of
hyperbolic 3-space and conjugates the holonomy by `g`. For the universal covering `H³ → H³/Γ` of a
hyperbolic manifold, an isometry `g` also identifies the covering with that of the conjugate group
`g Γ g⁻¹`.

## Main definitions

* `Published2.DevelopingTransport.transport P e' f φ hf he g`: the hyperbolic structure of `P` with
  the developing map `g ∘ P.dev ∘ f⁻¹`, for an isomorphism `f` onto another universal covering.
-/

open Topology Hyperbolic

noncomputable section

namespace Published2.DevelopingTransport

variable {X E E' Γ Γ' : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace E']
  [Group Γ] [Group Γ'] [MulAction Γ E] [MulAction Γ' E']

/-- The **transport of a developing pair** to another universal covering, followed by an isometry.
Let `P` be a hyperbolic structure on `X` with a developing map `dev` on the universal covering `E`
of `X`, whose covering transformations are those of `Γ`. Let `f` be an isomorphism of `E` onto
another covering `E'` of `X` with the group `Γ'`: a homeomorphism over `X` that carries the action
of an element `γ` to that of `φ γ`. Let `g` be an isometry of hyperbolic 3-space. Then
`g ∘ dev ∘ f⁻¹` is a developing map of the same hyperbolic structure on `E'`, and its holonomy is
`φ γ ↦ g (hol γ) g⁻¹`.

For `E = E' = H³`, a group `Γ` of isometries, its conjugate `Γ' = g Γ g⁻¹` and `f = g` this makes
a developing pair for the conjugate group from one for `Γ`.

See more: purcell-hyperbolic-knot-theory p.64 ; purcell-hyperbolic-knot-theory p.65
Convention: of the `(G, X)`-structures of the source the hyperbolic ones on 3-manifolds, as in `Hyperbolic.DevelopingPair`; `G` is the group of all isometries, orientation-preserving or not. -/
def transport {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E} (P : DevelopingPair e)
    (e' : X ≃ₜ MulAction.orbitRel.Quotient Γ' E') (f : E ≃ₜ E') (φ : Γ ≃* Γ')
    (hf : ∀ γ p, f (γ • p) = φ γ • f p)
    (he : ∀ p, e'.symm (Quotient.mk _ (f p)) = e.symm (Quotient.mk _ p))
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) : DevelopingPair e' where
  toHyperbolicStructure := P.toHyperbolicStructure
  isQuotientCoveringMap := by
    have h : Quotient.mk (MulAction.orbitRel Γ' E') =
        e' ∘ ((fun p => e.symm (Quotient.mk _ p)) ∘ f.symm) := funext fun p' => by
      rw [Function.comp_apply, Function.comp_apply, ← he, f.apply_symm_apply, e'.apply_symm_apply]
    rw [h]
    exact (isQuotientCoveringMap_comp_symm P.isQuotientCoveringMap_proj f φ hf).homeomorph_comp e'
  simplyConnectedSpace := by
    have := P.simplyConnectedSpace
    exact f.symm.toHomotopyEquiv.simplyConnectedSpace
  dev p := g (P.dev (f.symm p))
  hol := (MulAut.conj g).toMonoidHom.comp (P.hol.comp φ.symm.toMonoidHom)
  dev_eventuallyEq ψ hψ p hp := by
    have h : ∀ q, e'.symm (Quotient.mk _ q) = e.symm (Quotient.mk _ (f.symm q)) := fun q => by
      rw [← he, f.apply_symm_apply]
    rw [h] at hp
    obtain ⟨k, hk⟩ := P.dev_eventuallyEq ψ hψ (f.symm p) hp
    exact ⟨g * k, (f.symm.continuous.continuousAt.eventually hk).mono fun q hq => by
      rw [h, hq, IsometryEquiv.mul_apply]⟩
  dev_apply γ p := by
    show _ = (g * P.hol (φ.symm γ) * g⁻¹) (g (P.dev (f.symm p)))
    rw [symm_smul f φ hf, P.dev_apply, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
      IsometryEquiv.inv_apply_self]

end Published2.DevelopingTransport
