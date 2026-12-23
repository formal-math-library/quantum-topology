/-
The topological quantum field theory of Blanchet, Habegger, Masbaum and Vogel: statement.
-/
import Canon.WRT.TQFT
import Canon.Bordism.ExtendedTQFT
import Canon.Skein.Module
import Canon.Manifold3.Handlebody
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.GroupTheory.OrderOfElement

/-!
# The quantum field theory derived from the Kauffman bracket

* `WRT.exists_tqft`: the invariant `θ_p` of closed extended 3-manifolds with framed links is
  well defined, and the universal construction applied to it gives a topological quantum field
  theory `V_p` with framed links (`BordismB.ExtendedLinkTQFT`), a symmetric monoidal functor from
  extended bordisms with framed links to complex vector spaces of finite dimension, with the
  properties (1) to (4) of the theorem of Blanchet, Habegger, Masbaum and Vogel as stated by
  Detcherry, Kalfagianni and Yang.
-/

open scoped Manifold ContDiff TensorProduct
open BordismB

namespace WRT

/-- The topological quantum field theory of Blanchet, Habegger, Masbaum and Vogel.

Let `p ≥ 3` and let `A` be a complex root of unity of order `2p`.  Surfaces and 3-manifolds are
framed as the extended surfaces and extended bordisms of Walker; `θ_p` is the relation
`WRT.IsExtendedValue p A`, and `V_p(S)` is `WRT.StateSpace p A S`, with the vectors
`[M, L] = WRT.StateSpace.mk p A M L` of the 3-manifolds `M` with boundary `S` and the framed
links `L` in them.  The case `p = 2r` is the theory `Z_r` and the case `p = r` odd is the theory
`Z'_r`.

* Every closed extended 3-manifold with a framed link has exactly one value `θ_p`.
* `V_p(S)` has finite dimension.
* The spaces `V_p(S)` carry a topological quantum field theory `Z` with framed links, a symmetric
  monoidal functor on extended bordisms with framed links, in which the map of `(W, L_W)` sends
  `[M, L_M]` to `[M ∪ W, L_M ∪ L_W]`, the isomorphism `V_p(S) ⊗ V_p(S') ≅ V_p(S ⊔ S')` sends
  `[M, L] ⊗ [M', L']` to `[M ⊔ M', L ⊔ L']`, and the isomorphism `V_p(∅) ≅ ℂ` sends the vector
  of a closed `(X, L)` to `θ_p(X, L)`.
* If the manifold of `H` is a handlebody, then `L ↦ [H, L]` induces a surjective linear map from
  the Kauffman bracket skein module of `H` onto `V_p(S)`.
* There is a sesquilinear form on `V_p(S)` with
  `⟨[M₁, L₁], [M₂, L₂]⟩ = θ_p(M₁ ∪_S (-M₂), L₁ ∪ L₂)`.

Catalogue: qt-thm-reshetikhin-turaev-tqft
First proved or stated (we believe): Reshetikhin, Turaev (1991), Invariants of 3-manifolds via link polynomials and quantum groups; Kirby, Melvin (1991), The 3-manifold invariants of Witten and Reshetikhin-Turaev for sl(2,C); Blanchet, Habegger, Masbaum, Vogel (1995), Topological quantum field theories derived from the Kauffman bracket.
See more: ohtsuki-problems-invariants p.121
Convention: sources differ on the structure fixing the framing anomaly: a `p1`-structure, or Walker's form with the signature cocycle, taken here: a Lagrangian subspace on each surface, an integer weight on each 3-manifold; a closed 3-manifold is an extended bordism between surfaces without points. -/
theorem exists_tqft (p : ℕ) (hp : 3 ≤ p) (A : ℂˣ) (hA : orderOf A = 2 * p) :
    (∀ (E E' : ExtendedSurface) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
        (X : ExtendedBordismB E E') (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier),
        ∃! z : ℂ, IsExtendedValue p A X L z) ∧
    (∀ S : ExtendedSurface, Module.Finite ℂ (StateSpace p A S)) ∧
    (∃ Z : ExtendedLinkTQFT (StateSpace p A),
      (∀ (S S' : ExtendedSurface) (W : ExtendedBordismB S S')
          (LW : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier) (E : ExtendedSurface)
          [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S)
          (LM : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) (X : ExtendedBordismB E S')
          (LX : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
          (j₁ : M.toBordismB.carrier → X.toBordismB.carrier)
          (j₂ : W.toBordismB.carrier → X.toBordismB.carrier),
          M.IsGluing W X j₁ j₂ →
          (LX : Set X.toBordismB.carrier) =
            j₁ '' (LM : Set M.toBordismB.carrier) ∪ j₂ '' (LW : Set W.toBordismB.carrier) →
          Z.linkMap W LW (StateSpace.mk p A M LM) = StateSpace.mk p A X LX) ∧
      (∀ (S S' E E' : ExtendedSurface) [IsEmpty E.surface.carrier]
          [IsEmpty E'.surface.carrier] (M : ExtendedBordismB E S)
          (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) (M' : ExtendedBordismB E' S')
          (L' : Skein.FramedLink (𝓡∂ (2 + 1)) M'.toBordismB.carrier)
          (L'' : Skein.FramedLink (𝓡∂ (2 + 1)) (M.sum M').toBordismB.carrier),
          (L'' : Set (M.sum M').toBordismB.carrier) =
            Sum.inl '' (L : Set M.toBordismB.carrier) ∪
              Sum.inr '' (L' : Set M'.toBordismB.carrier) →
          Z.tensor S S' (StateSpace.mk p A M L ⊗ₜ[ℂ] StateSpace.mk p A M' L') =
            StateSpace.mk p A (M.sum M') L'') ∧
      ∀ (E : ExtendedSurface) [IsEmpty E.surface.carrier]
        (X : ExtendedBordismB E ExtendedSurface.empty)
        (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) (z : ℂ),
        IsExtendedValue p A X L z → Z.unit (StateSpace.mk p A X L) = z) ∧
    (∀ (S E : ExtendedSurface) [IsEmpty E.surface.carrier] (H : ExtendedBordismB E S) (g : ℕ),
      Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody g) →
      ∃ f : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ] StateSpace p A S,
        Function.Surjective f ∧
        ∀ L : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier,
          f (Skein.SkeinModule.mk H.toBordismB.orientation ℂ A L) = StateSpace.mk p A H L) ∧
    ∀ S : ExtendedSurface,
      ∃ B : StateSpace p A S →ₗ[ℂ] StateSpace p A S →ₗ⋆[ℂ] ℂ,
        ∀ (E₁ E₂ : ExtendedSurface) [IsEmpty E₁.surface.carrier] [IsEmpty E₂.surface.carrier]
          (M₁ : ExtendedBordismB E₁ S) (L₁ : Skein.FramedLink (𝓡∂ (2 + 1)) M₁.toBordismB.carrier)
          (M₂ : ExtendedBordismB E₂ S) (L₂ : Skein.FramedLink (𝓡∂ (2 + 1)) M₂.toBordismB.carrier)
          (X : ExtendedBordismB E₁ E₂) (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
          (j₁ : M₁.toBordismB.carrier → X.toBordismB.carrier)
          (j₂ : M₂.toBordismB.carrier → X.toBordismB.carrier),
          M₁.IsGluing M₂.reverse X j₁ j₂ →
          (L : Set X.toBordismB.carrier) =
            j₁ '' (L₁ : Set M₁.toBordismB.carrier) ∪ j₂ '' (L₂ : Set M₂.toBordismB.carrier) →
          ∀ z : ℂ, IsExtendedValue p A X L z →
            B (StateSpace.mk p A M₁ L₁) (StateSpace.mk p A M₂ L₂) = z :=
  sorry

end WRT
