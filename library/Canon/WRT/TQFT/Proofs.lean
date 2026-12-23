/-
The topological quantum field theory of Blanchet, Habegger, Masbaum and Vogel: proof.
-/
import Canon.Bridge.Proofs.BHMV.FormClause
import Canon.Bridge.Proofs.BHMV.HandlebodyQuotient
import Canon.Bridge.Proofs.BHMV.StateSpaceEquiv
import Canon.Bridge.Proofs.BHMV.TheoryTransport
import Canon.WRT.TQFT.Statements

/-!
# The quantum field theory derived from the Kauffman bracket: proof

* `WRT.exists_tqft_proved`: the theorem of Blanchet, Habegger, Masbaum and Vogel.
-/

open scoped Manifold ContDiff TensorProduct
open BordismB

noncomputable section

namespace WRT

/-- The topological quantum field theory of Blanchet, Habegger, Masbaum and Vogel.

Route: the universal construction of the other part of the library, `Canon.exists_bhmv_tqft_proved`, in which
weights and Lagrangians stand for the `p₁`-structures of the published proof. Its route names the
surgery presentations, Kirby's theorem (in `Canon.ClosedOrientedManifold.exists_pairFunctional`),
the surgery axiom (`Canon.WeightedBordism.vector_mem_linkSpan_of_isSurgeryAlong`) and the tensor
property of that proof. Extended bordisms with links of bands go to linked bordisms with links of
curves and vectors (`BordismB.ExtendedBordismB.toLinked`), gluings to composites
(`BordismB.ExtendedBordismB.IsGluing.toLinked_comp_isEquivalent`). On components the invariants of
pairs agree (`WRT.isPairValue_toOther`, `WRT.exists_isPairValue`), so the values of `θ_p` agree
(`WRT.existsUnique_isExtendedValue`) and the state spaces are isomorphic (`WRT.stateSpaceEquiv`);
along this isomorphism the theory (`WRT.exists_extendedLinkTQFT_of_linkedFieldTheory`), the
quotients of the skein modules of handlebodies
(`BordismB.ExtendedBordismB.exists_surjective_vector_of_isHandlebody`) and the form
(`WRT.exists_form_of_equiv`) are carried here. -/
theorem exists_tqft_proved (p : ℕ) (hp : 3 ≤ p) (A : ℂˣ) (hA : orderOf A = 2 * p) :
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
            B (StateSpace.mk p A M₁ L₁) (StateSpace.mk p A M₂ L₂) = z := by
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * p) :=
    IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
  obtain ⟨huniq, htqft⟩ := Canon.exists_bhmv_tqft_proved p hp A hA'
  choose θ hθ hθu using huniq
  obtain ⟨hfin, ⟨F, hmap, hunit, -, hjoin, -⟩, hquot, hform⟩ := htqft θ hθ
  let e := stateSpaceEquiv hp hA' hθ
  have he : ∀ (S E : ExtendedSurface) [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S)
      (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier),
      e S (StateSpace.mk p A M L) = Canon.bhmvSpace.vector θ (M.toLinked L).withEmptySource :=
    fun _ _ _ M L => stateSpaceEquiv_mk hp hA' hθ M L
  have hvalue : ∀ (E E' : ExtendedSurface) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
      (X : ExtendedBordismB E E') (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) (z : ℂ),
      IsExtendedValue p A X L z → θ (X.toLinked L).withEmptySource.withEmptyTarget = z :=
    fun _ _ _ _ _ _ _ hz => (hz.eq_thetaValue hp hA' hθ).symm
  refine ⟨fun E E' _ _ X L => existsUnique_isExtendedValue hp hA' X L,
    fun S => have := hfin S.toOther; Module.Finite.equiv (e S).symm,
    exists_extendedLinkTQFT_of_linkedFieldTheory p A (fun h => thetaValue_congr hp hA' hθ h) e he
      (fun E _ X L z hz => hvalue E _ X L z hz) F hmap hunit hjoin,
    fun S E _ H g hg => ?_,
    fun S => exists_form_of_equiv (fun _ _ h => thetaValue_congr hp hA' hθ h)
      hvalue (e S) (fun E _ M L => he S E M L) (hform S.toOther)⟩
  obtain ⟨f, hf, hfmk⟩ := H.exists_surjective_vector_of_isHandlebody hquot hg
  refine ⟨(e S).symm.toLinearMap.comp f, (e S).symm.surjective.comp hf, fun L => ?_⟩
  rw [LinearMap.comp_apply, hfmk, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq]
  exact (he S E H L).symm

end WRT
