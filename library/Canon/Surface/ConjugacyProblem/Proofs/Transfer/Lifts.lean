/-
Homeomorphisms of a marked surface lifted to a simply connected covering.
-/
import Canon.Other.Proofs.Lemmas.Topology.EquivariantLift
import Canon.Surface.ConjugacyProblem.Proofs.Lengths.DeckClass
import Canon.Surface.CutSystem.Action.Proofs.CurveHomotopy

/-!
# Lifts of homeomorphisms

Every homeomorphism lifts to a simply connected covering, the end of an isotopy from the identity
to one which commutes with the deck transformations.  By the Dehn-Nielsen-Baer theorem each
automorphism of the deck group of a marked surface is, up to an inner one, the action of a lift
of a diffeomorphism.

## Main results

* `NormalSurfaces.Conjugacy.exists_commuting_lift`: the lift of the end of an isotopy.
* `NormalSurfaces.Conjugacy.exists_twisted_lift`: the lift realising an automorphism.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Function Topology Canon Surface
open scoped Manifold ContDiff unitInterval
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → X}

/-- A homeomorphism lifts to a homeomorphism sending a given point to any point over its image. -/
theorem exists_homeomorph_lift (hp : IsCoveringMap p) (J : X ≃ₜ X) {e₀ e₁ : E}
    (h : p e₁ = J (p e₀)) : ∃ H : E ≃ₜ E, (∀ e, p (H e) = J (p e)) ∧ H e₀ = e₁ := by
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨fun e => J (p e), J.continuous.comp hp.continuous⟩ e₀ e₁ h
  obtain ⟨F', ⟨hF'0, hF'⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨fun e => J.symm (p e), J.symm.continuous.comp hp.continuous⟩ e₁ e₀
    (by show p e₀ = J.symm (p e₁); rw [h, J.symm_apply_apply])
  have hFp : ∀ e, p (F e) = J (p e) := congrFun hF
  have hF'p : ∀ e, p (F' e) = J.symm (p e) := congrFun hF'
  have hl := hp.eq_of_comp_eq (F'.continuous.comp F.continuous) continuous_id
    (funext fun e => show p (F' (F e)) = p e by rw [hF'p, hFp, J.symm_apply_apply]) e₀
    (show F' (F e₀) = e₀ by rw [hF0, hF'0])
  have hr := hp.eq_of_comp_eq (F.continuous.comp F'.continuous) continuous_id
    (funext fun e => show p (F (F' e)) = p e by rw [hFp, hF'p, J.apply_symm_apply]) e₁
    (show F (F' e₁) = e₁ by rw [hF'0, hF0])
  exact ⟨{ toFun := F
           invFun := F'
           left_inv := congrFun hl
           right_inv := congrFun hr
           continuous_toFun := F.continuous
           continuous_invFun := F'.continuous }, hFp, hF0⟩

/-- The end of an isotopy from the identity has a lift commuting with the deck transformations. -/
theorem exists_commuting_lift (hp : IsCoveringMap p) {G : I → X ≃ₜ X}
    (hG : Continuous fun q : I × X => G q.1 q.2) (h0 : G 0 = Homeomorph.refl X) :
    ∃ K : E ≃ₜ E, (∀ e, p (K e) = G 1 (p e)) ∧
      ∀ (g : Canon.deckTransformations p) e, K (g • e) = g • K e := by
  obtain ⟨K, -, hK, -⟩ := exists_isEquivariantLift_homotopy hp ⟨fun q => G q.1 q.2, hG⟩
    fun x => by simp [h0]
  obtain ⟨e₀⟩ : Nonempty E := inferInstance
  obtain ⟨H, hH, hH0⟩ := exists_homeomorph_lift hp (G 1) ((hK 1).proj_apply e₀)
  have heq : (fun e => K (1, e)) = H :=
    hp.eq_of_comp_eq (hK 1).continuous H.continuous
      (funext fun e => ((hK 1).proj_apply e).trans (hH e).symm) e₀ hH0.symm
  refine ⟨H, hH, fun g e => ?_⟩
  rw [← heq]
  exact (hK 1).comm g.1 g.1.continuous g.2 e

/-- **Twisted lifts.**  Each automorphism of the deck group over a marked surface is, up to an
inner one, the action of a lift of a diffeomorphism. -/
theorem exists_twisted_lift {G : ℕ} (M : MarkedSurface G) {q : E → M.carrier}
    (hq : IsCoveringMap q) (β : MulAut (Canon.deckTransformations q)) :
    ∃ (g₀ : Canon.deckTransformations q) (Φ : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier) (H : E ≃ₜ E),
      (∀ e, q (H e) = Φ (q e)) ∧ ∀ g e, H (g • e) = (g₀ * β g * g₀⁻¹) • H e := by
  obtain ⟨e₀⟩ : Nonempty E := inferInstance
  obtain ⟨D, Ψ₀, hD, hchar⟩ := hq.exists_deck_mulEquiv_fundamentalGroup e₀
  have heq : Canon.deckTransformations q = D := by
    ext φ
    rw [hD]
    exact ⟨fun h => funext h, fun h => congrFun h⟩
  let Ψ : Canon.deckTransformations q ≃* FundamentalGroup.Concat M.carrier (q e₀) :=
    (MulEquiv.subgroupCongr heq).trans Ψ₀
  have hΨ : ∀ (g : Canon.deckTransformations q) (γ : Path e₀ (g.1 e₀)),
      Ψ g = FundamentalGroup.Concat.mk ((γ.map hq.continuous).cast rfl (g.2 e₀).symm) :=
    fun g γ => MulOpposite.unop_injective
      (hchar (MulEquiv.subgroupCongr heq g) γ _ fun t => rfl)
  obtain ⟨f, hf, c, hc⟩ := (toOuterMulAut_surjective_proved (by have := M.two_le; omega)
    M.isOfType (q e₀)).1 ((Ψ.symm.trans β).trans Ψ)
  obtain ⟨F, hF, hF0⟩ := exists_homeomorph_lift hq f (e₀ := e₀) (e₁ := e₀) hf.symm
  have hcomm : ∀ g e, F (g • e) = ((Ψ.symm c)⁻¹ * β g * Ψ.symm c) • F e := by
    intro g
    obtain ⟨h, hh⟩ := exists_deckTransformation_apply_eq hq
      (show q (F (g • e₀)) = q e₀ by rw [hF, show q (g • e₀) = q e₀ from g.2 e₀, hf])
    let γ : Path e₀ (g.1 e₀) := PathConnectedSpace.somePath _ _
    let δ : Path e₀ (h.1 e₀) := (γ.map F.continuous).cast hF0.symm hh
    have hmk : Ψ h = FundamentalGroup.Concat.mk
        (((((γ.map hq.continuous).cast rfl (g.2 e₀).symm)).map f.continuous).cast hf.symm
          hf.symm) := by
      rw [hΨ h δ]
      congr 1
      ext t
      exact hF (γ t)
    have key := hc ((γ.map hq.continuous).cast rfl (g.2 e₀).symm)
    rw [← hΨ g γ, ← hmk] at key
    simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at key
    have hh' : h = (Ψ.symm c)⁻¹ * β g * Ψ.symm c := Ψ.injective (by simp [key, mul_assoc])
    refine fun e => congrFun (hq.eq_of_comp_eq (F.continuous.comp g.1.continuous)
      (((Ψ.symm c)⁻¹ * β g * Ψ.symm c).1.continuous.comp F.continuous)
      (funext fun z => ?_) e₀ ?_) e
    · show q (F (g • z)) = q (((Ψ.symm c)⁻¹ * β g * Ψ.symm c) • F z)
      rw [hF, show q (g • z) = q z from g.2 z, ← hF]
      exact (((Ψ.symm c)⁻¹ * β g * Ψ.symm c).2 (F z)).symm
    · show F (g • e₀) = ((Ψ.symm c)⁻¹ * β g * Ψ.symm c) • F e₀
      rw [hF0, ← hh']
      exact hh.symm
  obtain ⟨Φ, J, hJ, hJ0, hJ1⟩ := exists_diffeomorph_isotopy f
  obtain ⟨K, hK, hKg⟩ := exists_commuting_lift hq hJ hJ0
  refine ⟨(Ψ.symm c)⁻¹, Φ, F.trans K, fun e => ?_, fun g e => ?_⟩
  · show q (K (F e)) = _
    rw [hK, hF, hJ1]
  · show K (F (g • e)) = ((Ψ.symm c)⁻¹ * β g * (Ψ.symm c)⁻¹⁻¹) • K (F e)
    rw [hcomm, hKg, inv_inv]

end NormalSurfaces.Conjugacy

end
