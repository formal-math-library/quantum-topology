import Canon.RepresentationTheory.Endoscopy.Basic
import Canon.RepresentationTheory.Endoscopy.SatakeDatum

universe u v

noncomputable section

/-- The unramified transfer `η̃* : Hur(G(ℚ_v)) → Hur(H(ℚ_v))` dual to the L-morphism `η̃` at a place
`v` with inertia group `I` and Frobenius element `Φ`, where `G`, `H` and `η̃` are unramified: the
Satake transform of `η̃*(f)` at `t ⋊ Φ` is that of `f` at `η̃(t ⋊ Φ)`.
See more: caraiani-scholze-generic-part, p. 74, prose.
Catalogue: nt-con-the-l-morphism-n1-n2-and-its-unramified-transfer. -/
structure UnramifiedTransfer {W : Type u} [Group W] [TopologicalSpace W] {Hhat Ghat : Type v}
    [Group Hhat] [TopologicalSpace Hhat] [Group Ghat] [TopologicalSpace Ghat]
    {ρH : W →* MulAut Hhat} {ρG : W →* MulAut Ghat} {η : Hhat →* Ghat} (L : LMorphism ρH ρG η)
    (I : Subgroup W) (Φ : W) {G H : Type*} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] {KG : Subgroup G} {KH : Subgroup H}
    (DG : ComplementaryLemmas.SatakeDatum KG (ρG Φ)) (DH : ComplementaryLemmas.SatakeDatum KH (ρH Φ)) where
  /-- `Ĝ` is the dual group of `G`. -/
  isDual_G : DG.IsDual
  /-- `Ĥ` is the dual group of `H`. -/
  isDual_H : DH.IsDual
  /-- `G`, `H` and `η̃` are unramified at `v`. -/
  unramified : ∀ w ∈ I, ρG w = 1 ∧ ρH w = 1 ∧ L.toHom (.inr w) = .inr w
  /-- The transfer of spherical functions. -/
  toLinearMap : KG.sphericalHeckeAlgebra ℂ →ₗ[ℂ] KH.sphericalHeckeAlgebra ℂ
  /-- `η̃(t ⋊ Φ)` is conjugate under `Ĝ` to some `t' ⋊ Φ`, and `η̃*(f)` has the transform of `f`
  there. -/
  exists_satake_eq : ∀ t, ∃ t', (∃ g : Ghat, .inl g * L.toHom (.inl (DH.torus t) * .inr Φ) *
      (.inl g)⁻¹ = .inl (DG.torus t') * .inr Φ) ∧
    ∀ f, DH.satake (toLinearMap f : H → ℂ) t = DG.satake (f : G → ℂ) t'

end
