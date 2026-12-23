import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Reparam

/-!
# Horizontal composition and reparametrisations

Diffeomorphisms of bordisms relative to the boundary glue along a common object, and horizontal
composition of bordisms with corners commutes with reparametrising bottoms and tops by them.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon

open Canon.Manifold

variable {d : ℕ} {X Y Z : ClosedOrientedManifold d}

/-- Two diffeomorphisms relative to the boundary, glued along the common object. -/
def Bordism.Iso.comp {W W' : Bordism X Y} {V V' : Bordism Y Z} (φ : Bordism.Iso W W')
    (ψ : Bordism.Iso V V') : Bordism.Iso (W.comp V) (W'.comp V') where
  toDiffeomorph :=
    CollarGluing.congr (G := W.gluing V) (G' := W'.gluing V') φ.outCollar_eq ψ.inCollar_eq
  isOrientationPreserving :=
    CollarGluing.isOrientationPreserving_congr
      (hc₁ := W.isOrientationPreserving_gluing₁ V) (hc₂ := W.isOrientationReversing_gluing₂ V)
      (hc₁' := W'.isOrientationPreserving_gluing₁ V')
      (hc₂' := W'.isOrientationReversing_gluing₂ V')
      φ.outCollar_eq ψ.inCollar_eq φ.isOrientationPreserving ψ.isOrientationPreserving
  inCollar_eq x := (φ.inCollar_eq x).mono fun _ hp ↦ congrArg (W'.gluing V').inl hp
  outCollar_eq z := (ψ.outCollar_eq z).mono fun _ hp ↦ congrArg (W'.gluing V').inr hp

namespace CornerBordism

variable {W₀ W W' W₁ : Bordism X Y} {V₀ V V' V₁ : Bordism Y Z}

/-- Reparametrising the two bottoms reparametrises the bottom of the horizontal composite. -/
theorem hcomp_precomp (φ : Bordism.Iso W₀ W) (ψ : Bordism.Iso V₀ V) (M : CornerBordism W W')
    (N : CornerBordism V V') :
    IsEquivalent ((M.precomp φ).hcomp (N.precomp ψ)) ((M.hcomp N).precomp (φ.comp ψ)) := by
  let F : ((M.precomp φ).hcomp (N.precomp ψ)).carrier ≃ₘ^∞⟮cornerModel d, cornerModel d⟯
      ((M.hcomp N).precomp (φ.comp ψ)).carrier :=
    Diffeomorph.refl (cornerModel d) (M.hgluing N).Space ∞
  refine ⟨F, isOrientationPreserving_id _, fun q ↦ ?_,
    (topFace (M.precomp φ) (N.precomp ψ)).eventually_collar_eq (topFace M N)
      (F := id) (φ := id) (ψ := id) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) (fun _ ↦ Eventually.of_forall fun _ ↦ rfl),
    fun _ ↦ .rfl, fun _ ↦ .rfl⟩
  have hδ : 0 < min ((botFace M N).width / 8) ((botFace (M.precomp φ) (N.precomp ψ)).width / 8) :=
    lt_min (by linarith [(botFace M N).width_pos])
      (by linarith [(botFace (M.precomp φ) (N.precomp ψ)).width_pos])
  filter_upwards [Bordism.eventually_halfLineCoord_lt q hδ] with p hp
  obtain ⟨b, s⟩ := p
  rw [lt_min_iff] at hp
  rcases (W₀.gluing V₀).exists_inl_or_inr b with ⟨w, rfl⟩ | ⟨v, rfl⟩
  · exact ((botFace (M.precomp φ) (N.precomp ψ)).collar_inl_of_le hp.2.le).trans
      ((botFace M N).collar_inl_of_le (a := φ.toDiffeomorph w) hp.1.le).symm
  · exact ((botFace (M.precomp φ) (N.precomp ψ)).collar_inr_of_le hp.2.le).trans
      ((botFace M N).collar_inr_of_le (b := ψ.toDiffeomorph v) hp.1.le).symm

/-- Reparametrising the two tops reparametrises the top of the horizontal composite. -/
theorem hcomp_postcomp (M : CornerBordism W W') (N : CornerBordism V V')
    (φ : Bordism.Iso W' W₁) (ψ : Bordism.Iso V' V₁) :
    IsEquivalent ((M.postcomp φ).hcomp (N.postcomp ψ)) ((M.hcomp N).postcomp (φ.comp ψ)) := by
  let F : ((M.postcomp φ).hcomp (N.postcomp ψ)).carrier ≃ₘ^∞⟮cornerModel d, cornerModel d⟯
      ((M.hcomp N).postcomp (φ.comp ψ)).carrier :=
    Diffeomorph.refl (cornerModel d) (M.hgluing N).Space ∞
  refine ⟨F, isOrientationPreserving_id _,
    (botFace (M.postcomp φ) (N.postcomp ψ)).eventually_collar_eq (botFace M N)
      (F := id) (φ := id) (ψ := id) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) (fun _ ↦ Eventually.of_forall fun _ ↦ rfl),
    fun q ↦ ?_, fun _ ↦ .rfl, fun _ ↦ .rfl⟩
  have hδ : 0 < min ((topFace M N).width / 8) ((topFace (M.postcomp φ) (N.postcomp ψ)).width / 8) :=
    lt_min (by linarith [(topFace M N).width_pos])
      (by linarith [(topFace (M.postcomp φ) (N.postcomp ψ)).width_pos])
  filter_upwards [Bordism.eventually_halfLineCoord_lt q hδ] with p hp
  obtain ⟨b, s⟩ := p
  rw [lt_min_iff] at hp
  rcases (W₁.gluing V₁).exists_inl_or_inr b with ⟨w, rfl⟩ | ⟨v, rfl⟩
  · exact ((topFace (M.postcomp φ) (N.postcomp ψ)).collar_inl_of_le hp.2.le).trans
      ((topFace M N).collar_inl_of_le (a := φ.toDiffeomorph.symm w) hp.1.le).symm
  · exact ((topFace (M.postcomp φ) (N.postcomp ψ)).collar_inr_of_le hp.2.le).trans
      ((topFace M N).collar_inr_of_le (b := ψ.toDiffeomorph.symm v) hp.1.le).symm

end CornerBordism

end Canon
