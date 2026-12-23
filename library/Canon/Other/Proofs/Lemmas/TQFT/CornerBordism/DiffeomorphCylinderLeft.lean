import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.EquivalentVia
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.LeftUnitNatural
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SumCoherence

/-!
# The cylinder of a diffeomorphism composed in front of a bordism

Gluing the cylinder of `φ : X₀ → X` to the incoming end of a bordism `W` gives the same manifold
as gluing the identity cylinder of `X₀` to `W` reparametrised by `φ`, so it is absorbed into the
collar. The same identification holds one dimension up, along the side over the source.

## Main definitions

* `Canon.Bordism.Iso.cylinderComp φ hφ W`.
-/

open CategoryTheory
open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon

open Canon.Manifold

variable {d : ℕ} {X₀ X Y : ClosedOrientedManifold d}
  (φ : X₀.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ X.carrier)
  (hφ : IsOrientationPreserving X₀.orientation X.orientation φ)

namespace Bordism

/-- The gluing of the cylinder of `φ` is the gluing of the identity cylinder with the seam
reparametrised. -/
theorem isReparam_cylinder_gluing (W : Bordism X Y) :
    CollarGluing.IsReparam (X₀.idCylinder.gluing (W.precomp φ hφ))
      ((cylinder φ hφ).gluing W) φ :=
  ⟨fun p ↦ congrArg (fun x ↦ cylinderCollarTop X₀.carrier (x, p.2))
    (φ.symm_apply_apply p.1).symm, fun _ ↦ rfl⟩

/-- The identification of the two composites is a local diffeomorphism of bordisms. -/
theorem isLocalDiffeomorph_shift (W : Bordism X Y) :
    IsLocalDiffeomorph (collarModel d) (collarModel d) ∞
      (fun w : (X₀.idCylinder.comp (W.precomp φ hφ)).carrier ↦
        show ((cylinder φ hφ).comp W).carrier from (isReparam_cylinder_gluing φ hφ W).toFun w) :=
  (isReparam_cylinder_gluing φ hφ W).isLocalDiffeomorph_toFun

/-- The identity cylinder in front of a reparametrised bordism is the cylinder of the
diffeomorphism in front of the bordism. -/
def Iso.cylinderShift (W : Bordism X Y) :
    Iso (X₀.idCylinder.comp (W.precomp φ hφ)) ((cylinder φ hφ).comp W) where
  toDiffeomorph := (isLocalDiffeomorph_shift φ hφ W).diffeomorphOfBijective
    (isReparam_cylinder_gluing φ hφ W).bijective_toFun
  isOrientationPreserving :=
    (isReparam_cylinder_gluing φ hφ W).isOrientationPreserving_diffeomorph
      (a₁ := X₀.idCylinder.isOrientationPreserving_gluing₁ (W.precomp φ hφ))
      (a₂ := X₀.idCylinder.isOrientationReversing_gluing₂ (W.precomp φ hφ))
      (b₁ := (cylinder φ hφ).isOrientationPreserving_gluing₁ W)
      (b₂ := (cylinder φ hφ).isOrientationReversing_gluing₂ W)
  inCollar_eq _ := Eventually.of_forall fun _ ↦ rfl
  outCollar_eq _ := Eventually.of_forall fun _ ↦ rfl

/-- The cylinder of a diffeomorphism glued to the incoming end reparametrises that end. -/
def Iso.cylinderComp (W : Bordism X Y) : Iso ((cylinder φ hφ).comp W) (W.precomp φ hφ) :=
  (Iso.cylinderShift φ hφ W).symm.trans (Iso.leftUnit (W.precomp φ hφ))

end Bordism

namespace CornerBordism

variable {W W' : Bordism X Y}

/-- The gluing of the cylinder over the cylinder of `φ` is that of the cylinder over the identity
cylinder with the seam reparametrised. -/
theorem isReparam_cylinder_hgluing (M : CornerBordism W W') :
    CollarGluing.IsReparam ((refl X₀.idCylinder).hgluing (M.precompSource φ hφ))
      ((refl (Bordism.cylinder φ hφ)).hgluing M)
      (φ.prodCongr (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞)) :=
  ⟨fun p ↦ congrArg (fun x ↦ (cylinderCollarTop X₀.carrier (x, p.2), p.1.2))
    (φ.symm_apply_apply p.1.1).symm, fun _ ↦ rfl⟩

/-- The identity cylinder beside a bordism with corners with its source object moved is the
cylinder of the diffeomorphism beside it. -/
def hcompPrecompSourceDiffeomorph (M : CornerBordism W W') :
    ((refl X₀.idCylinder).hcomp (M.precompSource φ hφ)).carrier
      ≃ₘ^∞⟮cornerModel d, cornerModel d⟯ ((refl (Bordism.cylinder φ hφ)).hcomp M).carrier :=
  (isReparam_cylinder_hgluing φ hφ M).diffeomorph

/-- Moving the diffeomorphism from the source onto the cylinder is natural at bordisms with
corners, each piece going to itself. -/
theorem isEquivalentVia_hcomp_precompSource (M : CornerBordism W W') :
    IsEquivalentVia (((refl X₀.idCylinder).hcomp (M.precompSource φ hφ)).postcomp
        (Bordism.Iso.cylinderShift φ hφ W'))
      (((refl (Bordism.cylinder φ hφ)).hcomp M).precomp (Bordism.Iso.cylinderShift φ hφ W))
      (hcompPrecompSourceDiffeomorph φ hφ M).continuous.connectedComponentsMap := by
  set M₀ := M.precompSource φ hφ
  set R₀ := refl X₀.idCylinder
  set R := refl (Bordism.cylinder φ hφ)
  have h := isReparam_cylinder_hgluing φ hφ M
  refine ⟨h.diffeomorph, h.isOrientationPreserving_diffeomorph
      (a₁ := R₀.isOrientationPreserving_outSide) (a₂ := M₀.isOrientationReversing_inSide)
      (b₁ := R.isOrientationPreserving_outSide) (b₂ := M.isOrientationReversing_inSide),
    fun q ↦ ?_, fun q ↦ ?_, fun _ ↦ Eventually.of_forall fun _ ↦ rfl,
    fun _ ↦ Eventually.of_forall fun _ ↦ rfl, fun _ ↦ rfl⟩
  · have hδ : 0 < min ((botFace R₀ M₀).width / 8) ((botFace R M).width / 8) :=
      lt_min (by linarith [(botFace R₀ M₀).width_pos]) (by linarith [(botFace R M).width_pos])
    filter_upwards [Bordism.eventually_halfLineCoord_lt q hδ] with p hp
    obtain ⟨b, s⟩ := p
    rw [lt_min_iff] at hp
    rcases (X₀.idCylinder.gluing (W.precomp φ hφ)).exists_inl_or_inr b with ⟨w, rfl⟩ | ⟨v, rfl⟩
    · exact (congrArg h.diffeomorph ((botFace R₀ M₀).collar_inl_of_le (a := w) hp.1.le)).trans
        ((botFace R M).collar_inl_of_le (a := w) hp.2.le).symm
    · exact (congrArg h.diffeomorph ((botFace R₀ M₀).collar_inr_of_le (b := v) hp.1.le)).trans
        ((botFace R M).collar_inr_of_le (b := v) hp.2.le).symm
  · have hδ : 0 < min ((topFace R₀ M₀).width / 8) ((topFace R M).width / 8) :=
      lt_min (by linarith [(topFace R₀ M₀).width_pos]) (by linarith [(topFace R M).width_pos])
    filter_upwards [Bordism.eventually_halfLineCoord_lt q hδ] with p hp
    obtain ⟨b, s⟩ := p
    rw [lt_min_iff] at hp
    rcases ((Bordism.cylinder φ hφ).gluing W').exists_inl_or_inr b with ⟨w, rfl⟩ | ⟨v, rfl⟩
    · have e : (Bordism.Iso.cylinderShift φ hφ W').toDiffeomorph.symm
          (((Bordism.cylinder φ hφ).gluing W').inl w) =
            (X₀.idCylinder.gluing (W'.precomp φ hφ)).inl w :=
        (Bordism.Iso.cylinderShift φ hφ W').toDiffeomorph.symm_apply_eq.2 rfl
      exact (congrArg (fun z ↦ h.diffeomorph ((topFace R₀ M₀).collar (z, s))) e).trans
        ((congrArg h.diffeomorph
          ((topFace R₀ M₀).collar_inl_of_le (a := w) hp.1.le)).trans
          ((topFace R M).collar_inl_of_le (a := w) hp.2.le).symm)
    · have e : (Bordism.Iso.cylinderShift φ hφ W').toDiffeomorph.symm
          (((Bordism.cylinder φ hφ).gluing W').inr v) =
            (X₀.idCylinder.gluing (W'.precomp φ hφ)).inr v :=
        (Bordism.Iso.cylinderShift φ hφ W').toDiffeomorph.symm_apply_eq.2 rfl
      exact (congrArg (fun z ↦ h.diffeomorph ((topFace R₀ M₀).collar (z, s))) e).trans
        ((congrArg h.diffeomorph
          ((topFace R₀ M₀).collar_inr_of_le (b := v) hp.1.le)).trans
          ((topFace R M).collar_inr_of_le (b := v) hp.2.le).symm)

end CornerBordism

namespace Bordism.Iso

open CornerBordism

variable {W W' : Bordism X Y}

/-- The shift of the diffeomorphism onto the cylinder is natural at classes of bordisms with
corners. -/
theorem hcompHom_cylinderShift (M : CornerBordism W W') :
    hcompHom (𝟙 X₀.idCylinder) (homMk (M.precompSource φ hφ)) ≫
        (cylinderShift φ hφ W').toCategoryIso.hom =
      (cylinderShift φ hφ W).toCategoryIso.hom ≫
        hcompHom (𝟙 (Bordism.cylinder φ hφ)) (homMk M) := by
  rw [← homMk_refl, ← homMk_refl, hcompHom_homMk, hcompHom_homMk, homMk_comp_hom, hom_comp_homMk]
  exact homMk_sound (isEquivalentVia_hcomp_precompSource φ hφ M).isEquivalent

/-- The absorption of the cylinder of a diffeomorphism is natural in bordisms with corners. -/
theorem hcompHom_cylinderComp (M : CornerBordism W W') :
    hcompHom (𝟙 (Bordism.cylinder φ hφ)) (homMk M) ≫
        (cylinderComp φ hφ W').toCategoryIso.hom =
      (cylinderComp φ hφ W).toCategoryIso.hom ≫ homMk (M.precompSource φ hφ) := by
  have h : ∀ V : Bordism X Y, (cylinderComp φ hφ V).toCategoryIso.hom =
      (cylinderShift φ hφ V).toCategoryIso.inv ≫
        (leftUnit (V.precomp φ hφ)).toCategoryIso.hom :=
    fun V ↦ toCategoryIso_trans _ _
  rw [h, h, ← cancel_epi (cylinderShift φ hφ W).toCategoryIso.hom, Category.assoc,
    Iso.hom_inv_id_assoc, ← Category.assoc, ← hcompHom_cylinderShift, Category.assoc,
    Iso.hom_inv_id_assoc, hcompHom_leftUnit]

end Bordism.Iso

end Canon
