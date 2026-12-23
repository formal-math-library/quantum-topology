import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.CylinderIso
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.DiffeomorphCylinderLeft
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.DiffeomorphCylinderRight
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Projection
import Canon.Other.Proofs.TQFT.CornerBordism.Bicategory

/-!
# Coherence of the absorption of cylinders of diffeomorphisms

Moving the source or target object of a bordism along a diffeomorphism commutes with gluing, and
the absorptions of cylinders of diffeomorphisms at the two ends are compatible with reassociation,
with each other and with composition of diffeomorphisms. These are the identities of a
bicategory, moved along the diffeomorphisms.
-/

open CategoryTheory
open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon

open Canon.Manifold

variable {d : ℕ} {X₀ X Y Z U : ClosedOrientedManifold d}

namespace Bordism.Iso

open CornerBordism

section Move

variable {W W' : Bordism X Y}

/-- A diffeomorphism of bordisms, with the source object moved along a diffeomorphism. -/
def precompSource (φ : X₀.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ X.carrier)
    (hφ : IsOrientationPreserving X₀.orientation X.orientation φ) (Φ : Iso W W') :
    Iso (W.precomp φ hφ) (W'.precomp φ hφ) where
  toDiffeomorph := Φ.toDiffeomorph
  isOrientationPreserving := Φ.isOrientationPreserving
  inCollar_eq x := ((φ.continuous.prodMap continuous_id).tendsto'
    (x, (0 : EuclideanHalfSpace 1)) (φ x, 0) rfl).eventually (Φ.inCollar_eq (φ x))
  outCollar_eq := Φ.outCollar_eq

/-- A diffeomorphism of bordisms, with the target object moved along a diffeomorphism. -/
def postcompTarget (Φ : Iso W W') (ψ : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.carrier)
    (hψ : IsOrientationPreserving Y.orientation Z.orientation ψ) :
    Iso (W.postcomp ψ hψ) (W'.postcomp ψ hψ) where
  toDiffeomorph := Φ.toDiffeomorph
  isOrientationPreserving := Φ.isOrientationPreserving
  inCollar_eq := Φ.inCollar_eq
  outCollar_eq z := ((ψ.symm.continuous.prodMap continuous_id).tendsto'
    (z, (0 : EuclideanHalfSpace 1)) (ψ.symm z, 0) rfl).eventually (Φ.outCollar_eq (ψ.symm z))

variable (φ : X₀.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ X.carrier)
  (hφ : IsOrientationPreserving X₀.orientation X.orientation φ)
  (ψ : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.carrier)
  (hψ : IsOrientationPreserving Y.orientation Z.orientation ψ)

/-- Diffeomorphisms giving one morphism still do so with the target object moved. -/
theorem postcompTarget_hom_congr {Φ Φ' : Iso W W'}
    (h : Φ.toCategoryIso.hom = Φ'.toCategoryIso.hom) :
    (Φ.postcompTarget ψ hψ).toCategoryIso.hom = (Φ'.postcompTarget ψ hψ).toCategoryIso.hom :=
  homMk_sound (CornerBordism.postcompTarget_congr ψ hψ (homMk_eq_iff.1 h))

/-- The absorption of a cylinder at the incoming end is natural at diffeomorphisms of bordisms. -/
theorem cylinderComp_natural (Φ : Iso W W') :
    hcompHom (𝟙 (Bordism.cylinder φ hφ)) Φ.toCategoryIso.hom ≫
        (cylinderComp φ hφ W').toCategoryIso.hom =
      (cylinderComp φ hφ W).toCategoryIso.hom ≫ (Φ.precompSource φ hφ).toCategoryIso.hom :=
  hcompHom_cylinderComp φ hφ (mappingCylinder_o Φ)

/-- The absorption of a cylinder at the outgoing end is natural at diffeomorphisms of bordisms. -/
theorem compCylinder_natural (Φ : Iso W W') :
    hcompHom Φ.toCategoryIso.hom (𝟙 (Bordism.cylinder ψ hψ)) ≫
        (compCylinder W' ψ hψ).toCategoryIso.hom =
      (compCylinder W ψ hψ).toCategoryIso.hom ≫ (Φ.postcompTarget ψ hψ).toCategoryIso.hom :=
  hcompHom_compCylinder ψ hψ (mappingCylinder_o Φ)

end Move

section Identity

/-! ### Diffeomorphisms with the identity as underlying map -/

/-- A glued bordism with its target moved is glued from the first and the second with target
moved. -/
def postcompShift (W : Bordism X Y) (V : Bordism Y Z)
    (ψ : Z.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ U.carrier)
    (hψ : IsOrientationPreserving Z.orientation U.orientation ψ) :
    Iso ((W.comp V).postcomp ψ hψ) (W.comp (V.postcomp ψ hψ)) where
  toDiffeomorph := Diffeomorph.refl (collarModel d) (W.gluing V).Space ∞
  isOrientationPreserving := isOrientationPreserving_id _
  inCollar_eq _ := .rfl
  outCollar_eq _ := .rfl

/-- A glued bordism with its source moved is glued from the first with source moved and the
second. -/
def precompShift (φ : X₀.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ X.carrier)
    (hφ : IsOrientationPreserving X₀.orientation X.orientation φ) (V : Bordism X Y)
    (W : Bordism Y Z) : Iso ((V.precomp φ hφ).comp W) ((V.comp W).precomp φ hφ) where
  toDiffeomorph := Diffeomorph.refl (collarModel d) (V.gluing W).Space ∞
  isOrientationPreserving := isOrientationPreserving_id _
  inCollar_eq _ := .rfl
  outCollar_eq _ := .rfl

/-- The cylinder of a diffeomorphism glued on is an identity cylinder glued on, with the target
object moved. -/
def compCylinderShift (W : Bordism X Y) (ψ : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.carrier)
    (hψ : IsOrientationPreserving Y.orientation Z.orientation ψ) :
    Iso (W.comp (Bordism.cylinder ψ hψ)) ((W.comp Y.idCylinder).postcomp ψ hψ) where
  toDiffeomorph := Diffeomorph.refl (collarModel d) (W.gluing Y.idCylinder).Space ∞
  isOrientationPreserving := isOrientationPreserving_id _
  inCollar_eq _ := .rfl
  outCollar_eq _ := .rfl

variable (φ : X₀.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ X.carrier)
  (hφ : IsOrientationPreserving X₀.orientation X.orientation φ)
  (ψ : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.carrier)
  (hψ : IsOrientationPreserving Y.orientation Z.orientation ψ)

/-- Moving the source and moving the target commute. -/
def precompPostcomp (W : Bordism X Y) :
    Iso ((W.postcomp ψ hψ).precomp φ hφ) ((W.precomp φ hφ).postcomp ψ hψ) where
  toDiffeomorph := Diffeomorph.refl (collarModel d) W.carrier ∞
  isOrientationPreserving := isOrientationPreserving_id _
  inCollar_eq _ := .rfl
  outCollar_eq _ := .rfl

/-- Moving the target along a composite is moving it twice. -/
def postcompTrans (W : Bordism X Y) (ψ' : Z.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ U.carrier)
    (hψ' : IsOrientationPreserving Z.orientation U.orientation ψ')
    (h : IsOrientationPreserving Y.orientation U.orientation (ψ.trans ψ')) :
    Iso (W.postcomp (ψ.trans ψ') h) ((W.postcomp ψ hψ).postcomp ψ' hψ') where
  toDiffeomorph := Diffeomorph.refl (collarModel d) W.carrier ∞
  isOrientationPreserving := isOrientationPreserving_id _
  inCollar_eq _ := .rfl
  outCollar_eq _ := .rfl

/-- Moving the source along a composite is moving it twice. -/
def precompTrans (φ' : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier)
    (hφ' : IsOrientationPreserving X.orientation Y.orientation φ')
    (h : IsOrientationPreserving X₀.orientation Y.orientation (φ.trans φ')) (W : Bordism Y Z) :
    Iso (W.precomp (φ.trans φ') h) ((W.precomp φ' hφ').precomp φ hφ) where
  toDiffeomorph := Diffeomorph.refl (collarModel d) W.carrier ∞
  isOrientationPreserving := isOrientationPreserving_id _
  inCollar_eq _ := .rfl
  outCollar_eq _ := .rfl

end Identity

section Coherence

/-- The right unit of a composite, as classes. -/
theorem rightUnit_comp_hom (W : Bordism X Y) (V : Bordism Y Z) :
    ((assoc W V Z.idCylinder).trans ((Iso.refl W).comp (rightUnit V))).toCategoryIso.hom =
      (rightUnit (W.comp V)).toCategoryIso.hom := by
  rw [toCategoryIso_trans, ← hcompHom_toCategoryIso, toCategoryIso_refl]
  exact (Bicategory.rightUnitor_comp (B := BordismBicategory d) (a := ⟨X⟩) (b := ⟨Y⟩) (c := ⟨Z⟩)
    W V).symm

/-- The left unit of a composite, as classes. -/
theorem leftUnit_comp_hom (V : Bordism X Y) (W : Bordism Y Z) :
    (assoc X.idCylinder V W).toCategoryIso.inv ≫
        hcompHom (leftUnit V).toCategoryIso.hom (𝟙 W) =
      (leftUnit (V.comp W)).toCategoryIso.hom :=
  (Bicategory.leftUnitor_comp (B := BordismBicategory d) (a := ⟨X⟩) (b := ⟨Y⟩) (c := ⟨Z⟩)
    V W).symm

variable (φ : X₀.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ X.carrier)
  (hφ : IsOrientationPreserving X₀.orientation X.orientation φ)

/-- The absorption of a cylinder at the outgoing end of a composite is that into the second
bordism. -/
theorem compCylinder_comp (W : Bordism X Y) (V : Bordism Y Z)
    (ψ : Z.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ U.carrier)
    (hψ : IsOrientationPreserving Z.orientation U.orientation ψ) :
    (assoc W V (Bordism.cylinder ψ hψ)).toCategoryIso.hom ≫
        hcompHom (𝟙 W) (compCylinder V ψ hψ).toCategoryIso.hom =
      (compCylinder (W.comp V) ψ hψ).toCategoryIso.hom ≫
        (postcompShift W V ψ hψ).toCategoryIso.hom := by
  have h := postcompTarget_hom_congr ψ hψ (rightUnit_comp_hom W V)
  have e₁ : compCylinder (W.comp V) ψ hψ =
      (compCylinderShift (W.comp V) ψ hψ).trans ((rightUnit (W.comp V)).postcompTarget ψ hψ) :=
    Iso.ext fun _ ↦ rfl
  have e₂ : (assoc W V (Bordism.cylinder ψ hψ)).trans ((Iso.refl W).comp (compCylinder V ψ hψ)) =
      ((compCylinderShift (W.comp V) ψ hψ).trans
        (((assoc W V Z.idCylinder).trans ((Iso.refl W).comp (rightUnit V))).postcompTarget
          ψ hψ)).trans (postcompShift W V ψ hψ) :=
    Iso.ext fun _ ↦ rfl
  rw [← toCategoryIso_refl W, hcompHom_toCategoryIso, ← toCategoryIso_trans, e₂, e₁,
    toCategoryIso_trans, toCategoryIso_trans, toCategoryIso_trans, h]

/-- The absorption of a cylinder at the incoming end of a composite is that into the first
bordism. -/
theorem cylinderComp_comp (V : Bordism X Y) (W : Bordism Y Z) :
    (assoc (Bordism.cylinder φ hφ) V W).toCategoryIso.hom ≫
        (cylinderComp φ hφ (V.comp W)).toCategoryIso.hom =
      hcompHom (cylinderComp φ hφ V).toCategoryIso.hom (𝟙 W) ≫
        (precompShift φ hφ V W).toCategoryIso.hom := by
  set p := precompShift φ hφ V W
  have e : ((cylinderShift φ hφ V).comp (Iso.refl W)).trans (assoc (Bordism.cylinder φ hφ) V W) =
      (assoc X₀.idCylinder (V.precomp φ hφ) W).trans
        (((Iso.refl X₀.idCylinder).comp p).trans (cylinderShift φ hφ (V.comp W))) := by
    refine Iso.ext fun z ↦ ?_
    rcases ((X₀.idCylinder.comp (V.precomp φ hφ)).gluing W).exists_inl_or_inr z with
      ⟨q, rfl⟩ | ⟨w, rfl⟩
    · rcases (X₀.idCylinder.gluing (V.precomp φ hφ)).exists_inl_or_inr q with
        ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl
    · rfl
  have h := congrArg (fun i ↦ i.toCategoryIso.hom) e
  simp only [toCategoryIso_trans, ← hcompHom_toCategoryIso, toCategoryIso_refl] at h
  have hn := hcompHom_leftUnit p.symm.toCategoryIso.hom
  have hp : p.symm.toCategoryIso.hom ≫ p.toCategoryIso.hom = 𝟙 _ := p.toCategoryIso.inv_hom_id
  have hl : (cylinderComp φ hφ (V.comp W)).toCategoryIso.hom =
      (cylinderShift φ hφ (V.comp W)).symm.toCategoryIso.hom ≫
        hcompHom (𝟙 X₀.idCylinder) p.symm.toCategoryIso.hom ≫
          (leftUnit ((V.precomp φ hφ).comp W)).toCategoryIso.hom ≫ p.toCategoryIso.hom := by
    rw [cylinderComp, toCategoryIso_trans, reassoc_of% hn, hp, Category.comp_id]
  have hc : hcompHom (cylinderShift φ hφ V).toCategoryIso.hom (𝟙 W) ≫
      hcompHom (cylinderComp φ hφ V).toCategoryIso.hom (𝟙 W) =
      hcompHom (leftUnit (V.precomp φ hφ)).toCategoryIso.hom (𝟙 W) := by
    rw [← hcompHom_comp, Category.comp_id, cylinderComp, toCategoryIso_trans]
    exact congrArg (hcompHom · (𝟙 W))
      ((cylinderShift φ hφ V).toCategoryIso.hom_inv_id_assoc _)
  have hb : hcompHom (𝟙 X₀.idCylinder) p.toCategoryIso.hom ≫
      hcompHom (𝟙 X₀.idCylinder) p.symm.toCategoryIso.hom = 𝟙 _ := by
    rw [← hcompHom_comp, Category.comp_id, show p.toCategoryIso.hom ≫ p.symm.toCategoryIso.hom =
      𝟙 _ from p.toCategoryIso.hom_inv_id, hcompHom_id]
  have hs : (cylinderShift φ hφ (V.comp W)).toCategoryIso.hom ≫
      (cylinderShift φ hφ (V.comp W)).symm.toCategoryIso.hom = 𝟙 _ :=
    (cylinderShift φ hφ (V.comp W)).toCategoryIso.hom_inv_id
  have : Epi (hcompHom (cylinderShift φ hφ V).toCategoryIso.hom (𝟙 W)) := by
    rw [← toCategoryIso_refl W, hcompHom_toCategoryIso]
    infer_instance
  rw [← cancel_epi (hcompHom (cylinderShift φ hφ V).toCategoryIso.hom (𝟙 W)), reassoc_of% h,
    hl, reassoc_of% hs, reassoc_of% hb, reassoc_of% hc, ← leftUnit_comp_hom, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- The absorption of a cylinder at the incoming end is that of an identity cylinder, with the
source object moved. -/
theorem cylinderComp_eq (g : Bordism X Y) :
    cylinderComp φ hφ g =
      ((cylinderPrecomp φ hφ (Diffeomorph.refl (𝓡 d) X.carrier ∞) (isOrientationPreserving_id _)
        hφ).comp (Iso.refl g)).trans
        ((precompShift φ hφ X.idCylinder g).trans ((leftUnit g).precompSource φ hφ)) := by
  set F := leftUnit (g.precomp φ hφ)
  refine Iso.ext fun z ↦ ?_
  obtain ⟨u, rfl⟩ := (cylinderShift φ hφ g).toDiffeomorph.surjective z
  obtain ⟨w, rfl⟩ := F.toDiffeomorph.symm.surjective u
  refine ((congrArg F.toDiffeomorph
    ((cylinderShift φ hφ g).toDiffeomorph.symm_apply_apply _)).trans
      (F.toDiffeomorph.apply_symm_apply w)).trans ?_
  set R := ((cylinderShift φ hφ g).trans (((cylinderPrecomp φ hφ
      (Diffeomorph.refl (𝓡 d) X.carrier ∞) (isOrientationPreserving_id _) hφ).comp
        (Iso.refl g)).trans (precompShift φ hφ X.idCylinder g)))
  suffices h : R.toDiffeomorph (F.toDiffeomorph.symm w) =
      (leftUnit g).toDiffeomorph.symm w from
    ((congrArg (leftUnit g).toDiffeomorph h).trans
      ((leftUnit g).toDiffeomorph.apply_symm_apply w)).symm
  by_cases hw : w ∈ range g.inCollar
  · obtain ⟨⟨x, r⟩, rfl⟩ := hw
    obtain ⟨x, rfl⟩ := φ.surjective x
    rcases lt_or_ge (halfLineCoord r) 1 with hr | hr
    · have h₁ : F.toDiffeomorph.symm (g.inCollar (φ x, r)) =
          (X₀.idCylinder.gluing (g.precomp φ hφ)).inl (x, intervalMk r) :=
        (inGluing (g.precomp φ hφ)).absorbMap_collar₂_of_lt_one rfl (y := x) hr
      have h₂ : (leftUnit g).toDiffeomorph.symm (g.inCollar (φ x, r)) =
          (inGluing g).inl (φ x, intervalMk r) :=
        (inGluing g).absorbMap_collar₂_of_lt_one rfl (y := φ x) hr
      exact (congrArg R.toDiffeomorph h₁).trans h₂.symm
    · set s := halfLineMk (stretchDiffeomorph.symm (halfLineCoord r))
      have h₁ : F.toDiffeomorph.symm (g.inCollar (φ x, r)) =
          (X₀.idCylinder.gluing (g.precomp φ hφ)).inr (g.inCollar (φ x, s)) :=
        (inGluing (g.precomp φ hφ)).absorbMap_collar₂_of_one_le rfl (y := x) hr
      have h₂ : (leftUnit g).toDiffeomorph.symm (g.inCollar (φ x, r)) =
          (inGluing g).inr (g.inCollar (φ x, s)) :=
        (inGluing g).absorbMap_collar₂_of_one_le rfl (y := φ x) hr
      exact (congrArg R.toDiffeomorph h₁).trans h₂.symm
  · rw [leftUnit_symm_of_notMem g fun h ↦ hw (image_subset_range _ _ h)]
    exact congrArg R.toDiffeomorph (leftUnit_symm_of_notMem (g.precomp φ hφ)
      fun ⟨p, _, hp⟩ ↦ hw ⟨(φ p.1, p.2), hp⟩)

/-- The absorption of a cylinder into the cylinder of a diffeomorphism is their composition. -/
theorem cylinderComp_cylinder (φ' : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier)
    (hφ' : IsOrientationPreserving X.orientation Y.orientation φ')
    (h : IsOrientationPreserving X₀.orientation Y.orientation (φ.trans φ')) :
    (cylinderComp φ hφ (Bordism.cylinder φ' hφ')).toCategoryIso.hom ≫
        (cylinderPrecomp φ hφ φ' hφ' h).symm.toCategoryIso.hom =
      (cylinderTrans φ hφ φ' hφ' h).toCategoryIso.hom := by
  rw [← toCategoryIso_trans, toCategoryIso_eq_of_fst ((cylinderComp φ hφ
    (Bordism.cylinder φ' hφ')).trans (cylinderPrecomp φ hφ φ' hφ' h).symm)
      (cylinderTrans φ hφ φ' hφ' h) fun z ↦
        (((preserves_cylinderComp φ hφ (Projection.cylinder φ' hφ')).trans
          (preserves_cylinderPrecomp φ hφ φ' hφ' h).symm) z).trans
          (preserves_cylinderTrans φ hφ φ' hφ' h z).symm]

end Coherence

section Whisker

/-- Absorbing two cylinders at the outgoing end one after the other absorbs the cylinder of the
composite. -/
theorem compCylinder_whiskerRight (f : Bordism X Y) (ψ : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.carrier)
    (hψ : IsOrientationPreserving Y.orientation Z.orientation ψ)
    (ψ' : Z.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ U.carrier)
    (hψ' : IsOrientationPreserving Z.orientation U.orientation ψ')
    (h : IsOrientationPreserving Y.orientation U.orientation (ψ.trans ψ')) :
    hcompHom (compCylinder f ψ hψ).toCategoryIso.hom (𝟙 (Bordism.cylinder ψ' hψ')) ≫
        (compCylinder (f.postcomp ψ hψ) ψ' hψ').toCategoryIso.hom =
      (assoc f (Bordism.cylinder ψ hψ) (Bordism.cylinder ψ' hψ')).toCategoryIso.hom ≫
        hcompHom (𝟙 f) (cylinderTrans ψ hψ ψ' hψ' h).toCategoryIso.hom ≫
          (compCylinder f (ψ.trans ψ') h).toCategoryIso.hom ≫
            (postcompTrans ψ hψ f ψ' hψ' h).toCategoryIso.hom := by
  let e : Iso ((Bordism.cylinder ψ hψ).postcomp ψ' hψ') (Bordism.cylinder (ψ.trans ψ') h) :=
    ⟨Diffeomorph.refl (collarModel d) (Y.carrier × Icc (0 : ℝ) 1) ∞, isOrientationPreserving_id _,
      fun _ ↦ .rfl, fun _ ↦ .rfl⟩
  have he : cylinderTrans ψ hψ ψ' hψ' h =
      (compCylinder (Bordism.cylinder ψ hψ) ψ' hψ').trans e := rfl
  have hi : (compCylinder f ψ hψ).postcompTarget ψ' hψ' =
      (postcompShift f (Bordism.cylinder ψ hψ) ψ' hψ').trans (((Iso.refl f).comp e).trans
        ((compCylinder f (ψ.trans ψ') h).trans (postcompTrans ψ hψ f ψ' hψ' h))) := by
    refine Iso.ext fun z ↦ ?_
    rcases (f.gluing (Bordism.cylinder ψ hψ)).exists_inl_or_inr z with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl
  rw [compCylinder_natural, hi, he, toCategoryIso_trans, toCategoryIso_trans,
    toCategoryIso_trans, ← hcompHom_toCategoryIso, toCategoryIso_refl, ← Category.assoc,
    ← compCylinder_comp, toCategoryIso_trans]
  conv_rhs => rw [← Category.comp_id (𝟙 f), hcompHom_comp]
  simp only [Category.assoc]

variable (φ : X₀.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ X.carrier)
  (hφ : IsOrientationPreserving X₀.orientation X.orientation φ)

/-- Absorbing cylinders at the two ends commutes. -/
theorem cylinderComp_whiskerRight (g : Bordism X Y)
    (ψ : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.carrier)
    (hψ : IsOrientationPreserving Y.orientation Z.orientation ψ) :
    hcompHom (cylinderComp φ hφ g).toCategoryIso.hom (𝟙 (Bordism.cylinder ψ hψ)) ≫
        (compCylinder (g.precomp φ hφ) ψ hψ).toCategoryIso.hom =
      (assoc (Bordism.cylinder φ hφ) g (Bordism.cylinder ψ hψ)).toCategoryIso.hom ≫
        hcompHom (𝟙 (Bordism.cylinder φ hφ)) (compCylinder g ψ hψ).toCategoryIso.hom ≫
          (cylinderComp φ hφ (g.postcomp ψ hψ)).toCategoryIso.hom ≫
            (precompPostcomp φ hφ ψ hψ g).toCategoryIso.hom := by
  have hi : (cylinderComp φ hφ g).postcompTarget ψ hψ =
      (postcompShift (Bordism.cylinder φ hφ) g ψ hψ).trans
        ((cylinderComp φ hφ (g.postcomp ψ hψ)).trans (precompPostcomp φ hφ ψ hψ g)) :=
    Iso.ext fun _ ↦ rfl
  rw [compCylinder_natural, hi, toCategoryIso_trans, toCategoryIso_trans, ← Category.assoc,
    ← compCylinder_comp, Category.assoc]

/-- Absorbing two cylinders at the incoming end one after the other absorbs the cylinder of the
composite. -/
theorem cylinderComp_whiskerLeft (φ' : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier)
    (hφ' : IsOrientationPreserving X.orientation Y.orientation φ')
    (h : IsOrientationPreserving X₀.orientation Y.orientation (φ.trans φ'))
    (g : Bordism Y Z) :
    (assoc (Bordism.cylinder φ hφ) (Bordism.cylinder φ' hφ') g).toCategoryIso.hom ≫
        hcompHom (𝟙 (Bordism.cylinder φ hφ)) (cylinderComp φ' hφ' g).toCategoryIso.hom ≫
          (cylinderComp φ hφ (g.precomp φ' hφ')).toCategoryIso.hom =
      hcompHom (cylinderTrans φ hφ φ' hφ' h).toCategoryIso.hom (𝟙 g) ≫
        (cylinderComp (φ.trans φ') h g).toCategoryIso.hom ≫
          (precompTrans φ hφ φ' hφ' h g).toCategoryIso.hom := by
  set e := cylinderPrecomp φ hφ φ' hφ' h
  have hi : (e.comp (Iso.refl g)).trans ((precompShift φ hφ (Bordism.cylinder φ' hφ') g).trans
      ((cylinderComp φ' hφ' g).precompSource φ hφ)) =
      (cylinderComp (φ.trans φ') h g).trans (precompTrans φ hφ φ' hφ' h g) := by
    rw [cylinderComp_eq, cylinderComp_eq]
    refine Iso.ext fun z ↦ ?_
    rcases ((Bordism.cylinder (φ.trans φ') h).gluing g).exists_inl_or_inr z with
      ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rfl
  have hi' := congrArg (fun i ↦ i.toCategoryIso.hom) hi
  simp only [toCategoryIso_trans, ← hcompHom_toCategoryIso, toCategoryIso_refl] at hi'
  have he : (cylinderTrans φ hφ φ' hφ' h).toCategoryIso.hom ≫ e.toCategoryIso.hom =
      (cylinderComp φ hφ (Bordism.cylinder φ' hφ')).toCategoryIso.hom := by
    rw [← cylinderComp_cylinder φ hφ φ' hφ' h, Category.assoc]
    exact (congrArg ((cylinderComp φ hφ _).toCategoryIso.hom ≫ ·)
      e.toCategoryIso.inv_hom_id).trans (Category.comp_id _)
  rw [cylinderComp_natural, ← hi', ← Category.assoc (assoc _ _ _).toCategoryIso.hom,
    cylinderComp_comp, ← he]
  conv_lhs => rw [← Category.comp_id (𝟙 g), hcompHom_comp]
  simp only [Category.assoc]

end Whisker

end Bordism.Iso

end Canon
