import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Absorption
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.HorizontalReparam
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.MappingCylinderComp
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Shrink

/-!
# Naturality of the unit diffeomorphisms

For every bordism with corners some shrinking of the incoming collars makes the absorption of the
identity cylinder natural at it.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon

variable {d : ℕ} {X Y : ClosedOrientedManifold d}

/-- The absorption of the identity cylinder into the incoming collar shrunk below `δ`, carried
back to the bordism with its own collar. -/
def Bordism.Iso.shrunkAbsorb (W : Bordism X Y) {δ : ℝ} (hδ : 0 < δ) :
    Bordism.Iso W (X.idCylinder.comp W) :=
  ((Bordism.Iso.shrinkIn W hδ).trans (Bordism.Iso.leftUnit (W.shrinkIn hδ)).symm).trans
    ((Bordism.Iso.refl X.idCylinder).comp (Bordism.Iso.shrinkIn W hδ).symm)

namespace CornerBordism

variable {W₀ W₁ W W' W₂ W₃ : Bordism X Y}

/-- Reparametrising a top twice composes the diffeomorphisms. -/
theorem postcomp_trans (M : CornerBordism W W') (φ : Bordism.Iso W' W₂) (ψ : Bordism.Iso W₂ W₃) :
    IsEquivalent ((M.postcomp φ).postcomp ψ) (M.postcomp (φ.trans ψ)) :=
  ⟨Diffeomorph.refl (cornerModel d) M.carrier ∞, isOrientationPreserving_id _, fun _ ↦ .rfl,
    fun _ ↦ .rfl, fun _ ↦ .rfl, fun _ ↦ .rfl⟩

/-- Reparametrising a bottom twice composes the diffeomorphisms. -/
theorem precomp_trans (φ : Bordism.Iso W₀ W₁) (ψ : Bordism.Iso W₁ W) (M : CornerBordism W W') :
    IsEquivalent ((M.precomp ψ).precomp φ) (M.precomp (φ.trans ψ)) :=
  ⟨Diffeomorph.refl (cornerModel d) M.carrier ∞, isOrientationPreserving_id _, fun _ ↦ .rfl,
    fun _ ↦ .rfl, fun _ ↦ .rfl, fun _ ↦ .rfl⟩

/-- Bottom and top are reparametrised independently. -/
theorem precomp_postcomp (φ : Bordism.Iso W₀ W) (M : CornerBordism W W')
    (ψ : Bordism.Iso W' W₂) :
    IsEquivalent ((M.precomp φ).postcomp ψ) ((M.postcomp ψ).precomp φ) :=
  ⟨Diffeomorph.refl (cornerModel d) M.carrier ∞, isOrientationPreserving_id _, fun _ ↦ .rfl,
    fun _ ↦ .rfl, fun _ ↦ .rfl, fun _ ↦ .rfl⟩

/-- Some shrinking of the collars makes the absorption of the identity cylinder natural. -/
theorem exists_postcomp_shrunkAbsorb (M : CornerBordism W W') :
    ∃ (δ : ℝ) (hδ : 0 < δ),
      IsEquivalent (M.postcomp (Bordism.Iso.shrunkAbsorb W' hδ))
        (((refl X.idCylinder).hcomp M).precomp (Bordism.Iso.shrunkAbsorb W hδ)) := by
  obtain ⟨δ, hδ, h₁, h₂, h₃, h₄⟩ := exists_shrinkIn_compat M
  refine ⟨δ, hδ, ?_⟩
  set R := refl X.idCylinder
  set ι := Bordism.Iso.shrinkIn W hδ
  set ι' := Bordism.Iso.shrinkIn W' hδ
  set i := (Bordism.Iso.refl X.idCylinder).comp ι with hi
  set i' := (Bordism.Iso.refl X.idCylinder).comp ι' with hi'
  set j' := (Bordism.Iso.refl X.idCylinder).comp ι'.symm with hj'
  have hshrink := isEquivalent_shrinkIn M hδ
  have habs := postcomp_leftUnit_of_compat (M.shrinkIn hδ) h₁ h₂ h₃ h₄
  have hR : IsEquivalent (R.postcomp (Bordism.Iso.refl _)) (R.precomp (Bordism.Iso.refl _)) :=
    ⟨Diffeomorph.refl (cornerModel d) R.carrier ∞, isOrientationPreserving_id _, fun _ ↦ .rfl,
      fun _ ↦ .rfl, fun _ ↦ .rfl, fun _ ↦ .rfl⟩
  have hRM : IsEquivalent ((R.hcomp M).postcomp i') ((R.hcomp (M.shrinkIn hδ)).precomp i) :=
    ((hcomp_postcomp R M (Bordism.Iso.refl _) ι').symm.trans (hcomp_congr hR hshrink)).trans
      (hcomp_precomp (Bordism.Iso.refl _) ι R (M.shrinkIn hδ))
  have hj : IsEquivalent (((R.hcomp M).postcomp i').postcomp j') (R.hcomp M) := by
    refine ⟨Diffeomorph.refl (cornerModel d) (R.hgluing M).Space ∞, isOrientationPreserving_id _,
      fun _ ↦ .rfl, fun w ↦ Eventually.of_forall fun p ↦ ?_, fun _ ↦ .rfl, fun _ ↦ .rfl⟩
    refine congrArg (fun z ↦ (R.hcomp M).topCollar (z, p.2)) ?_
    obtain ⟨b, s⟩ := p
    rcases (X.idCylinder.gluing W').exists_inl_or_inr b with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> rfl
  have hji : ((Bordism.Iso.refl X.idCylinder).comp ι.symm).trans i =
      Bordism.Iso.refl (X.idCylinder.comp (W.shrinkIn hδ)) := by
    refine Bordism.Iso.ext fun b ↦ ?_
    rcases (X.idCylinder.gluing (W.shrinkIn hδ)).exists_inl_or_inr b with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;>
      rfl
  have hRMδ : IsEquivalent (R.hcomp (M.shrinkIn hδ))
      (((R.hcomp M).postcomp i').precomp ((Bordism.Iso.refl X.idCylinder).comp ι.symm)) :=
    ((precomp_congr _ hRM).trans (((precomp_trans _ i (R.hcomp (M.shrinkIn hδ))).trans
      (hji ▸ IsEquivalent.refl _)).trans
      (show IsEquivalent ((R.hcomp (M.shrinkIn hδ)).precomp (Bordism.Iso.refl _))
          (R.hcomp (M.shrinkIn hδ)) from
        ⟨Diffeomorph.refl (cornerModel d) (R.hgluing (M.shrinkIn hδ)).Space ∞,
          isOrientationPreserving_id _, fun _ ↦ .rfl, fun _ ↦ .rfl, fun _ ↦ .rfl,
          fun _ ↦ .rfl⟩))).symm
  set l := (Bordism.Iso.leftUnit (W.shrinkIn hδ)).symm
  set l' := (Bordism.Iso.leftUnit (W'.shrinkIn hδ)).symm
  set j := (Bordism.Iso.refl X.idCylinder).comp ι.symm
  have step : IsEquivalent ((M.postcomp ι').postcomp l')
      (((R.hcomp M).postcomp i').precomp ((ι.trans l).trans j)) :=
    ((postcomp_congr l' hshrink).trans (precomp_postcomp ι _ l')).trans
      ((precomp_congr ι (habs.trans (precomp_congr l hRMδ))).trans
        ((precomp_congr ι (precomp_trans l j _)).trans
          ((precomp_trans ι (l.trans j) _).trans (IsEquivalent.refl _))))
  refine (postcomp_trans M (ι'.trans l') j').symm.trans ?_
  refine ((postcomp_congr j' ((postcomp_trans M ι' l').symm.trans step)).trans
    (precomp_postcomp _ _ j')).trans ?_
  exact precomp_congr _ hj

end CornerBordism

end Canon
