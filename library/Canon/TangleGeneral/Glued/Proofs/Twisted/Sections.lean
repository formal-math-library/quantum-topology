import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.TangleGeneral.Glued.Proofs.Discs

/-!
# Sections of fibrations pulled back along weak equivalences

Sections of a Kan fibration over a Kan complex are those of its pull back along a weak equivalence
of bases, and pulling sections back commutes with maps over the bases.

## Main results

* `TangleGeneral.Glued.isWeakEquivalence_sectionSpaceRestrict`
* `TangleGeneral.Glued.sectionSpaceMap_restrict`
* `TangleGeneral.Glued.fibration_sectionSpaceRestrict`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

noncomputable section

namespace TangleGeneral.Glued

variable {W W' Y Y' S T : SSet.{0}} {π : W ⟶ T} {π' : W' ⟶ S} {b : W' ⟶ W} {a : S ⟶ T}

/-- Sections are determined by their families. -/
instance mono_sectionSpaceι (π : W ⟶ T) : Mono (sectionSpaceι π) :=
  ⟨fun _ _ h ↦ pullback.hom_ext h (Subsingleton.elim _ _)⟩

/-- Sections pulled back are determined by their families after the projection. -/
theorem mono_sectionSpaceι_map (sq : IsPullback π' b a π) :
    Mono (sectionSpaceι π' ≫ (ihom S).map b) :=
  ⟨fun u v h ↦ (cancel_mono (sectionSpaceι π')).1 ((sq.map (ihom S)).hom_ext
    (by rw [Category.assoc, Category.assoc, sectionSpaceι_map, SSet.comp_const, SSet.comp_const])
    (by simpa only [Category.assoc] using h))⟩

/-- The sections of a pull back are the maps to the total space over the map of bases. -/
theorem isPullback_sectionSpaceι_map (sq : IsPullback π' b a π) :
    IsPullback (sectionSpaceι π' ≫ (ihom S).map b) (pullback.snd _ _) ((ihom S).map π)
      (idPoint T ≫ (MonoidalClosed.pre a).app T) := by
  have h := (IsPullback.of_hasPullback ((ihom S).map π') (idPoint S)).paste_horiz
    (sq.map (ihom S)).flip
  rw [idPoint_natural] at h
  exact h

/-- Pulling sections back commutes with maps over the bases. -/
theorem sectionSpaceMap_restrict {ρ : Y ⟶ T} {ρ' : Y' ⟶ S} {b' : Y' ⟶ Y}
    (sq : IsPullback π' b a π) (sq' : IsPullback ρ' b' a ρ) (f : W ⟶ Y) (hf : f ≫ ρ = π)
    (f' : W' ⟶ Y') (hf' : f' ≫ ρ' = π') (w : f' ≫ b' = b ≫ f) :
    sectionSpaceMap f hf ≫ sectionSpaceRestrict sq' =
      sectionSpaceRestrict sq ≫ sectionSpaceMap f' hf' := by
  have := mono_sectionSpaceι_map sq'
  refine (cancel_mono (sectionSpaceι ρ' ≫ (ihom S).map b')).1 ?_
  rw [Category.assoc, sectionSpaceRestrict_ι, sectionSpaceMap_ι_assoc, Category.assoc,
    sectionSpaceMap_ι_assoc, ← Functor.map_comp, w, Functor.map_comp,
    sectionSpaceRestrict_ι_assoc, ← NatTrans.naturality]

/-- Sections of a Kan fibration form a Kan complex. -/
theorem kanComplex_sectionSpace (π : W ⟶ T) [Fibration π] : SSet.KanComplex (sectionSpace π) := by
  have : SSet.KanComplex (𝟙_ SSet.{0}) := HigherCat.kanComplex_tensorUnit
  have : Fibration (pullback.snd ((ihom T).map π) (idPoint T)) :=
    Canon.fibration_pullback_snd _ _
  exact isFibrant_of_fibration (pullback.snd ((ihom T).map π) (idPoint T))

/-- **Sections of a fibration over a Kan complex are those over a weakly equivalent base.** -/
theorem isWeakEquivalence_sectionSpaceRestrict [SSet.KanComplex T] [Fibration π]
    (sq : IsPullback π' b a π)
    (ha : Canon.IsWeakEquivalence a) : Canon.IsWeakEquivalence (sectionSpaceRestrict sq) := by
  have : SSet.KanComplex (𝟙_ SSet.{0}) := HigherCat.kanComplex_tensorUnit
  have : SSet.KanComplex W := isFibrant_of_fibration π
  let pS := idPoint T ≫ (MonoidalClosed.pre a).app T
  have hmap := Canon.IsWeakEquivalence.pullback_map (f := (ihom T).map π) (g := idPoint T)
    (f' := (ihom S).map π) (g' := pS) (a := (MonoidalClosed.pre a).app W) (b := 𝟙 _)
    (c := (MonoidalClosed.pre a).app T) ((MonoidalClosed.pre a).naturality π)
    (Category.id_comp _).symm ha.pre_app (.of_isIso _) ha.pre_app
  -- the sections over the base are a fibre of the maps to the total space
  have sec := isPullback_sectionSpaceι_map sq
  have e : pullback.map ((ihom T).map π) (idPoint T) ((ihom S).map π) pS
      ((MonoidalClosed.pre a).app W) (𝟙 _) ((MonoidalClosed.pre a).app T)
      ((MonoidalClosed.pre a).naturality π) (Category.id_comp _).symm ≫
        sec.isoPullback.inv = sectionSpaceRestrict sq := by
    rw [Iso.comp_inv_eq]
    refine pullback.hom_ext ?_ (Subsingleton.elim _ _)
    rw [pullback.map, pullback.lift_fst, Category.assoc, IsPullback.isoPullback_hom_fst,
      sectionSpaceRestrict_ι]
  exact e ▸ hmap.comp (.of_isIso _)

/-- Sections of a Kan fibration restricted to a subobject of the base form a Kan fibration. -/
theorem fibration_sectionSpaceRestrict [Mono a] [Fibration π] (sq : IsPullback π' b a π) :
    Fibration (sectionSpaceRestrict sq) := by
  let p₁ := (ihom S).map π
  let p₂ := (MonoidalClosed.pre a).app T
  let ψ : (ihom T).obj W ⟶ pullback p₁ p₂ :=
    pullback.lift ((MonoidalClosed.pre a).app W) ((ihom T).map π)
      ((MonoidalClosed.pre a).naturality π).symm
  have : Fibration ψ := by
    let : MonoidalClosed SSet.{0} := FunctorToTypes.monoidalClosed
    exact SSet.fibration_pullbackObjObjπ
      (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom a π)
  let g : sectionSpace π' ⟶ pullback p₁ p₂ := pullback.lift (sectionSpaceι π' ≫ (ihom S).map b)
    (pullback.snd _ _ ≫ idPoint T) (by
      rw [Category.assoc (pullback.snd _ _)]
      exact (isPullback_sectionSpaceι_map sq).w)
  have hg : IsPullback g (pullback.snd _ _) (pullback.snd p₁ p₂) (idPoint T) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst p₁ p₂) (h₂₂ := p₂) ?_
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
    rw [pullback.lift_fst]
    exact isPullback_sectionSpaceι_map sq
  have top : IsPullback (sectionSpaceι π) (sectionSpaceRestrict sq) ψ g := by
    refine IsPullback.of_bot ?_ ?_ hg
    · rw [pullback.lift_snd, Subsingleton.elim (sectionSpaceRestrict sq ≫ pullback.snd _ _)
        (pullback.snd _ _)]
      exact IsPullback.of_hasPullback _ _
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
          sectionSpaceRestrict_ι]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd,
          ← Category.assoc (sectionSpaceRestrict sq), Subsingleton.elim
            (sectionSpaceRestrict sq ≫ pullback.snd _ _) (pullback.snd _ _)]
        exact pullback.condition
  exact HigherCat.fibration_of_isPullback top

end TangleGeneral.Glued
