import Canon.Lemmas.FurtherTheory.FusionLoops.Families.Composition
import Canon.Lemmas.HigherCat.LoopActionUnit
import Canon.PrTensor.Presentation.Proofs.Model.Bridge.SpanLift
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ArrowMaps

/-!
# Arrows whose ends are moved along paths

In a complete 2-fold Segal space equivalent objects are joined by a path. Paths between the ends
of arrows carry the arrows between the new ends, with the 2-morphisms between them, to arrows
between the old ones, and do not change them in the space of all arrows.

## Main definitions

* `BraidedDualizability.Reading.MovedEnds`: identifications of the ends of arrows, extended to the
  arrows.

## Main results

* `BraidedDualizability.Reading.exists_movedEnds`: equivalent objects have such identifications.
-/

noncomputable section

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open TensorCat.TCPresentation (homSpaceArrow)
open BraidedDualizability.TensModel BraidedDualizability.BrTensModel
open FurtherTheory.FusionLoops

namespace BraidedDualizability.Reading

/-- The two evaluations of paths in a complete fold Segal space are isomorphic on homotopy
categories. -/
theorem nonempty_hoCat_map_ev_iso {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 1)}
    (hX : IsCompleteNFoldSegal X) :
    Nonempty (hoCat.map (pathUple.ev X 0) ≅ hoCat.map (pathUple.ev X 1)) := by
  have hc : ∀ i, hoCat.map (pathUple.const X) ⋙ hoCat.map (pathUple.ev X i) = 𝟭 _ := fun i => by
    rw [← hoCat.map_comp, pathUple.const_ev, hoCat.map_id]
  have kX : ∀ M, SSet.KanComplex (X.obj M) := fun M => hX.2.1 M.unop
  have : (hoCat.map (pathUple.const X)).IsEquivalence :=
    HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal hX.1
      (FusionFieldTheory.Core.isCompleteNFoldSegal_pathUple hX).1 _
      (isDwyerKanEquivalence_of_forall_isWeakEquivalence _ kX (kanComplex_pathUple kX)
        fun _ => isWeakEquivalence_pathSpace_const _)
  exact ⟨((Functor.whiskeringLeft _ _ _).obj (hoCat.map (pathUple.const X))).preimageIso
    (eqToIso ((hc 0).trans (hc 1).symm))⟩

variable {A : NUpleSimplicialSpace.{v} 2}

/-- Identifications `a` and `a'` of the ends of arrows of `A`, in its homotopy category, extended to
the arrows: a functor that carries an arrow between the new ends to the arrow between the old ones
that corresponds to it under `a` and `a'`, without changing it in the space of all arrows. -/
structure MovedEnds {x x' y y' : A.Obj} (a : hoCat.mk x ≅ hoCat.mk y)
    (a' : hoCat.mk x' ≅ hoCat.mk y') where
  /-- The functor. -/
  functor : hoCat (A.homSpace y y') ⥤ hoCat (A.homSpace x x')
  /-- It does not change arrows in the space of all arrows. -/
  arrowIso : functor ⋙ hoCat.map (homSpaceArrow A x x') ≅ hoCat.map (homSpaceArrow A y y')
  /-- It carries an arrow to the one that corresponds to it. -/
  nonempty_iso : ∀ (f : (A.homSpace x x').Obj) (g : (A.homSpace y y').Obj),
    hoCat.homMk f ≫ a'.hom = a.hom ≫ hoCat.homMk g →
      Nonempty (hoCat.mk f ≅ functor.obj (hoCat.mk g))

/-- Objects that are equivalent to given ones have identifications with them that extend to the
arrows. -/
theorem exists_movedEnds (hA : IsCompleteNFoldSegal A) {T : Type*} {t F : T → A.Obj}
    (h : ∀ τ, IsEquivalentObj A (t τ) (F τ)) :
    ∃ a : ∀ τ, hoCat.mk (t τ) ≅ hoCat.mk (F τ), ∀ τ τ', Nonempty (MovedEnds (a τ) (a τ')) := by
  choose p hp₀ hp₁ using fun τ => FusionFieldTheory.Core.exists_pathUple_obj hA (h τ)
  obtain rfl : (fun τ => objMap (pathUple.ev A 0) (p τ)) = t := funext hp₀
  obtain rfl : (fun τ => objMap (pathUple.ev A 1) (p τ)) = F := funext hp₁
  obtain ⟨θ⟩ := nonempty_hoCat_map_ev_iso hA
  have hA₁ := isCompleteNFoldSegal_arrows hA ⦋1⦌
  obtain ⟨θ₁⟩ := nonempty_hoCat_map_ev_iso hA₁
  refine ⟨fun τ => θ.app (hoCat.mk (p τ)), fun τ τ' => ?_⟩
  let E : ∀ i, hoCat ((pathUple A).homSpace (p τ) (p τ')) ⥤ hoCat (A.homSpace
      (objMap (pathUple.ev A i) (p τ)) (objMap (pathUple.ev A i) (p τ'))) :=
    fun i => hoCat.map (homSpaceMap (pathUple.ev A i) (p τ) (p τ'))
  have hE : (E 1).IsEquivalence := by
    have h := FusionFieldTheory.isEquivalence_hoCat_map_homSpaceMapOfEq_ev hA 1
      (γ := p τ) (δ := p τ') rfl rfl
    rwa [homSpaceMapOfEq_rfl] at h
  let L : hoCat ((pathUple A).homSpace (p τ) (p τ')) ⥤
      hoCat (pathUple (A.curry.obj (op ⦋1⦌))) := hoCat.map (homSpaceArrow (pathUple A) _ _)
  have sq : ∀ i, E i ⋙ hoCat.map (homSpaceArrow A _ _) =
      L ⋙ hoCat.map (pathUple.ev (A.curry.obj (op ⦋1⦌)) i) := fun i => by
    have h := homSpaceMapOfEq_homSpaceArrow (pathUple.ev A i) (x := p τ) (y := p τ') rfl rfl
    rw [homSpaceMapOfEq_rfl] at h
    exact (hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map h).trans (hoCat.map_comp _ _))
  refine ⟨⟨(E 1).inv ⋙ E 0, ?_, fun f g h => ?_⟩⟩
  · exact (Functor.associator _ _ _) ≪≫ Functor.isoWhiskerLeft (E 1).inv
      (eqToIso (sq 0) ≪≫ Functor.isoWhiskerLeft L θ₁ ≪≫ eqToIso (sq 1).symm) ≪≫
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (E 1).asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _
  · obtain ⟨k, hk⟩ := hoCat.mk_bijective.2 ((E 1).inv.obj (hoCat.mk g))
    have i : hoCat.mk (objMap (homSpaceMap (pathUple.ev A 1) (p τ) (p τ')) k) ≅ hoCat.mk g :=
      (E 1).mapIso (eqToIso hk) ≪≫ (E 1).asEquivalence.counitIso.app (hoCat.mk g)
    have hg := hoCat.homMk_eq_of_isEquivalentObj
      (isEquivalentObj_of_hoCat_iso (isCompleteNFoldSegal_homSpace hA _ _) i)
    have hθ := θ.hom.naturality (hoCat.homMk k)
    rw [hoCat.map_map_homMk, hoCat.map_map_homMk, hg] at hθ
    have e : hoCat.homMk f =
        hoCat.homMk (objMap (homSpaceMap (pathUple.ev A 0) (p τ) (p τ')) k) :=
      (cancel_mono (θ.app (hoCat.mk (p τ'))).hom).1 (h.trans hθ.symm)
    obtain ⟨j⟩ := hoCat.nonempty_iso_of_isEquivalentObj (isEquivalentObj_of_homMk_eq hA e)
    exact ⟨j ≪≫ (E 0).mapIso (eqToIso hk)⟩

end BraidedDualizability.Reading

end
