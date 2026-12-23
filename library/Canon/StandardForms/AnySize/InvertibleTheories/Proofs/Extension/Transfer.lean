import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.Lemmas.CobordismProgram.Realization.UnitEquivalence
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.StandardForms.AnySize.InvertibleTheories.Proofs.Extension.FilteredColimits
import Canon.StandardForms.AnySize.InvertibleTheories.Proofs.Extension.SmallPieces
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Natural equivalences extend from small targets to all targets

Let `F` and `G` be functors from targets of any universe to spaces whose values are the unions of
their values on small pieces.  A finite zigzag of natural weak equivalences between their
restrictions to small targets, through any functors on small targets, extends to one between `F`
and `G`: left Kan extension along the lift of targets is a colimit over small pieces, so it keeps
natural weak equivalences, and it gives back `F` and `G`.

## Main results

* `StandardForms.AnySize.areWeaklyEquivalent_of_liftTarget`
-/

universe w

open CategoryTheory Limits Opposite HigherCat CobordismProgram

noncomputable section

namespace StandardForms.AnySize

variable {n : ℕ}

/-- Every functor on small targets has a left Kan extension to all targets. -/
instance hasPointwiseLeftKanExtension_liftTarget (H : Target.{0} n ⥤ SSet.{w}) :
    (liftTarget.{w} n).HasPointwiseLeftKanExtension H := fun C =>
  Functor.Final.hasColimit_of_comp (toSmallTargets C)

/-- The value at `C` of the left Kan extension is the colimit over the small pieces of `C`. -/
def isColimitLan (H : Target.{0} n ⥤ SSet.{w}) (C : Target.{w} n) :
    IsColimit (((Functor.LeftExtension.mk _
      ((liftTarget.{w} n).leftKanExtensionUnit H)).coconeAt C).whisker (toSmallTargets C)) :=
  (Functor.Final.isColimitWhiskerEquiv _ _).symm
    ((liftTarget.{w} n).isPointwiseLeftKanExtensionLeftKanExtensionUnit H C)

/-- Left Kan extension keeps natural weak equivalences of Kan complexes. -/
theorem isWeakEquivalence_lan_map {H H' : Target.{0} n ⥤ SSet.{w}} (τ : H ⟶ H')
    (hH : ∀ Z, SSet.KanComplex (H.obj Z)) (hH' : ∀ Z, SSet.KanComplex (H'.obj Z))
    (hτ : ∀ Z, IsWeakEquivalence (τ.app Z)) (C : Target.{w} n) :
    IsWeakEquivalence (((liftTarget.{w} n).lan.map τ).app C) := by
  refine isWeakEquivalence_of_isColimit (isColimitLan H C) (isColimitLan H' C) (fun _ => hH _)
    (fun _ => hH' _) (Functor.whiskerLeft (toSmallTargets C ⋙ CostructuredArrow.proj _ _) τ)
    (fun _ => hτ _) _ fun Y => ?_
  have h := congrArg (fun t => t.app Y.model) ((liftTarget.{w} n).lanUnit.naturality τ)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (((liftTarget.{w} n).lan.map τ).naturality (Y.iso.hom ≫ Y.incl))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h.symm).trans (Category.assoc _ _ _))))

/-- A functor with piece support is the left Kan extension of its restriction to small targets. -/
def isPointwiseLeftKanExtension {F : Target.{w} n ⥤ SSet.{w}} (hF : HasPieceSupport F) :
    (Functor.LeftExtension.mk F (𝟙 (liftTarget.{w} n ⋙ F))).IsPointwiseLeftKanExtension :=
  fun C => Functor.Final.isColimitWhiskerEquiv (toSmallTargets C) _
    (evaluationJointlyReflectsColimits _ fun l => Types.FilteredColimit.isColimitOf' _ _
      (fun x => by
        obtain ⟨T, hT, h⟩ := hF.exists_support C l x
        obtain ⟨Y, hY⟩ := SmallPiece.exists_le T hT
        obtain ⟨y, rfl⟩ := h Y.1 Y.2.2 hY
        refine ⟨Y, (F.map Y.iso.inv).app l y, ?_⟩
        show (F.map Y.incl).app l y =
          (F.map (Y.iso.hom ≫ Y.incl)).app l ((F.map Y.iso.inv).app l y)
        have h := congrArg (fun t => t.app l y) (F.map_comp Y.iso.inv (Y.iso.hom ≫ Y.incl))
        rw [Iso.inv_hom_id_assoc] at h
        exact h)
      fun Y x y h => ⟨Y, 𝟙 Y, by
        have h' := hF.injective C Y.1 Y.2.2 l (a₁ := (F.map Y.iso.hom).app l x)
          (a₂ := (F.map Y.iso.hom).app l y) (by
            have e := congrArg (fun t => t.app l) (F.map_comp Y.iso.hom Y.incl)
            exact (ConcreteCategory.congr_hom e x).symm.trans
              (h.trans (ConcreteCategory.congr_hom e y)))
        have e : ∀ z, (F.map Y.iso.inv).app l ((F.map Y.iso.hom).app l z) = z :=
          ConcreteCategory.congr_hom (congrArg (fun t => t.app l) (F.mapIso Y.iso).hom_inv_id)
        exact congrArg _ ((e x).symm.trans ((congrArg _ h').trans (e y)))⟩)

/-- The functor `Sing |-|` on simplicial sets. -/
abbrev kanReplacement : SSet.{w} ⥤ SSet.{w} :=
  SSet.toTop ⋙ TopCat.toSSet

/-- The extension of a functor on small targets, made to have Kan complexes as values. -/
abbrev extension (H : Target.{0} n ⥤ SSet.{w}) : Target.{w} n ⥤ SSet.{w} :=
  (liftTarget.{w} n).lan.obj (H ⋙ kanReplacement)

/-- Natural weak equivalences of functors on small targets extend to all targets. -/
theorem areWeaklyEquivalent_extension {H H' : Target.{0} n ⥤ SSet.{w}}
    (h : AreWeaklyEquivalent H H') : AreWeaklyEquivalent (extension H) (extension H') := by
  induction h with
  | rel H H' h =>
    obtain ⟨τ, hτ⟩ := h
    refine .rel _ _ ⟨(liftTarget.{w} n).lan.map (Functor.whiskerRight τ kanReplacement),
      isWeakEquivalence_lan_map _ (fun _ => TopCat.kanComplex_toSSet_obj _)
        (fun _ => TopCat.kanComplex_toSSet_obj _) fun Z => ?_⟩
    refine IsWeakEquivalence.of_comp_left (Realization.isWeakEquivalence_sSetTopAdj_unit (H.obj Z))
      ?_
    have e := sSetTopAdj.unit.naturality (τ.app Z)
    exact e ▸ (hτ Z).comp (Realization.isWeakEquivalence_sSetTopAdj_unit _)
  | refl H => exact .refl _
  | symm H H' _ ih => exact ih.symm
  | trans H H' H'' _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- A functor with piece support, with Kan complexes as values at small targets, is weakly
equivalent to the extension of its restriction to small targets. -/
theorem areWeaklyEquivalent_extension_restrict {F : Target.{w} n ⥤ SSet.{w}}
    (hF : HasPieceSupport F) (hK : ∀ Z, SSet.KanComplex (F.obj ((liftTarget.{w} n).obj Z))) :
    AreWeaklyEquivalent F (extension (liftTarget.{w} n ⋙ F)) := by
  let L := liftTarget.{w} n
  have : F.IsLeftKanExtension (𝟙 (L ⋙ F)) := (isPointwiseLeftKanExtension hF).isLeftKanExtension
  let e := F.leftKanExtensionUnique (𝟙 (L ⋙ F)) (L.lan.obj (L ⋙ F)) (L.lanUnit.app (L ⋙ F))
  exact .trans _ _ _ (.rel _ _ ⟨e.hom, fun C => isWeakEquivalence_of_isIso (e.hom.app C)⟩)
    (.rel _ _ ⟨L.lan.map (Functor.whiskerLeft (L ⋙ F) sSetTopAdj.unit),
      isWeakEquivalence_lan_map _ hK (fun _ => TopCat.kanComplex_toSSet_obj _)
        fun _ => Realization.isWeakEquivalence_sSetTopAdj_unit _⟩)

/-- **Natural equivalences extend from small targets**: two functors from targets of any universe
to spaces which small pieces decide, with Kan complexes as values at small targets, are connected
by natural weak equivalences as soon as their restrictions to small targets are. -/
theorem areWeaklyEquivalent_of_liftTarget {F G : Target.{w} n ⥤ SSet.{w}}
    (hF : HasPieceSupport F) (hG : HasPieceSupport G)
    (hF' : ∀ Z, SSet.KanComplex (F.obj ((liftTarget.{w} n).obj Z)))
    (hG' : ∀ Z, SSet.KanComplex (G.obj ((liftTarget.{w} n).obj Z)))
    (h : AreWeaklyEquivalent (liftTarget.{w} n ⋙ F) (liftTarget.{w} n ⋙ G)) :
    AreWeaklyEquivalent F G :=
  .trans _ _ _ (areWeaklyEquivalent_extension_restrict hF hF')
    (.trans _ _ _ (areWeaklyEquivalent_extension h)
      (.symm _ _ (areWeaklyEquivalent_extension_restrict hG hG')))

end StandardForms.AnySize
