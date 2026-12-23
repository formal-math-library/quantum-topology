import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Gluing
import Mathlib.CategoryTheory.Adhesive.Basic

/-!
# Discs attached along a band

When a band `S` includes in labels `L` and in discs `D`, their pushout is covered by the images of
`L` and of `D`, which meet in the image of `S`, and each is isomorphic to its image.  Whether such
a pushout is weakly contractible depends only on the span up to weak equivalence.

## Main definitions

* `TangleGeneral.Glued.labPart g i`, `discPart g i`, `bandPart g i`: the three images.
* `TangleGeneral.Glued.labIso g i`, `discIso g i`, `bandIso g i`: the isomorphisms with them.

## Main results

* `TangleGeneral.Glued.isWeakEquivalence_toUnit_pushout_iff`
-/

open CategoryTheory Limits Opposite
open CartesianMonoidalCategory (toUnit toUnit_unique)

noncomputable section

namespace TangleGeneral.Glued

variable {S L D : SSet.{0}} (g : S ⟶ L) (i : S ⟶ D)

/-- The image of the labels. -/
abbrev labPart : (pushout g i).Subcomplex :=
  SSet.Subcomplex.range (pushout.inl g i)

/-- The image of the discs. -/
abbrev discPart : (pushout g i).Subcomplex :=
  SSet.Subcomplex.range (pushout.inr g i)

/-- The image of the band. -/
abbrev bandPart : (pushout g i).Subcomplex :=
  SSet.Subcomplex.range (g ≫ pushout.inl g i)

/-- The band lies in the labels. -/
theorem bandPart_le_labPart : bandPart g i ≤ labPart g i := by
  rintro c _ ⟨t, rfl⟩
  exact ⟨g.app c t, rfl⟩

/-- The band lies in the discs. -/
theorem bandPart_le_discPart : bandPart g i ≤ discPart g i := by
  rintro c _ ⟨t, rfl⟩
  exact ⟨i.app c t, ConcreteCategory.congr_hom (NatTrans.congr_app (pushout.condition (f := g)
    (g := i)).symm c) t⟩

/-- Labels and discs cover. -/
theorem labPart_sup_discPart : labPart g i ⊔ discPart g i = ⊤ := by
  refine eq_top_iff.2 fun c z _ => ?_
  rcases Types.eq_or_eq_of_isPushout
    ((IsPushout.of_hasPushout g i).map ((evaluation _ (Type 0)).obj c)) z with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact Or.inl ⟨y, hy⟩
  · exact Or.inr ⟨y, hy⟩

/-- Labels and discs meet in the band. -/
theorem labPart_inf_discPart [Mono g] : labPart g i ⊓ discPart g i ≤ bandPart g i := by
  rintro c z ⟨⟨y₁, h₁⟩, ⟨y₂, h₂⟩⟩
  obtain ⟨t, ht₁, -⟩ := (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit
    ((IsPushout.of_hasPushout g i).map ((evaluation _ (Type 0)).obj c)).isColimit
    ((mono_iff_injective _).1 (inferInstanceAs (Mono (g.app c)))) y₁ y₂).1 (h₁.trans h₂.symm)
  exact ⟨t, (congrArg ((pushout.inl g i).app c) ht₁).trans h₁⟩

/-- The labels are their image. -/
def labIso [Mono i] : L ≅ (labPart g i : SSet.{0}) :=
  haveI : Mono (pushout.inl g i) :=
    Adhesive.mono_of_isPushout_of_mono_right (IsPushout.of_hasPushout g i)
  asIso (SSet.Subcomplex.toRange (pushout.inl g i))

/-- The discs are their image. -/
def discIso [Mono g] : D ≅ (discPart g i : SSet.{0}) :=
  haveI : Mono (pushout.inr g i) :=
    Adhesive.mono_of_isPushout_of_mono_left (IsPushout.of_hasPushout g i)
  asIso (SSet.Subcomplex.toRange (pushout.inr g i))

/-- The band is its image. -/
def bandIso [Mono g] [Mono i] : S ≅ (bandPart g i : SSet.{0}) :=
  haveI : Mono (pushout.inl g i) :=
    Adhesive.mono_of_isPushout_of_mono_right (IsPushout.of_hasPushout g i)
  asIso (SSet.Subcomplex.toRange (g ≫ pushout.inl g i))

/-- The band in the labels. -/
theorem bandIso_hom_homOfLE_labPart [Mono g] [Mono i] :
    (bandIso g i).hom ≫ SSet.Subcomplex.homOfLE (bandPart_le_labPart g i) =
      g ≫ (labIso g i).hom :=
  (cancel_mono (labPart g i).ι).1 rfl

/-- The band in the discs. -/
theorem bandIso_hom_homOfLE_discPart [Mono g] [Mono i] :
    (bandIso g i).hom ≫ SSet.Subcomplex.homOfLE (bandPart_le_discPart g i) =
      i ≫ (discIso g i).hom :=
  (cancel_mono (discPart g i).ι).1
    (show g ≫ pushout.inl g i = i ≫ pushout.inr g i from pushout.condition)

variable {g i}

/-- **Weak contractibility of a pushout depends on the span up to weak equivalence.** -/
theorem isWeakEquivalence_toUnit_pushout_iff {S' L' D' : SSet.{0}} {g' : S' ⟶ L'} {i' : S' ⟶ D'}
    [Mono i] [Mono i'] {a : S ⟶ S'} {b : L ⟶ L'} {c : D ⟶ D'} (wg : g ≫ b = a ≫ g')
    (wi : i ≫ c = a ≫ i') (ha : Canon.IsWeakEquivalence a) (hb : Canon.IsWeakEquivalence b)
    (hc : Canon.IsWeakEquivalence c) :
    HigherCat.IsWeakEquivalence (toUnit (pushout g i)) ↔
      HigherCat.IsWeakEquivalence (toUnit (pushout g' i')) := by
  have h : Canon.IsWeakEquivalence (pushout.map g i g' i' b c a wg wi) :=
    Canon.IsWeakEquivalence.of_isPushout_map (IsPushout.of_hasPushout g i).flip
      (IsPushout.of_hasPushout g' i').flip wi wg (pushout.inr_desc _ _ _) (pushout.inl_desc _ _ _)
      ha hc hb
  rw [← HigherCat.Bridge.isWeakEquivalence_iff, ← HigherCat.Bridge.isWeakEquivalence_iff,
    ← toUnit_unique (pushout.map g i g' i' b c a wg wi ≫ toUnit _) (toUnit _)]
  exact Canon.IsWeakEquivalence.comp_iff_right h

end TangleGeneral.Glued
