import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance
import Canon.TangleGeneral.Generation.Proofs.PathBoundary
import Canon.TangleGeneral.Glued.Proofs.AttachedDiscs

/-!
# A band put at the end of a cylinder

A map `lev` of a band into labels is replaced by the inclusion of the band at the end of its
mapping cylinder, whose retraction to the labels is a weak equivalence restricting to `lev` on the
band.  If `lev` is homotopic to another map, the weak contractibility of the discs attached along
the band may be read on any weakly equivalent span through that map.

## Main definitions

* `TangleGeneral.Glued.bandCylinder lev`, `cylinderEnd lev`: the cylinder and the band at its end.
* `TangleGeneral.Glued.cylinderDesc lev H h`: maps out of the cylinder.

## Main results

* `TangleGeneral.Glued.mono_cylinderEnd`
* `TangleGeneral.Glued.isWeakEquivalence_toUnit_pushout_cylinderEnd_iff`
-/

open CategoryTheory MonoidalCategory Limits Opposite Simplicial
open CartesianMonoidalCategory (toUnit fst)

noncomputable section

namespace TangleGeneral.Glued

variable {S A : SSet.{0}} (lev : S ⟶ A)

/-- The mapping cylinder of the band. -/
abbrev bandCylinder : SSet.{0} :=
  pushout lev (SSet.ι₀ : S ⟶ S ⊗ Δ[1])

/-- The band at the end of its cylinder. -/
abbrev cylinderEnd : S ⟶ bandCylinder lev :=
  SSet.ι₁ ≫ pushout.inr lev SSet.ι₀

/-- **The band includes at the end of its cylinder.** -/
instance mono_cylinderEnd : Mono (cylinderEnd lev) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun l ↦ (mono_iff_injective _).2 fun x y e ↦ ?_
  classical
  let sq := (IsPushout.of_hasPushout lev (SSet.ι₀ : S ⟶ S ⊗ Δ[1])).map
    ((evaluation _ (Type 0)).obj l)
  let tag : (S ⊗ Δ[1]).obj l ⟶ Option ((S ⊗ Δ[1]).obj l) := ↾fun p ↦
    if ∃ z, (SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app l z = p then none else some p
  have hw : ((evaluation _ (Type 0)).obj l).map lev ≫ (↾fun _ ↦ none) =
      ((evaluation _ (Type 0)).obj l).map (SSet.ι₀ : S ⟶ S ⊗ Δ[1]) ≫ tag := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    exact (if_pos ⟨z, rfl⟩).symm
  have he : ∀ v, tag ((SSet.ι₁ : S ⟶ S ⊗ Δ[1]).app l v) =
      some ((SSet.ι₁ : S ⟶ S ⊗ Δ[1]).app l v) := fun v ↦
    if_neg fun ⟨z, hz⟩ ↦ Generation.ι₀_app_ne_ι₁_app z v hz
  have hd := fun v ↦ ConcreteCategory.congr_hom (sq.inr_desc (↾fun _ ↦ none) tag hw) v
  refine congrArg Prod.fst (Option.some.inj ((he x).symm.trans (Eq.trans ?_ (he y))))
  exact (hd _).symm.trans ((congrArg (fun w ↦ sq.desc (↾fun _ ↦ none) tag hw w) e).trans (hd _))

variable {lev}

/-- The labels include in the cylinder by a weak equivalence. -/
theorem isWeakEquivalence_inl_bandCylinder :
    Canon.IsWeakEquivalence (pushout.inl lev (SSet.ι₀ : S ⟶ S ⊗ Δ[1])) :=
  have : Mono (SSet.ι₀ : S ⟶ S ⊗ Δ[1]) := mono_of_mono_fac (SSet.ι₀_fst S)
  Canon.IsWeakEquivalence.of_isPushout_map (A := S) (B := S) (C := A) (P := A)
    (i := 𝟙 S) (j := lev) (k := lev) (l := 𝟙 A) (IsPushout.of_horiz_isIso ⟨by simp⟩)
    (IsPushout.of_hasPushout lev (SSet.ι₀ : S ⟶ S ⊗ Δ[1])).flip (a := 𝟙 S) (b := SSet.ι₀)
    (c := 𝟙 A) (by simp) (by simp) (pushout.condition) (by simp) (.of_isIso _)
    (Canon.isWeakEquivalence_ι S).1 (.of_isIso _)

variable (lev) {B : SSet.{0}}

/-- Maps out of the cylinder. -/
def cylinderDesc (v : A ⟶ B) (H : S ⊗ Δ[1] ⟶ B) (h : SSet.ι₀ ≫ H = lev ≫ v) :
    bandCylinder lev ⟶ B :=
  pushout.desc v H h.symm

/-- On the band they are the end of the homotopy. -/
theorem cylinderEnd_desc (v : A ⟶ B) (H : S ⊗ Δ[1] ⟶ B) (h : SSet.ι₀ ≫ H = lev ≫ v) :
    cylinderEnd lev ≫ cylinderDesc lev v H h = SSet.ι₁ ≫ H := by
  rw [cylinderEnd, Category.assoc, cylinderDesc, pushout.inr_desc]

/-- They are weak equivalences if they are on the labels. -/
theorem isWeakEquivalence_cylinderDesc {v : A ⟶ B} (H : S ⊗ Δ[1] ⟶ B)
    (h : SSet.ι₀ ≫ H = lev ≫ v) (hv : Canon.IsWeakEquivalence v) :
    Canon.IsWeakEquivalence (cylinderDesc lev v H h) := by
  refine (Canon.IsWeakEquivalence.comp_iff_right isWeakEquivalence_inl_bandCylinder).1 ?_
  rwa [cylinderDesc, pushout.inl_desc]

/-- Reading the cylinder by the retraction to the labels. -/
def cylinderRead (read : A ⟶ B) : bandCylinder lev ⟶ B :=
  cylinderDesc lev read (fst _ _ ≫ lev ≫ read) (by rw [SSet.ι₀_fst_assoc])

/-- On the band it reads the band. -/
theorem cylinderEnd_read (read : A ⟶ B) : cylinderEnd lev ≫ cylinderRead lev read = lev ≫ read := by
  rw [cylinderRead, cylinderEnd_desc, SSet.ι₁_fst_assoc]

/-- It is a weak equivalence when reading is. -/
theorem isWeakEquivalence_cylinderRead {read : A ⟶ B} (h : Canon.IsWeakEquivalence read) :
    Canon.IsWeakEquivalence (cylinderRead lev read) :=
  isWeakEquivalence_cylinderDesc lev _ _ h

variable {D S' A' D' : SSet.{0}} {i : S ⟶ D} {g' : S' ⟶ A'} {i' : S' ⟶ D'}

/-- **Discs attached at the end of a cylinder** are weakly contractible when a weakly equivalent
span is, reached through a map homotopic to the band. -/
theorem isWeakEquivalence_toUnit_pushout_cylinderEnd_iff [Mono i] [Mono i']
    (H : S ⊗ Δ[1] ⟶ A) (h₀ : SSet.ι₀ ≫ H = lev) {a : S ⟶ S'} {b : A ⟶ A'} {c : D ⟶ D'}
    (wg : (SSet.ι₁ ≫ H) ≫ b = a ≫ g') (wi : i ≫ c = a ≫ i')
    (ha : Canon.IsWeakEquivalence a) (hb : Canon.IsWeakEquivalence b)
    (hc : Canon.IsWeakEquivalence c) :
    HigherCat.IsWeakEquivalence (toUnit (pushout (cylinderEnd lev) i)) ↔
      HigherCat.IsWeakEquivalence (toUnit (pushout g' i')) :=
  isWeakEquivalence_toUnit_pushout_iff
    (b := cylinderDesc lev b (H ≫ b) (by rw [← Category.assoc, h₀]))
    (by rw [cylinderEnd_desc, ← Category.assoc, wg]) wi ha
    (isWeakEquivalence_cylinderDesc lev _ _ hb) hc

end TangleGeneral.Glued
