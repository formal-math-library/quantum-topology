import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Gluing
import Canon.TangleGeneral.Labels.Proofs.StartRetraction

/-!
# Paths starting in one of two sets

Let two open sets cover a space and contain sets `A` and `B`, so that the paths starting in `A`,
in `B` and in both are weakly equivalent to those starting in the open sets and in both of these.
Then the simplices of paths to a point starting in `A` or in `B` form a weakly contractible
simplicial set, covered by the simplices starting in `A` and those starting in `B`, with those
starting in both as common part.

## Main definitions

* `TangleGeneral.PathsTo.eitherStart e A B`: the simplices starting in `A` or in `B`.
* `TangleGeneral.PathsTo.startPart e A B C`: the part of those starting in `C`.
* `TangleGeneral.PathsTo.startPartIso`: a part as the simplices of a space of paths.

## Main results

* `TangleGeneral.PathsTo.isWeakEquivalence_toUnit_eitherStart`
-/

open CategoryTheory HigherCat CobordismLow Simplicial Opposite
open CartesianMonoidalCategory (toUnit toUnit_unique)

noncomputable section

namespace TangleGeneral.PathsTo

variable {S : Type} [TopologicalSpace S] {e : S} {A B C U V : Set S}

/-- The simplices starting in a smaller set are among those starting in a larger one. -/
theorem startsIn_mono (h : A ⊆ B) : startsIn e A ≤ startsIn e B :=
  fun _ _ hσ s => h (hσ s)

/-- Simplices starting in a smaller set: a weak equivalence when the paths are. -/
theorem isWeakEquivalence_homOfLE_startsIn (h : A ⊆ B)
    (hw : HigherCat.IsWeakEquivalence (extSing.map (startsAtIncl (e := e) h))) :
    HigherCat.IsWeakEquivalence (SSet.Subcomplex.homOfLE (startsIn_mono (e := e) h)) := by
  rw [(Iso.eq_inv_comp (startsInIso e A)).2 (show (startsInIso e A).hom ≫
    SSet.Subcomplex.homOfLE (startsIn_mono (e := e) h) = extSing.map (startsAtIncl (e := e) h) ≫
      (startsInIso e B).hom from rfl)]
  exact (isWeakEquivalence_of_isIso _).comp (hw.comp (isWeakEquivalence_of_isIso _))

variable (e A B)

/-- The simplices of paths to `e` that start in `A` or in `B`. -/
abbrev eitherStart : (extComplex (PathsTo e)).Subcomplex :=
  startsIn e A ⊔ startsIn e B

variable (C) in
/-- Those of them that start in `C`. -/
abbrev startPart : (eitherStart e A B : SSet.{0}).Subcomplex :=
  (startsIn e C).preimage (eitherStart e A B).ι

/-- A part inside the union, as the simplices of a space of paths. -/
def startPartIso (h : startsIn e C ≤ eitherStart e A B) :
    extComplex (StartsAt e C) ≅ (startPart e A B C : SSet.{0}) :=
  startsInIso e C ≪≫
    { hom := { app := fun c => ↾fun x => ⟨⟨x.1, h c x.2⟩, x.2⟩ }
      inv := (startsIn e C).fromPreimage (eitherStart e A B).ι }

variable {e A B}

/-- **Paths starting in one of two sets are weakly contractible** when, up to weak equivalence,
these sets and their common part are two open sets covering the space and their common part. -/
theorem isWeakEquivalence_toUnit_eitherStart (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) (hA : A ⊆ U) (hB : B ⊆ V)
    (hwA : HigherCat.IsWeakEquivalence (extSing.map (startsAtIncl (e := e) hA)))
    (hwB : HigherCat.IsWeakEquivalence (extSing.map (startsAtIncl (e := e) hB)))
    {C : Set S} (hC : A ∩ B = C) (hC' : C ⊆ U ∩ V)
    (hwC : HigherCat.IsWeakEquivalence (extSing.map (startsAtIncl (e := e) hC'))) :
    HigherCat.IsWeakEquivalence (toUnit (eitherStart e A B : SSet.{0})) := by
  subst hC
  have hl : startsIn e A ≤ startsIn e U := startsIn_mono hA
  have hr : startsIn e B ≤ startsIn e V := startsIn_mono hB
  have hm : HigherCat.IsWeakEquivalence (SSet.Subcomplex.homOfLE (inf_le_inf hl hr)) := by
    have hmid : ∀ (P P' : (extComplex (PathsTo e)).Subcomplex) (hle : P ≤ P'),
        P = startsIn e (A ∩ B) → P' = startsIn e (U ∩ V) →
          HigherCat.IsWeakEquivalence (SSet.Subcomplex.homOfLE hle) := by
      rintro P P' hle rfl rfl
      exact isWeakEquivalence_homOfLE_startsIn _ hwC
    exact hmid _ _ _ (startsIn_inter _ _).symm (startsIn_inter _ _).symm
  have h : Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE (sup_le_sup hl hr)) :=
    Canon.IsWeakEquivalence.of_isPushout_map
      (SSet.Subcomplex.BicartSq.isPushout (A₁ := _ ⊓ _) (A₂ := startsIn e A)
        (A₃ := startsIn e B) (A₄ := _ ⊔ _) ⟨rfl, rfl⟩)
      (SSet.Subcomplex.BicartSq.isPushout (A₁ := _ ⊓ _) (A₂ := startsIn e U)
        (A₃ := startsIn e V) (A₄ := _ ⊔ _) ⟨rfl, rfl⟩)
      rfl rfl rfl rfl ((HigherCat.Bridge.isWeakEquivalence_iff _).2 hm)
      ((HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_homOfLE_startsIn _ hwA))
      ((HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_homOfLE_startsIn _ hwB))
  rw [← toUnit_unique (SSet.Subcomplex.homOfLE (sup_le_sup hl hr) ≫ toUnit _) (toUnit _)]
  exact ((HigherCat.Bridge.isWeakEquivalence_iff _).1 h).comp
    (isWeakEquivalence_toUnit_startsIn_sup hU hV hUV)

end TangleGeneral.PathsTo
