import Canon.TangleGeneral.Glued.Proofs.AttachedDiscs
import Canon.TangleGeneral.Labels.Proofs.StartSets

/-!
# Singular simplices of paths by their starts

Gluing the singular simplices of the paths starting in two sets along those starting in both is
weakly contractible as soon as gluing their simplices on extended simplices is: restriction to
standard simplices is a weak equivalence.

## Main definitions

* `TangleGeneral.PathsTo.singStartsMap h`: singular simplices starting in a smaller set.

## Main results

* `TangleGeneral.PathsTo.isWeakEquivalence_toUnit_pushout_singStarts`
-/

open CategoryTheory HigherCat CobordismLow Simplicial Opposite Limits
open CartesianMonoidalCategory (toUnit toUnit_unique)

noncomputable section

namespace TangleGeneral.PathsTo

variable {X : Type} [TopologicalSpace X] {e : X} {A B C U V : Set X}

/-- Singular simplices starting in a smaller set, among those starting in a larger one. -/
abbrev singStartsMap (h : A ⊆ B) :
    TopCat.toSSet.obj (TopCat.of (StartsAt e A)) ⟶ TopCat.toSSet.obj (TopCat.of (StartsAt e B)) :=
  TopCat.toSSet.map (TopCat.ofHom (startsAtIncl h))

/-- They include. -/
theorem mono_singStartsMap (h : A ⊆ B) : Mono (singStartsMap (e := e) h) :=
  (NatTrans.mono_iff_mono_app _).2 fun c ↦ (mono_iff_injective _).2 fun _ _ he ↦
    ((TopCat.of (StartsAt e A)).toSSetObjEquiv c).injective (ContinuousMap.ext fun p ↦
      Subtype.ext (congrArg Subtype.val (congrArg
        (fun τ ↦ (TopCat.of (StartsAt e B)).toSSetObjEquiv c τ p) he) :))

/-- So do those on extended simplices. -/
theorem mono_extSing_startsAtIncl (h : A ⊆ B) :
    Mono (extSing.map (startsAtIncl (e := e) h)) :=
  (NatTrans.mono_iff_mono_app _).2 fun _ ↦ (mono_iff_injective _).2 fun _ _ he ↦
    ContinuousMap.ext fun p ↦ Subtype.ext
      (congrArg Subtype.val (ContinuousMap.congr_fun he p) :)

/-- **Singular simplices starting in two sets**, glued along those starting in both, are weakly
contractible when the simplices starting in either are. -/
theorem isWeakEquivalence_toUnit_pushout_singStarts (hC : A ∩ B = C) (hCA : C ⊆ A) (hCB : C ⊆ B)
    (h : HigherCat.IsWeakEquivalence (toUnit (eitherStart e A B : SSet.{0}))) :
    HigherCat.IsWeakEquivalence
      (toUnit (pushout (singStartsMap (e := e) hCA) (singStartsMap (e := e) hCB))) := by
  subst hC
  have := mono_singStartsMap (e := e) hCB
  have := mono_extSing_startsAtIncl (e := e) hCB
  have hext : HigherCat.IsWeakEquivalence (toUnit (pushout
      (extSing.map (startsAtIncl (e := e) hCA)) (extSing.map (startsAtIncl (e := e) hCB)))) := by
    have sq : IsPushout (SSet.Subcomplex.homOfLE (startsIn_mono (e := e) hCA))
        (SSet.Subcomplex.homOfLE (startsIn_mono (e := e) hCB))
        (SSet.Subcomplex.homOfLE (le_sup_left : startsIn e A ≤ eitherStart e A B))
        (SSet.Subcomplex.homOfLE (le_sup_right : startsIn e B ≤ eitherStart e A B)) :=
      SSet.Subcomplex.BicartSq.isPushout ⟨rfl, (startsIn_inter A B).symm⟩
    have sq' := sq.of_iso (startsInIso e (A ∩ B)).symm (startsInIso e A).symm
      (startsInIso e B).symm (Iso.refl _) (f' := extSing.map (startsAtIncl (e := e) hCA))
      (g' := extSing.map (startsAtIncl (e := e) hCB))
      (inl' := (startsInIso e A).hom ≫ SSet.Subcomplex.homOfLE
        (le_sup_left : startsIn e A ≤ eitherStart e A B))
      (inr' := (startsInIso e B).hom ≫ SSet.Subcomplex.homOfLE
        (le_sup_right : startsIn e B ≤ eitherStart e A B)) rfl rfl
      (by simp) (by simp)
    rw [← toUnit_unique (sq'.isoPushout.inv ≫ toUnit _) (toUnit _)]
    exact (isWeakEquivalence_of_isIso _).comp h
  refine (Glued.isWeakEquivalence_toUnit_pushout_iff (a := extSing.toSing _)
    (b := extSing.toSing _) (c := extSing.toSing _) ?_ ?_
    ((HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_toSing _))
    ((HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_toSing _))
    ((HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_toSing _))).1 hext
  · rfl
  · rfl

end TangleGeneral.PathsTo
