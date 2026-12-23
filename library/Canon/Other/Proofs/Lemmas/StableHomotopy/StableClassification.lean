import Canon.Other.Proofs.Lemmas.StableHomotopy.PullbackProjections
import Canon.Other.Proofs.Lemmas.StableHomotopy.SpanCompatibility
import Canon.Other.Proofs.Lemmas.StableHomotopy.StableSpanPositiveLeg
import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistClasses
import Canon.Other.Proofs.StableHomotopy.StableRestriction

/-!
# Stable theories are the reflection positive ones

The restriction of stable theories is a bijection onto reflection positive theories as soon as
restriction from the stable bulk is a bijection onto the theories of Type P, positive theories
have Type P, a class on the twist of `MTH` is determined by its underlying class and its
restriction, and a theory is determined by its two projections if one of them is a restriction.
-/

noncomputable section

namespace Canon.StableHomotopy.StableSymmetryType.Splitting

open CategoryTheory

variable {P : StableSymmetryType} {n : ℕ} (hn : 0 < n)
  (σ : P.Splitting (n - 1) n (disjoint_last_auxiliary hn)) {J : Spectrum}

/-- The twist of the positive part, carried to the stable bulk, is the part with reflection
structure of a class on the stable span. -/
theorem incl_toBulk_ofPositive (u : HomotopyClasses P.stableBordismSpectrum (theoryTarget J n)) :
    (borelEquivalences TwoGroup).Q.map (σ.stableSpan hn).incl ≫
        HomotopyPullbackClasses.toBulk (HomotopyPullbackClasses.ofPositive (fun _ _ _ hg => gammaTwistFunctor_map_mem hg)
          (σ.stableSpan_incl_mem_borelEquivalences hn) u) =
      (borelEquivalences TwoGroup).Q.map (σ.stableSpan hn).proj ≫ gammaTwistClasses.map u :=
 by
  refine (incl_comp_toBulk (X := σ.stableSpan hn) _).trans ?_
  exact congrArg (_ ≫ ·) (congrArg (fun z => gammaTwistClasses.map z)
    (HomotopyPullbackClasses.toPositive_ofPositive (WC := borelEquivalences TwoGroup)
      (fun _ _ _ hg => gammaTwistFunctor_map_mem hg)
      (σ.stableSpan_incl_mem_borelEquivalences hn) u))

/-- Stable theories with one restriction are equal, when restriction from the stable bulk is
injective. -/
theorem injective_stableRestriction
    (hinj : Function.Injective fun w : BorelHomotopyClasses (P.stableReflectionSpectrum hn)
      (reflectionTarget J n) =>
        (borelEquivalences TwoGroup).Q.map (σ.stabilisation hn).bulk ≫ w) :
    Function.Injective (σ.stableRestriction hn (J := J)) := by
  intro u u' h
  have hy := congrArg HomotopyPullbackClasses.toBulk h
  simp only [stableRestriction] at hy
  rw [HomotopyPullbackClasses.toBulk_restrict, HomotopyPullbackClasses.toBulk_restrict] at hy
  have hp := (σ.incl_toBulk_ofPositive hn u).symm.trans
    ((congrArg (_ ≫ ·) (hinj hy)).trans (σ.incl_toBulk_ofPositive hn u'))
  exact gammaTwist_map_injective ((Iso.cancel_iso_hom_left (Localization.Construction.wIso _
    (σ.stableSpan_proj_mem_borelEquivalences hn)) _ _).1 hp)

/-- A class is the twist of a stable one when it is determined by its underlying class and its
restriction, and it restricts to a twist. -/
theorem exists_eq_gammaTwistClasses {C M T : Spectrum} (i : C ⟶ M)
    (hL : ∀ G G' : BorelHomotopyClasses (gammaTwistFunctor.obj M) (gammaTwistFunctor.obj T),
      borelForgetClasses.map G = borelForgetClasses.map G' →
      (borelEquivalences TwoGroup).Q.map (gammaTwistFunctor.map i) ≫ G =
        (borelEquivalences TwoGroup).Q.map (gammaTwistFunctor.map i) ≫ G' → G = G')
    (G : BorelHomotopyClasses (gammaTwistFunctor.obj M) (gammaTwistFunctor.obj T))
    (g : HomotopyClasses C T)
    (hg : (borelEquivalences TwoGroup).Q.map (gammaTwistFunctor.map i) ≫ G =
      gammaTwistClasses.map g) :
    ∃ u : HomotopyClasses M T, G = gammaTwistClasses.map u ∧ stableEquivalences.Q.map i ≫ u = g := by
  let e := forgetTwistIso
  let u : HomotopyClasses M T := (e.app (stableEquivalences.Q.obj M)).inv ≫
    borelForgetClasses.map G ≫ (e.app (stableEquivalences.Q.obj T)).hom
  have hu : borelForgetClasses.map (gammaTwistClasses.map u) = borelForgetClasses.map G :=
    (cancel_mono (e.app (stableEquivalences.Q.obj T)).hom).1
      ((e.hom.naturality u).trans (Iso.hom_inv_id_assoc (e.app (stableEquivalences.Q.obj M)) _))
  have hi : gammaTwistClasses.map (stableEquivalences.Q.map i ≫ u) =
      (borelEquivalences TwoGroup).Q.map (gammaTwistFunctor.map i) ≫ gammaTwistClasses.map u :=
    (gammaTwistClasses.map_comp _ _).trans (congrArg (· ≫ _) (gammaTwistClasses_map_Q i))
  have hc : stableEquivalences.Q.map i ≫ u = g := by
    refine (cancel_epi (e.app (stableEquivalences.Q.obj C)).hom).1 ?_
    refine (e.hom.naturality _).symm.trans (Eq.trans ?_ (e.hom.naturality g))
    refine congrArg (· ≫ (e.app (stableEquivalences.Q.obj T)).hom) ?_
    refine (congrArg borelForgetClasses.map hi).trans ?_
    refine (borelForgetClasses.map_comp _ _).trans ?_
    exact (congrArg (_ ≫ ·) hu).trans
      ((borelForgetClasses.map_comp _ _).symm.trans (congrArg borelForgetClasses.map hg))
  exact ⟨u, hL _ _ hu.symm (hg.trans ((congrArg gammaTwistClasses.map hc).symm.trans hi)), hc⟩

/-- Every reflection positive theory is the restriction of a stable one. -/
theorem surjective_stableRestriction
    (hbulk : ∀ v, σ.IsTypeP hn v → ∃ w : BorelHomotopyClasses (P.stableReflectionSpectrum hn)
      (reflectionTarget J n),
        (borelEquivalences TwoGroup).Q.map (σ.stabilisation hn).bulk ≫ w = v)
    (hP : ∀ x : ReflectionPositiveTheoryClasses (σ.theorySpan hn) J n, σ.IsTypeP hn (HomotopyPullbackClasses.toBulk x))
    (hL : ∀ G G' : BorelHomotopyClasses (gammaTwistFunctor.obj P.stableBordismSpectrum)
        (gammaTwistFunctor.obj (theoryTarget J n)),
      borelForgetClasses.map G = borelForgetClasses.map G' →
      (borelEquivalences TwoGroup).Q.map
          (gammaTwistFunctor.map (σ.stabilisation hn).positive) ≫ G =
        (borelEquivalences TwoGroup).Q.map
          (gammaTwistFunctor.map (σ.stabilisation hn).positive) ≫ G' → G = G')
    (hU : ∀ (x : ReflectionPositiveTheoryClasses (σ.theorySpan hn) J n) (u),
      HomotopyPullbackClasses.toBulk (σ.stableRestriction hn u) = HomotopyPullbackClasses.toBulk x →
        HomotopyPullbackClasses.toPositive (σ.stableRestriction hn u) = HomotopyPullbackClasses.toPositive x → σ.stableRestriction hn u = x) :
    Function.Surjective (σ.stableRestriction hn (J := J)) := by
  intro x
  obtain ⟨w, hw⟩ := hbulk _ (hP x)
  let pinv := (Localization.Construction.wIso _ (σ.stableSpan_proj_mem_borelEquivalences hn))
  let G : BorelHomotopyClasses (gammaTwistFunctor.obj P.stableBordismSpectrum)
      (gammaTwistFunctor.obj (theoryTarget J n)) :=
    pinv.inv ≫ (borelEquivalences TwoGroup).Q.map (σ.stableSpan hn).incl ≫ w
  have hG : (borelEquivalences TwoGroup).Q.map (σ.stableSpan hn).proj ≫ G =
      (borelEquivalences TwoGroup).Q.map (σ.stableSpan hn).incl ≫ w :=
    pinv.hom_inv_id_assoc _
  let pX := Localization.Construction.wIso (σ.theorySpan hn).proj
    (σ.borelEquivalences_toPositive _ _)
  have hg : (borelEquivalences TwoGroup).Q.map
      (gammaTwistFunctor.map (σ.stabilisation hn).positive) ≫ G =
        gammaTwistClasses.map (HomotopyPullbackClasses.toPositive x) := by
    refine (Iso.cancel_iso_hom_left pX _ _).1 ?_
    refine Eq.trans ?_ (incl_comp_toBulk x)
    let Q := (borelEquivalences TwoGroup).Q
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) ((Q.map_comp _ _).symm.trans
      (congrArg Q.map (σ.stabilisation hn).proj_comm))).trans ?_)
    refine (congrArg (· ≫ G) (Q.map_comp _ _)).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (_ ≫ ·) hG).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ w) ((Q.map_comp _ _).symm.trans
      (congrArg Q.map (σ.stabilisation hn).incl_comm.symm))).trans ?_
    exact (congrArg (· ≫ w) (Q.map_comp _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hw))
  obtain ⟨u, hu, hcu⟩ := exists_eq_gammaTwistClasses (σ.stabilisation hn).positive hL G _ hg
  refine ⟨u, hU x u ?_ ?_⟩
  · refine (HomotopyPullbackClasses.toBulk_restrict _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) hw)
    refine (Iso.cancel_iso_hom_left (Localization.Construction.wIso _
      (σ.stableSpan_incl_mem_borelEquivalences hn)) _ _).1 ?_
    exact (σ.incl_toBulk_ofPositive hn u).trans ((congrArg (_ ≫ ·) hu.symm).trans hG)
  · exact (HomotopyPullbackClasses.toPositive_restrict _ _).trans
      ((congrArg (_ ≫ ·) (HomotopyPullbackClasses.toPositive_ofPositive _ _ u)).trans hcu)

end Canon.StableHomotopy.StableSymmetryType.Splitting

end
