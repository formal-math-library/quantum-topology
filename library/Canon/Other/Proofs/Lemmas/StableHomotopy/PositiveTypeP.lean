import Canon.Other.Proofs.Lemmas.StableHomotopy.ClassDifference
import Canon.Other.Proofs.Lemmas.StableHomotopy.EquatorDetection
import Canon.Other.Proofs.Lemmas.StableHomotopy.EquatorEquivalence
import Canon.Other.Proofs.Lemmas.StableHomotopy.EquatorSquare
import Canon.Other.Proofs.Lemmas.StableHomotopy.SigmaSuspension
import Canon.Other.Proofs.Lemmas.StableHomotopy.SpanCompatibility
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereSourceDetection
import Canon.Other.Proofs.Lemmas.StableHomotopy.StableSpanPositiveLeg

/-!
# Positive theories have Type P

A class that dies on evaluating the twisted loops of an equator dies on the suspension of the
equator by the sign representation. On the equator the class of the sphere of a reflection positive
theory is a twist of an underlying class, so it dies there as soon as it dies underneath, which it
does: underneath the value of a loop at a time can be moved to an end.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Spectrum
open StableSymmetryType.Splitting (trivialBorelMap)
open scoped unitInterval in
/-- Underneath, the value of a loop at any time is homotopic to the base point. -/
theorem borelForgetClasses_map_twistEval (X : BorelSpectrum TwoGroup) :
    borelForgetClasses.map ((borelEquivalences TwoGroup).Q.map (twistEval X)) =
      stableEquivalences.Q.map (Spectrum.trivialMap (twistLoop X).V X.V) := by
  rw [borelForgetClasses_map_Q]
  let m : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let H : (twistLoop X).V ⟶ X.V.paths :=
    { app := fun n => ⟨fun p => (⟨fun s => asPath p (m * unitInterval.symm s),
          (asPath p).continuous.comp (continuous_const.mul unitInterval.continuous_symm)⟩ :
            C(I, X.V.space n)),
        ContinuousMap.continuous_of_continuous_uncurry _
          (Continuous.eval (F := Path (X.V.base n) (X.V.base n)) continuous_fst
            ((continuous_const.mul unitInterval.continuous_symm).comp continuous_snd))⟩
      map_base := fun _ => rfl
      comm := fun _ _ _ => rfl }
  refine Q_map_eq_of_homotopy H ?_ ?_
  · exact Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun p =>
      congrArg (asPath p) ((congrArg (m * ·) unitInterval.symm_zero).trans (mul_one m)))
  · exact Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun p =>
      (congrArg (asPath p) ((congrArg (m * ·) unitInterval.symm_one).trans (mul_zero m))).trans
        (asPath p).source)

/-- Evaluating twisted loops is natural in the Borel homotopy category. -/
theorem twistLoopClasses_map_comp_twistEval {X Y : BorelSpectrum TwoGroup}
    (u : BorelHomotopyClasses X Y) :
    twistLoopClasses.map u ≫ (borelEquivalences TwoGroup).Q.map (twistEval Y) =
      (borelEquivalences TwoGroup).Q.map (twistEval X) ≫ u := by
  let τ : twistLoopClasses ⟶ 𝟭 (BorelHomotopyCategory TwoGroup) :=
    Localization.Construction.natTransExtension
      { app := fun W => (borelEquivalences TwoGroup).Q.map (twistEval W)
        naturality := fun V W φ =>
          ((borelEquivalences TwoGroup).Q.map_comp (twistLoopFunctor.map φ) (twistEval W)).symm.trans
            ((congrArg _ (twistEval_naturality φ)).trans
              ((borelEquivalences TwoGroup).Q.map_comp _ _)) }
  have e : ∀ W, τ.app ((borelEquivalences TwoGroup).Q.obj W) =
      (borelEquivalences TwoGroup).Q.map (twistEval W) := fun W =>
    congr_app (Localization.Construction.whiskerLeft_natTransExtension _) W
  have h := τ.naturality u
  erw [e, e] at h
  exact h

/-- A class that dies on the values of a map into twisted loops dies on the adjoint of the map. -/
theorem eq_trivial_of_comp_eval {E S T : BorelSpectrum TwoGroup} (η : E ⟶ twistLoop S)
    (d : BorelHomotopyClasses S T)
    (hker : ∀ φ : BorelHomotopyClasses E (twistLoop T),
      φ ≫ (borelEquivalences TwoGroup).Q.map (twistEval T) =
          (borelEquivalences TwoGroup).Q.map (trivialBorelMap E T) →
        φ = (borelEquivalences TwoGroup).Q.map (trivialBorelMap E (twistLoop T)))
    (h : (borelEquivalences TwoGroup).Q.map (η ≫ twistEval S) ≫ d =
      (borelEquivalences TwoGroup).Q.map (trivialBorelMap E T)) :
    (borelEquivalences TwoGroup).Q.map ((sigmaAdjunction.homEquiv E S).symm η) ≫ d =
      (borelEquivalences TwoGroup).Q.map (trivialBorelMap (sigmaSuspension E) T) := by
  let A := sigmaClassesAdjunction.homEquiv ((borelEquivalences TwoGroup).Q.obj E)
    ((borelEquivalences TwoGroup).Q.obj T)
  refine A.injective ?_
  refine (Adjunction.homEquiv_naturality_right _ _ d).trans ?_
  refine (congrArg (· ≫ twistLoopClasses.map d) ((sigmaClassesAdjunction_homEquiv_Q _).trans
    (congrArg (borelEquivalences TwoGroup).Q.map
      ((sigmaAdjunction.homEquiv E S).apply_symm_apply η)))).trans ?_
  refine Eq.trans ?_ (sigmaClassesAdjunction_homEquiv_Q _).symm
  refine (hker _ ?_).trans (congrArg _ (Action.Hom.ext (Spectrum.Hom.ext (funext fun n =>
    ContinuousMap.ext fun _ => Path.ext rfl))))
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg _ (twistLoopClasses_map_comp_twistEval d)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ d) ((borelEquivalences TwoGroup).Q.map_comp _ _).symm).trans h

/-- A class between twists whose restriction along an equivalence is trivial underneath comes from
a trivial class. -/
theorem eq_trivial_of_forget_comp {E : BorelSpectrum TwoGroup} {Y T : Spectrum}
    {κ : E ⟶ gammaTwistFunctor.obj Y} (hκ : borelEquivalences TwoGroup κ)
    (w : HomotopyClasses Y T)
    (h : borelForgetClasses.map ((borelEquivalences TwoGroup).Q.map κ ≫ gammaTwistClasses.map w) =
      stableEquivalences.Q.map (Spectrum.trivialMap E.V (gammaTwistFunctor.obj T).V)) :
    w = stableEquivalences.Q.map (Spectrum.trivialMap Y T) := by
  have : IsIso (stableEquivalences.Q.map κ.hom) := MorphismProperty.Q_inverts _ _ hκ
  refine eq_trivial_of_forget_twist w ((cancel_epi (stableEquivalences.Q.map κ.hom)).1 ?_)
  refine ((congrArg (· ≫ _) (borelForgetClasses_map_Q κ)).symm.trans
    ((borelForgetClasses.map_comp _ _).symm.trans h)).trans ?_
  exact (Q_comp_trivialMap _).symm

namespace StableSymmetryType.Splitting

variable {P : StableSymmetryType} {n : ℕ} (hn : 0 < n)
  (σ : P.Splitting (n - 1) n (disjoint_last_auxiliary hn)) {J : Spectrum}

/-- The class of the sphere carried to `Σⁿ MTHₙ^β`. -/
abbrev sphereInBulk : BorelHomotopyClasses
    ((P.sphereFibration n hn).borelSource (σ.sphereSymmetry hn)) (σ.theorySpan hn).bulk :=
  (borelEquivalences TwoGroup).Q.map (σ.sphereClass hn) ≫ (σ.sphereTargetIso hn).inv

/-- A reflection positive theory has Type P, given an equator: a map `η` into the twisted loops of
the sphere's source whose values are the twist of a class `c` on the boundary, with an adjoint
onto the bottom group of the source. -/
theorem isTypeP_toBulk_of_equator (hJ : IsAndersonDual J) {E : BorelSpectrum TwoGroup}
    {Y : Spectrum} (η : E ⟶ twistLoop ((P.sphereFibration n hn).borelSource (σ.sphereSymmetry hn)))
    {κ : E ⟶ gammaTwistFunctor.obj Y} (hκ : borelEquivalences TwoGroup κ)
    (c : HomotopyClasses Y (σ.theorySpan hn).positive)
    (hsquare : (borelEquivalences TwoGroup).Q.map (η ≫ twistEval _) ≫ σ.sphereInBulk hn =
      (borelEquivalences TwoGroup).Q.map κ ≫ gammaTwistClasses.map c ≫
        (Localization.Construction.wIso (σ.theorySpan hn).proj
          (σ.borelEquivalences_toPositive _ _)).inv ≫
        (borelEquivalences TwoGroup).Q.map (σ.theorySpan hn).incl)
    (hker : ∀ φ : BorelHomotopyClasses E (twistLoop (reflectionTarget J n)),
      φ ≫ (borelEquivalences TwoGroup).Q.map (twistEval _) =
          (borelEquivalences TwoGroup).Q.map (trivialBorelMap _ _) →
        φ = (borelEquivalences TwoGroup).Q.map (trivialBorelMap _ _))
    (hbot : ∀ k < (n : ℤ), Subsingleton ((sigmaSuspension E).V.StableHomotopyGroup k))
    (honto : Function.Surjective (stableHomotopyMap ((sigmaAdjunction.homEquiv _ _).symm η).hom n))
    (hfix : ∀ g x, stableHomotopyMap
      (show (sigmaSuspension E).V ⟶ (sigmaSuspension E).V from (sigmaSuspension E).ρ g) n x = x)
    (x : ReflectionPositiveTheoryClasses (σ.theorySpan hn) J n) :
    σ.IsTypeP hn (HomotopyPullbackClasses.toBulk x) := by
  let Q := (borelEquivalences TwoGroup).Q
  let v := HomotopyPullbackClasses.toBulk x
  let g := HomotopyPullbackClasses.toPositive x
  have hw : Q.map (η ≫ twistEval _) ≫ σ.sphereInBulk hn ≫ v =
      Q.map κ ≫ gammaTwistClasses.map (c ≫ g) := by
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) hsquare)).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (Q.map κ ≫ ·) ?_)
    refine ((Category.assoc _ _ _).trans ?_).trans (gammaTwistClasses.map_comp c g).symm
    refine congrArg (gammaTwistClasses.map c ≫ ·) ((Category.assoc _ _ _).trans ?_)
    refine (Iso.inv_comp_eq _).2 ?_
    exact incl_comp_toBulk x
  have hcg : c ≫ g = stableEquivalences.Q.map (Spectrum.trivialMap _ _) := by
    refine eq_trivial_of_forget_comp hκ _ ((congrArg borelForgetClasses.map hw).symm.trans ?_)
    refine (congrArg borelForgetClasses.map ((congrArg (· ≫ _) (Q.map_comp η (twistEval _))).trans
      (Category.assoc _ _ _))).trans ?_
    rw [Functor.map_comp, Functor.map_comp, borelForgetClasses_map_twistEval,
      borelForgetClasses_map_Q]
    refine (congrArg (stableEquivalences.Q.map η.hom ≫ ·) (Q_trivialMap_comp _)).trans ?_
    refine (stableEquivalences.Q.map_comp _ _).symm.trans ?_
    exact congrArg stableEquivalences.Q.map
      (Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun _ => rfl))
  have he : Q.map (η ≫ twistEval _) ≫ σ.sphereInBulk hn ≫ v =
      Q.map (trivialBorelMap _ _) := by
    refine hw.trans ((congrArg (Q.map κ ≫ ·) ((congrArg gammaTwistClasses.map hcg).trans
      (gammaTwistClasses_map_trivial _ _))).trans (comp_Q_trivialBorelMap _))
  refine (Category.assoc _ _ _).symm.trans ?_
  exact σ.eq_trivial_of_comp_borelSource hn hJ _ _ hbot honto hfix
    ((congrArg (Q.map _ ≫ ·) (Category.assoc _ _ _)).trans
      ((congrArg (Q.map _ ≫ ·) (Category.assoc _ _ _).symm).trans
        (eq_trivial_of_comp_eval η _ hker he)))

/-- A reflection positive theory has Type P. -/
theorem isTypeP_toBulk (hJ : IsAndersonDual J) (h₁ : n = 1 → P.HasTimeReversal)
    (x : ReflectionPositiveTheoryClasses (σ.theorySpan hn) J n) :
    σ.IsTypeP hn (HomotopyPullbackClasses.toBulk x) := by
  obtain ⟨c, hc⟩ := σ.exists_equatorSquare hn h₁
  have : Subsingleton ((reflectionTarget J n).V.loop.StableHomotopyGroup (n - 1 : ℕ)) :=
    hJ.subsingleton_loop_twist (k := n - 1) (n := n) (by omega)
  have he := stableEquivalences_equatorLoop (equatorCoords n)
  have := subsingleton_classes_equatorSpectrum he (card_equatorCoords hn)
    (F := (reflectionTarget J n).V.loop)
  exact σ.isTypeP_toBulk_of_equator hn hJ (σ.equatorUnit hn) he c hc
    eq_trivial_of_comp_twistEval_of_subsingleton
    (fun _ hk => subsingleton_sigmaSuspension_equator hn he hk)
    (σ.surjective_equatorAdjoint hn) (stableHomotopyMap_sigmaSuspension_equator he) x

end StableSymmetryType.Splitting

end StableHomotopy

end Canon

end
