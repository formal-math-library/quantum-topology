import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelExactness
import Canon.Other.Proofs.Lemmas.StableHomotopy.RealExponential
import Canon.Other.Proofs.Lemmas.StableHomotopy.StableClassification

/-!
# Torsion classes are discrete

Multiplication by `m` on the loops of a shift is natural in Borel spectra. On a twist it is the
twist of the multiplication, after the two loop coordinates are exchanged. So the twist of a
torsion class followed by a map into a Borel spectrum whose stable homotopy is uniquely divisible
is trivial.

## Main statements

* `Canon.StableHomotopy.gammaTwistClasses_map_comp_eq_trivial`
* `Canon.StableHomotopy.StableSymmetryType.Splitting.forgetPositivity_stableRestriction_comp_eq_trivial`:
  the part with reflection structure of a torsion stable theory lifts to the discrete target.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Spectrum
open StableSymmetryType.Splitting (trivialBorelMap)

namespace Spectrum

open scoped unitInterval

variable {E F : Spectrum}

/-- Multiples of loops commute with maps of spectra. -/
theorem loopMap_comp_loopMultiple (φ : E ⟶ F) (m : ℕ) :
    loopMap φ ≫ F.loopMultiple m = E.loopMultiple m ≫ loopMap φ := by
  refine Hom.ext (funext fun k => ContinuousMap.ext fun p => ?_)
  change iterateLoop m (loopApp φ p) = loopApp φ (iterateLoop m (asPath p))
  induction m with
  | zero => exact Path.ext (funext fun _ => (φ.map_base k).symm)
  | succ m ih =>
    rw [iterateLoop, iterateLoop, ih]
    refine Path.ext (funext fun s => ?_)
    simp only [Path.trans_apply, loopApp, Path.cast_coe, Path.map_coe, Function.comp_apply]
    split_ifs <;> rfl

/-- A loop of loops with the two coordinates exchanged. -/
def transposeLoops (E : Spectrum) : (E.loop.shift 1).loop ⟶ (E.loop.shift 1).loop where
  app n := ⟨fun p => (⟨⟨fun s => (⟨⟨fun t => asPath (E := E)
          (asPath (E := E.loop.shift 1) p t) s,
          Continuous.eval (f := fun t => asPath (E := E) (asPath (E := E.loop.shift 1) p t))
            (g := fun _ => s) (asPath (E := E.loop.shift 1) p).continuous continuous_const⟩,
        congrArg (fun q => asPath (E := E) q s) (asPath (E := E.loop.shift 1) p).source,
        congrArg (fun q => asPath (E := E) q s) (asPath (E := E.loop.shift 1) p).target⟩ :
          Path (E.base (1 + n)) (E.base (1 + n))),
        Path.continuous_uncurry_iff.1 <| Continuous.eval
          (f := fun q : I × I => asPath (E := E) (asPath (E := E.loop.shift 1) p q.2))
          ((asPath (E := E.loop.shift 1) p).continuous.comp continuous_snd) continuous_fst⟩,
      Path.ext (funext fun t => (asPath (E := E) (asPath (E := E.loop.shift 1) p t)).source),
      Path.ext (funext fun t => (asPath (E := E) (asPath (E := E.loop.shift 1) p t)).target)⟩ :
        Path ((E.loop.shift 1).base n) ((E.loop.shift 1).base n)),
    Path.continuous_uncurry_iff.1 <| Path.continuous_uncurry_iff.1 <| Continuous.eval
      (f := fun q : ((E.loop.shift 1).loop.space n × I) × I =>
        asPath (E := E) (asPath (E := E.loop.shift 1) q.1.1 q.2))
      (g := fun q => q.1.2)
      (Continuous.eval (f := fun q : ((E.loop.shift 1).loop.space n × I) × I =>
          asPath (E := E.loop.shift 1) q.1.1) (continuous_fst.comp continuous_fst) continuous_snd)
      (continuous_snd.comp continuous_fst)⟩
  map_base _ := Path.ext (funext fun _ => Path.ext rfl)
  comm _ _ _ := Path.ext (funext fun _ => Path.ext rfl)

/-- Exchanging the coordinates twice is the identity. -/
theorem transposeLoops_comp_self (E : Spectrum) : transposeLoops E ≫ transposeLoops E = 𝟙 _ :=
  Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext (funext fun _ => Path.ext rfl))

/-- Exchanging the coordinates carries multiples of the outer loop to multiples of the inner one. -/
theorem transposeLoops_comp_loopMultiple (E : Spectrum) (m : ℕ) :
    transposeLoops E ≫ (E.loop.shift 1).loopMultiple m =
      loopMap (shiftMap (E.loopMultiple m) 1) ≫ transposeLoops E := by
  refine Hom.ext (funext fun n => ContinuousMap.ext fun p =>
    Path.ext (funext fun s => Path.ext (funext fun t => ?_)))
  show asPath (E := E) (iterateLoop m (asPath ((transposeLoops E).app n p)) s) t =
    iterateLoop m (asPath (E := E) (asPath (E := E.loop.shift 1) p t)) s
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    rw [iterateLoop, iterateLoop, Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact ih _
    · rfl

end Spectrum

/-- The loops of the shift, on Borel spectra. -/
abbrev borelShiftLoop : BorelSpectrum TwoGroup ⥤ BorelSpectrum TwoGroup :=
  (gammaTwistFunctor ⋙ Action.forget Spectrum TwoGroup).mapAction TwoGroup

/-- The loops of the shift, on the Borel homotopy category. -/
abbrev borelShiftLoopClasses : BorelHomotopyCategory TwoGroup ⥤ BorelHomotopyCategory TwoGroup :=
  Localization.Construction.lift (borelShiftLoop ⋙ (borelEquivalences TwoGroup).Q)
    fun _ _ φ h => MorphismProperty.Q_inverts _ _
      (show borelEquivalences TwoGroup (borelShiftLoop.map φ) from
        Spectrum.loopMap_mem (Spectrum.shiftMap_mem h 1))

/-- On honest maps the functor on classes is the functor. -/
theorem borelShiftLoopClasses_map_Q {X Y : BorelSpectrum TwoGroup} (φ : X ⟶ Y) :
    borelShiftLoopClasses.map ((borelEquivalences TwoGroup).Q.map φ) =
      (borelEquivalences TwoGroup).Q.map (borelShiftLoop.map φ) :=
  Category.id_comp _

/-- Multiplication by `m` on the loops of the shift of a Borel spectrum. -/
def borelMultiple (m : ℕ) (X : BorelSpectrum TwoGroup) :
    borelShiftLoop.obj X ⟶ borelShiftLoop.obj X where
  hom := (X.V.shift 1).loopMultiple m
  comm g := Spectrum.loopMap_comp_loopMultiple (shiftMap (show X.V ⟶ X.V from X.ρ g) 1) m

/-- Multiples commute with every class of Borel spectra. -/
theorem borelMultiple_natural (m : ℕ) {X Y : BorelSpectrum TwoGroup}
    (u : BorelHomotopyClasses X Y) :
    borelShiftLoopClasses.map u ≫ (borelEquivalences TwoGroup).Q.map (borelMultiple m Y) =
      (borelEquivalences TwoGroup).Q.map (borelMultiple m X) ≫ borelShiftLoopClasses.map u := by
  let τ : borelShiftLoopClasses ⟶ borelShiftLoopClasses :=
    Localization.Construction.natTransExtension
      { app := fun X => (borelEquivalences TwoGroup).Q.map (borelMultiple m X)
        naturality := fun X Y φ => by
          change borelShiftLoopClasses.map ((borelEquivalences TwoGroup).Q.map φ) ≫ _ =
            _ ≫ borelShiftLoopClasses.map ((borelEquivalences TwoGroup).Q.map φ)
          rw [borelShiftLoopClasses_map_Q]
          exact ((Functor.map_comp _ _ _).symm.trans (congrArg _ (Action.Hom.ext
            (Spectrum.loopMap_comp_loopMultiple (shiftMap φ.hom 1) m)))).trans
              (Functor.map_comp _ _ _) }
  have e : ∀ X, τ.app ((borelEquivalences TwoGroup).Q.obj X) =
      (borelEquivalences TwoGroup).Q.map (borelMultiple m X) := fun X =>
    congr_app (Localization.Construction.whiskerLeft_natTransExtension _) X
  have h := τ.naturality u
  erw [e, e] at h
  exact h

/-- A class is trivial when its loops of the shift are. -/
theorem eq_trivial_of_borelShiftLoopClasses {X Y : BorelSpectrum TwoGroup}
    (u : BorelHomotopyClasses X Y)
    (h : borelShiftLoopClasses.map u = (borelEquivalences TwoGroup).Q.map (trivialBorelMap _ _)) :
    u = (borelEquivalences TwoGroup).Q.map (trivialBorelMap X Y) := by
  let P : BorelSpectrum TwoGroup ⥤ BorelSpectrum TwoGroup :=
    adjointPathsFunctor.mapAction TwoGroup
  let p : ∀ X, P.obj X ⟶ X := fun X => { hom := X.V.adjointPathsPoint, comm := fun _ => rfl }
  let e : ∀ X, P.obj X ⟶ borelShiftLoop.obj X := fun X =>
    { hom := X.V.adjointPathsEnd, comm := fun _ => rfl }
  let Q := (borelEquivalences TwoGroup).Q
  let iE := fun X => Localization.Construction.wIso (W := borelEquivalences TwoGroup) (e X)
    X.V.adjointPathsEnd_mem
  let iP := fun X => Localization.Construction.wIso (W := borelEquivalences TwoGroup) (p X)
    X.V.adjointPathsPoint_mem
  let τ : borelShiftLoopClasses ⟶ 𝟭 _ := Localization.Construction.natTransExtension
    { app := fun X => (iE X).inv ≫ (iP X).hom
      naturality := fun X Y φ => by
        change borelShiftLoopClasses.map (Q.map φ) ≫ _ = _ ≫ Q.map φ
        rw [borelShiftLoopClasses_map_Q]
        have key : ∀ {A B A' B' C D : BorelHomotopyCategory TwoGroup} (i : A ≅ A') (j : B ≅ B')
            (p : A ⟶ B) (f : A' ⟶ B') (x : A ⟶ C) (y : B ⟶ D) (g : C ⟶ D),
            p ≫ j.hom = i.hom ≫ f → p ≫ y = x ≫ g → f ≫ j.inv ≫ y = (i.inv ≫ x) ≫ g :=
          fun i j p f x y g h₁ h₂ => by
            rw [Category.assoc, ← h₂, Iso.eq_inv_comp, ← Category.assoc, ← h₁, Category.assoc,
              j.hom_inv_id_assoc]
        exact key (iE X) (iE Y) (Q.map (P.map φ)) _ (iP X).hom (iP Y).hom _
          (((Functor.map_comp _ _ _).symm.trans (congrArg Q.map
            (show P.map φ ≫ e Y = e X ≫ borelShiftLoop.map φ from Action.Hom.ext rfl))).trans
              (Functor.map_comp _ _ _))
          (((Functor.map_comp _ _ _).symm.trans (congrArg Q.map
            (show P.map φ ≫ p Y = p X ≫ φ from Action.Hom.ext rfl))).trans
              (Functor.map_comp _ _ _)) }
  have hτ : ∀ X, τ.app (Q.obj X) = (iE X).inv ≫ (iP X).hom := fun X =>
    congr_app (Localization.Construction.whiskerLeft_natTransExtension _) X
  have hn := τ.naturality u
  erw [hτ, hτ, h, Q_trivialBorelMap_comp] at hn
  refine (cancel_epi ((iE X).inv ≫ (iP X).hom)).1 ?_
  exact hn.symm.trans (comp_Q_trivialBorelMap ((iE X).inv ≫ (iP X).hom)).symm

/-- The twist of the loops of the shift is the loops of the shift of the twist, the two loop
coordinates exchanged. -/
def twistShiftLoop (E : Spectrum) :
    gammaTwistFunctor.obj (E.shift 1).loop ⟶ borelShiftLoop.obj (gammaTwistFunctor.obj E) where
  hom := transposeLoops (E.shift 1)
  comm g := by
    change (gammaTwist (trivialBorel TwoGroup (E.shift 1).loop)).ρ g ≫ _ =
      _ ≫ loopMap (shiftMap ((gammaTwist (trivialBorel TwoGroup E)).ρ g) 1)
    rw [gammaTwist_trivialBorel_ρ, gammaTwist_trivialBorel_ρ]
    unfold reflectLoop
    split_ifs <;>
      exact Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ =>
        Path.ext (funext fun _ => Path.ext rfl))

/-- The exchange is an equivalence. -/
theorem twistShiftLoop_mem (E : Spectrum) : borelEquivalences TwoGroup (twistShiftLoop E) :=
  have : IsIso (twistShiftLoop E).hom :=
    ⟨transposeLoops (E.shift 1), transposeLoops_comp_self _, transposeLoops_comp_self _⟩
  Spectrum.isIso_mem _

/-- The exchange is natural in classes. -/
theorem twistShiftLoop_natural {B T : Spectrum} (u : HomotopyClasses B T) :
    gammaTwistClasses.map ((Localization.Construction.lift
        (gammaTwistFunctor ⋙ Action.forget Spectrum TwoGroup ⋙ stableEquivalences.Q)
        (fun _ _ _ h => MorphismProperty.Q_inverts _ _ (gammaTwistFunctor_map_mem h))).map u) ≫
        (borelEquivalences TwoGroup).Q.map (twistShiftLoop T) =
      (borelEquivalences TwoGroup).Q.map (twistShiftLoop B) ≫
        borelShiftLoopClasses.map (gammaTwistClasses.map u) := by
  let R := Localization.Construction.lift
        (gammaTwistFunctor ⋙ Action.forget Spectrum TwoGroup ⋙ stableEquivalences.Q)
        (fun _ _ _ h => MorphismProperty.Q_inverts _ _ (gammaTwistFunctor_map_mem h))
  let τ : R ⋙ gammaTwistClasses ⟶ gammaTwistClasses ⋙ borelShiftLoopClasses :=
    Localization.Construction.natTransExtension
      { app := fun E => (borelEquivalences TwoGroup).Q.map (twistShiftLoop E)
        naturality := fun B T φ => by
          change gammaTwistClasses.map (R.map (stableEquivalences.Q.map φ)) ≫ _ =
            _ ≫ borelShiftLoopClasses.map (gammaTwistClasses.map (stableEquivalences.Q.map φ))
          rw [gammaTwistClasses_map_Q]
          refine ((congrArg (fun z => gammaTwistClasses.map z ≫ _)
            (show R.map (stableEquivalences.Q.map φ) =
              stableEquivalences.Q.map (gammaTwistFunctor.map φ).hom from Category.id_comp _)).trans
            ((congrArg (· ≫ _) (gammaTwistClasses_map_Q _)).trans ?_)).trans
              (congrArg (_ ≫ ·) (borelShiftLoopClasses_map_Q _).symm)
          exact ((Functor.map_comp _ _ _).symm.trans (congrArg _ (Action.Hom.ext
            (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ =>
              Path.ext (funext fun _ => Path.ext rfl)))))).trans (Functor.map_comp _ _ _) }
  have e : ∀ E, τ.app (stableEquivalences.Q.obj E) =
      (borelEquivalences TwoGroup).Q.map (twistShiftLoop E) := fun E =>
    congr_app (Localization.Construction.whiskerLeft_natTransExtension _) E
  have h := τ.naturality u
  erw [e, e] at h
  exact h

/-- Multiplication by `m` is invertible on a Borel spectrum whose stable homotopy it is. -/
theorem borelMultiple_mem {m : ℕ} {H : BorelSpectrum TwoGroup}
    (hH : ∀ k, Function.Bijective fun c : H.V.StableHomotopyGroup k => m • c) :
    borelEquivalences TwoGroup (borelMultiple m H) := fun k => by
  let e : (H.V.shift 1).loop.StableHomotopyGroup k ≃+
      H.V.StableHomotopyGroup (k + 1 - (1 : ℕ)) :=
    (AddEquiv.mk' ((H.V.shift 1).loopHomotopyEquiv k) loopHomotopyEquiv_add).trans
      (AddEquiv.mk' (H.V.shiftHomotopyEquiv 1 (k + 1)) ofShift_add)
  have he : stableHomotopyMap (borelMultiple m H).hom k =
      e.symm ∘ (m • ·) ∘ e := funext fun c => by
    refine (Spectrum.stableHomotopyMap_loopMultiple m c).trans ?_
    exact ((map_nsmul e.symm m _).trans (congrArg (m • ·) (e.symm_apply_apply c))).symm
  rw [he]
  exact (e.symm.bijective.comp (hH _)).comp e.bijective

/-- The twist of a torsion class followed by a map into a Borel spectrum with uniquely divisible
stable homotopy is trivial. -/
theorem gammaTwistClasses_map_comp_eq_trivial {B T : Spectrum} {u : HomotopyClasses B T}
    (hu : IsTorsionClass u) {H : BorelSpectrum TwoGroup} (i : gammaTwistFunctor.obj T ⟶ H)
    (hH : ∀ m : ℕ, 0 < m → ∀ k, Function.Bijective fun c : H.V.StableHomotopyGroup k => m • c) :
    gammaTwistClasses.map u ≫ (borelEquivalences TwoGroup).Q.map i =
      (borelEquivalences TwoGroup).Q.map (trivialBorelMap _ H) := by
  obtain ⟨m, hm, hu⟩ := hu
  let Q := (borelEquivalences TwoGroup).Q
  have : IsIso (Q.map (twistShiftLoop B)) :=
    MorphismProperty.Q_inverts _ _ (twistShiftLoop_mem B)
  have : IsIso (Q.map (borelMultiple m H)) :=
    MorphismProperty.Q_inverts _ _ (borelMultiple_mem (hH m hm))
  have hmul : Q.map (gammaTwistFunctor.map ((T.shift 1).loopMultiple m)) ≫
      Q.map (twistShiftLoop T) =
        Q.map (twistShiftLoop T) ≫ Q.map (borelMultiple m (gammaTwistFunctor.obj T)) :=
    ((Functor.map_comp _ _ _).symm.trans (congrArg Q.map (Action.Hom.ext
      (transposeLoops_comp_loopMultiple (T.shift 1) m).symm))).trans (Functor.map_comp _ _ _)
  have hzero : borelShiftLoopClasses.map (gammaTwistClasses.map u) ≫
      Q.map (borelMultiple m (gammaTwistFunctor.obj T)) = Q.map (trivialBorelMap _ _) := by
    refine (cancel_epi (Q.map (twistShiftLoop B))).1 ?_
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (twistShiftLoop_natural u).symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hmul.symm).trans (Category.assoc _ _ _).symm)))).trans ?_
    refine ((congrArg (· ≫ _) ((congrArg (_ ≫ ·) (gammaTwistClasses_map_Q _).symm).trans
      ((gammaTwistClasses.map_comp _ _).symm.trans ((congrArg gammaTwistClasses.map hu).trans
        (gammaTwistClasses_map_trivial _ _))))).trans (Q_trivialBorelMap_comp _)).trans
          (comp_Q_trivialBorelMap _).symm
  refine eq_trivial_of_borelShiftLoopClasses _ ((cancel_mono (Q.map (borelMultiple m H))).1 ?_)
  exact ((congrArg (· ≫ _) (borelShiftLoopClasses.map_comp _ _)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (borelMultiple_natural m (Q.map i))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hzero).trans
        (Q_trivialBorelMap_comp _)))))).trans (Q_trivialBorelMap_comp _).symm

namespace StableSymmetryType.Splitting

variable {P : StableSymmetryType} {n : ℕ} (hn : 0 < n)
  (σ : P.Splitting (n - 1) n (disjoint_last_auxiliary hn)) {J : Spectrum}

/-- The part with reflection structure of a torsion stable theory becomes trivial under an
inclusion in a spectrum with uniquely divisible stable homotopy. -/
theorem forgetPositivity_stableRestriction_comp_eq_trivial
    {u : HomotopyClasses P.stableBordismSpectrum (theoryTarget J n)} (hu : IsTorsionClass u)
    {H : BorelSpectrum TwoGroup} (i : reflectionTarget J n ⟶ H)
    (hH : ∀ m : ℕ, 0 < m → ∀ k, Function.Bijective fun c : H.V.StableHomotopyGroup k => m • c) :
    forgetPositivity (σ.stableRestriction hn u) ≫ (borelEquivalences TwoGroup).Q.map i =
      (borelEquivalences TwoGroup).Q.map (trivialBorelMap _ H) := by
  have hincl : IsIso ((borelEquivalences TwoGroup).Q.map (σ.stableSpan hn).incl) :=
    MorphismProperty.Q_inverts _ _ (σ.stableSpan_incl_mem_borelEquivalences hn)
  rw [forgetPositivity, stableRestriction, HomotopyPullbackClasses.toBulk_restrict,
    (IsIso.eq_inv_comp _).2 (σ.incl_toBulk_ofPositive hn u)]
  have key : ∀ {A B C D E F : BorelHomotopyCategory TwoGroup} (p : A ⟶ B) (q : B ⟶ C)
      (r : C ⟶ D) (z : D ⟶ E) (w : E ⟶ F) (t : D ⟶ F),
      z ≫ w = t → (p ≫ q ≫ r ≫ z) ≫ w = p ≫ q ≫ r ≫ t := fun p q r z w t h => by
    simp only [Category.assoc, h]
  exact (key _ _ _ _ _ _ (gammaTwistClasses_map_comp_eq_trivial hu i hH)).trans
    ((congrArg (fun z => _ ≫ _ ≫ z) (comp_Q_trivialBorelMap _)).trans
      ((congrArg (_ ≫ ·) (comp_Q_trivialBorelMap _)).trans (comp_Q_trivialBorelMap _)))

end StableSymmetryType.Splitting

/-- The stable homotopy of the target of a real exponential inclusion is uniquely divisible. -/
theorem IsRealExponentialInclusion.bijective_nsmul {J : Spectrum} {n : ℕ}
    {H : BorelSpectrum TwoGroup} {i : gammaTwist (trivialBorel TwoGroup (J.shift (n + 1))) ⟶ H}
    (hi : IsRealExponentialInclusion i) (m : ℕ) (hm : 0 < m) (k : ℤ) :
    Function.Bijective fun c : H.V.StableHomotopyGroup k => m • c := by
  obtain ⟨-, hoff, ι, -⟩ := hi
  rcases eq_or_ne k ((n : ℤ) + 1) with rfl | hk
  · have hC : Function.Bijective fun z : ℂ => m • z := by
      simp only [nsmul_eq_mul]
      exact mulLeft_bijective₀ _ (Nat.cast_ne_zero.2 hm.ne')
    convert (ι.symm.bijective.comp hC).comp ι.bijective using 1
    exact funext fun c => ((map_nsmul ι.symm m _).trans
      (congrArg (m • ·) (ι.symm_apply_apply c))).symm
  · have := hoff k hk
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun c => ⟨c, Subsingleton.elim _ _⟩⟩

end StableHomotopy

end Canon

end
