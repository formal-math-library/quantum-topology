import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistLoop
import Canon.Other.Proofs.Lemmas.StableHomotopy.CofibreExact
import Canon.Other.Proofs.Lemmas.StableHomotopy.PointSpectrum
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Localization.Adjunction

/-!
# The suspension by the sign representation

The cone of the map of a Borel spectrum to a point, the generator of the group of order two acting
on the spectrum and reversing the cone coordinate. It keeps the Borel equivalences and is left
adjoint to the twisted loops, on spectra and so in the Borel homotopy category.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Spectrum
open scoped unitInterval

/-- The time of the cone read by an element: reversed unless the element is the identity. -/
def flipBy (g : TwoGroup) : C(I, I) :=
  if g.toAdd = 0 then ContinuousMap.id I else ⟨unitInterval.symm, unitInterval.continuous_symm⟩

theorem flipBy_one (s : I) : flipBy 1 s = s := by
  simp [flipBy]

theorem flipBy_mul (g h : TwoGroup) (s : I) : flipBy (g * h) s = flipBy g (flipBy h s) := by
  have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases hz g.toAdd with hg | hg <;> rcases hz h.toAdd with hh | hh <;>
    simp [flipBy, hg, hh, h2, toAdd_mul]

theorem flipBy_flipBy (g : TwoGroup) (s : I) : flipBy g (flipBy g s) = s := by
  unfold flipBy
  split_ifs
  · rfl
  · exact unitInterval.symm_symm s

theorem flipBy_ends (g : TwoGroup) : (flipBy g 0 = 0 ∨ flipBy g 0 = 1) ∧
    (flipBy g 1 = 0 ∨ flipBy g 1 = 1) := by
  unfold flipBy
  split_ifs <;> simp

theorem reflectLoop_apply (E : Spectrum) (g : TwoGroup) {n : ℕ} (p : E.loop.space n) (s : I) :
    asPath ((reflectLoop E g).app n p) s = asPath p (flipBy g s) := by
  unfold reflectLoop flipBy
  split_ifs <;> rfl

/-- The suspension of a spectrum as the cone of its map to a point. -/
abbrev pointCone (E : Spectrum) : Spectrum :=
  cofibre (trivialMap E pointSpectrum)

/-- The line of the cone over the ends lies at the base point. -/
theorem coneMap_pointCone_ends (E : Spectrum) {n : ℕ} {s : I} (hs : s = 0 ∨ s = 1)
    (x : E.space n) :
    coneMap (trivialMap E pointSpectrum) n (s, x) = (pointCone E).base n := by
  rcases hs with rfl | rfl
  · exact coneMap_zero _ x
  · exact coneMap_one _ x

/-- The action of an element on the suspension by the sign representation. -/
def sigmaAction (X : BorelSpectrum TwoGroup) (g : TwoGroup) : pointCone X.V ⟶ pointCone X.V where
  app n := cofibreLift
    ⟨fun p => coneMap (trivialMap X.V pointSpectrum) n
        (flipBy g p.1, (show X.V ⟶ X.V from X.ρ g).app n p.2),
      (coneMap (trivialMap X.V pointSpectrum) n).continuous.comp
        (((flipBy g).continuous.comp continuous_fst).prodMk
          (((show X.V ⟶ X.V from X.ρ g).app n).continuous.comp continuous_snd))⟩
    (coneTarget (trivialMap X.V pointSpectrum) n)
    (fun _ => coneMap_pointCone_ends X.V (flipBy_ends g).1 _)
    (fun _ => coneMap_pointCone_ends X.V (flipBy_ends g).2 _)
    (fun _ => (congrArg (fun z => coneMap _ n (_, z)) ((show X.V ⟶ X.V from X.ρ g).map_base n)).trans
      (coneMap_base _ _))
  map_base _ := rfl
  comm n t c := by
    induction c using cofibre_induction with
    | cone s x =>
      exact congrArg (fun z => coneMap (trivialMap X.V pointSpectrum) (n + 1) (flipBy g s, z))
        ((show X.V ⟶ X.V from X.ρ g).comm n t x)
    | target y => rfl

/-- `Σ^σ X`: the cone of the map of a Borel spectrum to a point, an element acting on the spectrum
and, if it is not the identity, reversing the cone coordinate. -/
def sigmaSuspension (X : BorelSpectrum TwoGroup) : BorelSpectrum TwoGroup where
  V := pointCone X.V
  ρ :=
    { toFun := fun g => sigmaAction X g
      map_one' := cofibre_hom_ext (fun n s x => by
          change coneMap _ n (flipBy 1 s, (show X.V ⟶ X.V from X.ρ 1).app n x) = coneMap _ n (s, x)
          rw [flipBy_one, map_one]
          rfl) rfl
      map_mul' := fun g h => cofibre_hom_ext (fun n s x => by
          change coneMap _ n (flipBy (g * h) s, (show X.V ⟶ X.V from X.ρ (g * h)).app n x) =
            coneMap _ n (flipBy g (flipBy h s),
              (show X.V ⟶ X.V from X.ρ g).app n ((show X.V ⟶ X.V from X.ρ h).app n x))
          rw [flipBy_mul, map_mul]
          rfl) rfl }

/-- The suspension of a map by the sign representation. -/
def sigmaSuspensionMap {X Y : BorelSpectrum TwoGroup} (φ : X ⟶ Y) :
    sigmaSuspension X ⟶ sigmaSuspension Y where
  hom := cofibreMap φ.hom (𝟙 _) rfl
  comm g := cofibre_hom_ext (fun n s x =>
    congrArg (fun z => coneMap (trivialMap Y.V pointSpectrum) n (flipBy g s, z))
      (borel_comm_app φ g n x)) rfl

/-- The suspension by the sign representation, as a functor. -/
def sigmaSuspensionFunctor : BorelSpectrum TwoGroup ⥤ BorelSpectrum TwoGroup where
  obj := sigmaSuspension
  map := sigmaSuspensionMap
  map_id _ := Action.Hom.ext (cofibre_hom_ext (fun _ _ _ => rfl) rfl)
  map_comp _ _ := Action.Hom.ext (cofibre_hom_ext (fun _ _ _ => rfl) rfl)

theorem sigmaSuspensionFunctor_map_mem {X Y : BorelSpectrum TwoGroup} {φ : X ⟶ Y}
    (h : borelEquivalences TwoGroup φ) :
    borelEquivalences TwoGroup (sigmaSuspensionFunctor.map φ) :=
  cofibreMap_mem (φ := trivialMap X.V pointSpectrum) (φ' := trivialMap Y.V pointSpectrum)
    (a := φ.hom) (b := 𝟙 pointSpectrum) rfl h fun k => by
    rw [stableHomotopyMap_id]
    exact Function.bijective_id

/-- The unit: a point goes to the line of the cone over it. -/
def sigmaUnit (X : BorelSpectrum TwoGroup) : X ⟶ twistLoop (sigmaSuspension X) where
  hom :=
    { app := fun n => ⟨fun x =>
        ({ toFun := fun s => coneMap (trivialMap X.V pointSpectrum) n (s, x)
           continuous_toFun := (coneMap (trivialMap X.V pointSpectrum) n).continuous.comp
             (continuous_id.prodMk continuous_const)
           source' := coneMap_zero _ x
           target' := coneMap_one _ x } : Path ((pointCone X.V).base n) ((pointCone X.V).base n)),
          Path.continuous_uncurry_iff.1 ((coneMap (trivialMap X.V pointSpectrum) n).continuous.comp
            (continuous_snd.prodMk continuous_fst))⟩
      map_base := fun _ => Path.ext (funext fun s => coneMap_base (trivialMap X.V pointSpectrum) s)
      comm := fun _ _ _ => Path.ext (funext fun _ => rfl) }
  comm g := Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x => Path.ext (funext fun s =>
    .symm <| (reflectLoop_apply (pointCone X.V) g _ s).trans <|
      congrArg (fun t => coneMap (trivialMap X.V pointSpectrum) n
        (t, (show X.V ⟶ X.V from X.ρ g).app n x)) (flipBy_flipBy g s)))

/-- The counit: the point of the cone over a loop at a time is the value of the loop there. -/
def sigmaCounit (Y : BorelSpectrum TwoGroup) : sigmaSuspension (twistLoop Y) ⟶ Y where
  hom :=
    { app := fun n => cofibreLift
        ⟨fun p => asPath p.2 p.1,
          (continuous_snd (X := I) (Y := Path (Y.V.base n) (Y.V.base n))).eval continuous_fst⟩
        (ContinuousMap.const _ (Y.V.base n)) (fun p => (asPath p).source)
        (fun p => (asPath p).target) (fun _ => rfl)
      map_base := fun _ => rfl
      comm := fun n t c => by
        induction c using cofibre_induction with
        | cone s p => rfl
        | target y => exact (Y.V.structureMap_collapse n _ _ (.inr (.inr rfl))).symm }
  comm g := cofibre_hom_ext (fun n s p =>
      (reflectLoop_apply Y.V g _ (flipBy g s)).trans
        (congrArg (fun t => (show Y.V ⟶ Y.V from Y.ρ g).app n (asPath p t)) (flipBy_flipBy g s)))
    (Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun _ =>
      ((show Y.V ⟶ Y.V from Y.ρ g).map_base n).symm))

theorem sigmaUnit_naturality {X Y : BorelSpectrum TwoGroup} (φ : X ⟶ Y) :
    φ ≫ sigmaUnit Y = sigmaUnit X ≫ twistLoopFunctor.map (sigmaSuspensionMap φ) :=
  Action.Hom.ext (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl))

theorem sigmaCounit_naturality {X Y : BorelSpectrum TwoGroup} (φ : X ⟶ Y) :
    sigmaSuspensionMap (twistLoopFunctor.map φ) ≫ sigmaCounit Y = sigmaCounit X ≫ φ :=
  Action.Hom.ext (cofibre_hom_ext (fun _ _ _ => rfl)
    (Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun _ => (φ.hom.map_base n).symm)))

/-- The suspension by the sign representation is left adjoint to the twisted loops. -/
def sigmaAdjunction : sigmaSuspensionFunctor ⊣ twistLoopFunctor :=
  Adjunction.mkOfUnitCounit
    { unit := { app := sigmaUnit, naturality := fun _ _ φ => sigmaUnit_naturality φ }
      counit := { app := sigmaCounit, naturality := fun _ _ φ => sigmaCounit_naturality φ }
      left_triangle := by
        ext X : 2
        exact Action.Hom.ext (cofibre_hom_ext (fun _ _ _ => rfl)
          (Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun y =>
            congrArg (coneTarget _ n) ((subsingleton_pointSpace n).elim _ _))))
      right_triangle := by
        ext Y : 2
        exact Action.Hom.ext
          (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl)) }

/-- The suspension by the sign representation on the Borel homotopy category. -/
def sigmaSuspensionClasses : BorelHomotopyCategory TwoGroup ⥤ BorelHomotopyCategory TwoGroup :=
  Localization.Construction.lift (sigmaSuspensionFunctor ⋙ (borelEquivalences TwoGroup).Q)
    fun _ _ _ h => MorphismProperty.Q_inverts _ _ (sigmaSuspensionFunctor_map_mem h)

/-- In the Borel homotopy category, too, the suspension by the sign representation is left adjoint
to the twisted loops. -/
def sigmaClassesAdjunction : sigmaSuspensionClasses ⊣ twistLoopClasses :=
  haveI : CatCommSq sigmaSuspensionFunctor (borelEquivalences TwoGroup).Q
      (borelEquivalences TwoGroup).Q sigmaSuspensionClasses :=
    ⟨eqToIso (Localization.Construction.fac _ _).symm⟩
  haveI : CatCommSq twistLoopFunctor (borelEquivalences TwoGroup).Q
      (borelEquivalences TwoGroup).Q twistLoopClasses :=
    ⟨eqToIso (Localization.Construction.fac _ _).symm⟩
  sigmaAdjunction.localization (borelEquivalences TwoGroup).Q (borelEquivalences TwoGroup)
    (borelEquivalences TwoGroup).Q (borelEquivalences TwoGroup) sigmaSuspensionClasses
    twistLoopClasses

/-- The adjoint of the class of a map is the class of its adjoint. -/
theorem sigmaClassesAdjunction_homEquiv_Q {X Y : BorelSpectrum TwoGroup}
    (f : sigmaSuspension X ⟶ Y) :
    sigmaClassesAdjunction.homEquiv _ _ ((borelEquivalences TwoGroup).Q.map f) =
      (borelEquivalences TwoGroup).Q.map (sigmaUnit X ≫ twistLoopFunctor.map f) := by
  refine (Adjunction.homEquiv_unit _ _ _ _).trans ?_
  dsimp only [sigmaClassesAdjunction]
  erw [Adjunction.localization_unit_app]
  refine Eq.trans ?_ (Functor.map_comp _ _ _).symm
  refine congrArg₂ (· ≫ ·) ?_ rfl
  refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (twistLoopClasses.map_id _))).trans ?_
  exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)

end StableHomotopy

end Canon

end
