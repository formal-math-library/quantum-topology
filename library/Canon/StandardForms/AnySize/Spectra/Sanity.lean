import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismProgram.SpectrumMaps
import Canon.Lemmas.StableHomotopy.Sphere
import Canon.Lemmas.StableHomotopy.StageShift
import Canon.StandardForms.AnySize.Spectra

/-!
# Tests of the lift of small spectra

* The spaces of the lift are homeomorphic to the small ones, by maps that carry base points to
  base points and structure maps to structure maps; in the lowest universe the lift is isomorphic
  to the small spectrum, and the spaces of maps out of the two agree.
* The lift of the suspension spectrum of a small space is the suspension spectrum of the lifted
  space, so the lifted sphere spectrum is the sphere spectrum of the universe.
* The maps of spectra between two lifts are the maps between the small spectra.
* The lift has the homotopy groups of the small spectrum, so `π_0` of the lifted sphere spectrum is
  not trivial.
* The singular complexes of the spaces of the lift are the lifted singular complexes.
* In the next universe there is a spectrum that is isomorphic to no lift.
-/

namespace StandardForms.AnySize

namespace SpectraSanity

open CategoryTheory SequentialSpectrum CobordismProgram
open CobordismLurie (liftSSet)
open scoped unitInterval Topology

universe u v w

variable (E : SequentialSpectrum.{0})

/-- The spaces of the lift are those of the small spectrum, up to homeomorphisms that carry base
points and structure maps to base points and structure maps. -/
theorem exists_homeomorph :
    ∃ e : ∀ n, (liftSpectrum.{w} E).space n ≃ₜ E.space n,
      (∀ n, e n ((liftSpectrum.{w} E).base n) = E.base n) ∧
        ∀ n t x, e (n + 1) ((liftSpectrum.{w} E).structMap n (t, x)) = E.structMap n (t, e n x) :=
  ⟨fun _ => Homeomorph.ulift, fun _ => rfl, fun _ _ _ => rfl⟩

/-- In the lowest universe the lift of a spectrum is isomorphic to it. -/
def isoSelf : liftSpectrum.{0} E ≅ E where
  hom := { app := fun _ => ⟨ULift.down, continuous_uliftDown⟩
           app_base := fun _ => rfl
           app_structMap := fun _ _ _ => rfl }
  inv := { app := fun _ => ⟨ULift.up, continuous_uliftUp⟩
           app_base := fun _ => rfl
           app_structMap := fun _ _ _ => rfl }

/-- In the lowest universe the space of maps out of the lift is the space of maps out of the small
spectrum, naturally in the target. -/
theorem nonempty_iso_spectrumMapsFunctor :
    Nonempty (spectrumMapsFunctor.obj (Opposite.op (liftSpectrum.{0} E)) ≅
      spectrumMapsFunctor.obj (Opposite.op E)) :=
  ⟨spectrumMapsFunctor.mapIso (isoSelf E).symm.op⟩

/-- The map `S^n ∧ Z → S^n ∧ W` of a based map `Z → W` between spaces of any universes. -/
def smashMap (n : ℕ) {Z : Type u} {W : Type v} [TopologicalSpace Z] [TopologicalSpace W] {z₀ : Z}
    {w₀ : W} (g : C(Z, W)) (hg : g z₀ = w₀) : C(SmashSphere n Z z₀, SmashSphere n W w₀) where
  toFun := Quotient.map' (fun q : (Fin n → I) × Z => (q.1, g q.2)) (by
    rintro ⟨s, z⟩ ⟨s', z'⟩ (h | h)
    · exact Or.inl (by rw [h])
    · exact Or.inr (h.imp (Or.imp_right fun e => (congrArg g e).trans hg)
        (Or.imp_right fun e => (congrArg g e).trans hg)))
  continuous_toFun := Continuous.quotient_map' (continuous_fst.prodMk
    (g.continuous.comp continuous_snd)) _

/-- The lift of the suspension spectrum of a small space is the suspension spectrum of the lifted
space. -/
def suspensionSpectrumIso (Z : Type) [TopologicalSpace Z] (z₀ : Z) :
    liftSpectrum.{w} (suspensionSpectrum Z z₀) ≅
      suspensionSpectrum (ULift.{w} Z) (ULift.up z₀) where
  hom :=
    { app := fun n => (smashMap n ⟨ULift.up, continuous_uliftUp⟩ rfl).comp
        ⟨ULift.down, continuous_uliftDown⟩
      app_base := fun _ => rfl
      app_structMap := fun _ _ => by
        rintro ⟨x⟩
        induction x using Quotient.inductionOn with
        | _ q => rfl }
  inv :=
    { app := fun n => ContinuousMap.comp ⟨ULift.up, continuous_uliftUp⟩
        (smashMap n ⟨ULift.down, continuous_uliftDown⟩ rfl)
      app_base := fun _ => rfl
      app_structMap := fun _ _ x => by
        induction x using Quotient.inductionOn with
        | _ q => rfl }
  hom_inv_id := SequentialSpectrum.hom_ext fun _ => by
    rintro ⟨x⟩
    induction x using Quotient.inductionOn with
    | _ q => rfl
  inv_hom_id := SequentialSpectrum.hom_ext fun _ x => by
    induction x using Quotient.inductionOn with
    | _ q => rfl

/-- The maps between two lifts are the maps between the small spectra. -/
def homEquiv (E' : SequentialSpectrum.{0}) :
    (liftSpectrum.{w} E ⟶ liftSpectrum.{w} E') ≃ (E ⟶ E') where
  toFun f :=
    { app := fun n => ⟨fun x => (Hom.app f n (ULift.up x)).down,
        continuous_uliftDown.comp ((Hom.app f n).continuous.comp continuous_uliftUp)⟩
      app_base := fun n => congrArg ULift.down (f.app_base n)
      app_structMap := fun n t x => congrArg ULift.down (f.app_structMap n t (ULift.up x)) }
  invFun f :=
    { app := fun n => ⟨fun x => ULift.up (Hom.app f n x.down),
        continuous_uliftUp.comp ((Hom.app f n).continuous.comp continuous_uliftDown)⟩
      app_base := fun n => congrArg ULift.up (f.app_base n)
      app_structMap := fun n t x => congrArg ULift.up (f.app_structMap n t x.down) }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The homotopy groups of a space of the lift are those of the small space. -/
def levelEquiv (k m : ℕ) [Nonempty (Fin m)] :
    HomotopyGroup (Fin m) ((liftSpectrum.{w} E).space k) ((liftSpectrum.{w} E).base k) ≃*
      HomotopyGroup (Fin m) (E.space k) (E.base k) where
  toFun := Quotient.map (fun γ => ⟨⟨fun y => (γ y).down, continuous_uliftDown.comp γ.1.continuous⟩,
    fun y hy => congrArg ULift.down (γ.2 y hy)⟩) fun _ _ h =>
      ContinuousMap.HomotopicRel.comp_continuousMap h ⟨ULift.down, continuous_uliftDown⟩
  invFun := Quotient.map (fun γ => ⟨⟨fun y => ⟨γ y⟩, continuous_uliftUp.comp γ.1.continuous⟩,
    fun y hy => congrArg ULift.up (γ.2 y hy)⟩) fun _ _ h =>
      ContinuousMap.HomotopicRel.comp_continuousMap h ⟨ULift.up, continuous_uliftUp⟩
  left_inv := Quotient.ind fun _ => rfl
  right_inv := Quotient.ind fun _ => rfl
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    have i : Fin m := Classical.arbitrary _
    refine (congrArg (Quotient.map _ _) (HomotopyGroup.mul_spec (i := i))).trans
      (Eq.trans (congrArg Quotient.mk' (GenLoop.ext _ _ fun y => ?_))
        (HomotopyGroup.mul_spec (i := i)).symm)
    exact apply_ite ULift.down _ _ _

/-- These identifications commute with the suspension homomorphisms. -/
theorem levelEquiv_suspensionHom (k m : ℕ) [Nonempty (Fin m)]
    (x : HomotopyGroup (Fin m) ((liftSpectrum.{w} E).space k) ((liftSpectrum.{w} E).base k)) :
    levelEquiv E (k + 1) (m + 1) ((liftSpectrum.{w} E).suspensionHom k m x) =
      E.suspensionHom k m (levelEquiv E k m x) := by
  induction x using Quotient.inductionOn with
  | _ γ => rfl

/-- These identifications commute with the bonding maps. -/
theorem levelEquiv_bonding (a b : ℕ) {i j : ℕ} (h : i ≤ j) (x : (liftSpectrum.{w} E).Stage a b i) :
    levelEquiv E (b + j) (a + 2 + j) ((liftSpectrum.{w} E).bonding a b i j h x) =
      E.bonding a b i j h (levelEquiv E (b + i) (a + 2 + i) x) := by
  induction j, h using Nat.le_induction with
  | base => rw [bonding_self, bonding_self]
  | succ j h ih =>
    rw [bonding_succ _ a b h, bonding_succ _ a b h, ← ih]
    exact levelEquiv_suspensionHom E (b + j) (a + 2 + j) _

/-- The homomorphism from the homotopy groups of the lift to those of the small spectrum. -/
noncomputable def homotopyGroupHom (n : ℤ) :
    (liftSpectrum.{w} E).homotopyGroup n →* E.homotopyGroup n where
  toFun := DirectLimit.lift ((liftSpectrum.{w} E).bonding n.toNat ((-n).toNat + 2))
    (fun j x => E.homotopyGroupOf n j (levelEquiv E _ _ x)) fun i j h x => by
      rw [levelEquiv_bonding, E.homotopyGroupOf_bonding]
  map_one' := by
    rw [show (1 : (liftSpectrum.{w} E).homotopyGroup n) =
      (liftSpectrum.{w} E).homotopyGroupOf n 0 1 from (map_one _).symm]
    exact (congrArg (E.homotopyGroupOf n 0) (map_one (levelEquiv E _ _))).trans (map_one _)
  map_mul' z w := by
    obtain ⟨j, x, y, rfl, rfl⟩ := (liftSpectrum.{w} E).exists_homotopyGroupOf₂ n z w
    rw [← map_mul]
    exact (congrArg (E.homotopyGroupOf n j) (map_mul (levelEquiv E _ _) x y)).trans (map_mul _ _ _)

/-- **The lift has the homotopy groups of the small spectrum.** -/
theorem bijective_homotopyGroupHom (n : ℤ) : Function.Bijective (homotopyGroupHom.{w} E n) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun z hz => ?_, fun y => ?_⟩
  · obtain ⟨j, x, rfl⟩ := (liftSpectrum.{w} E).homotopyGroupOf_surjective n z
    obtain ⟨k, h, e⟩ := (E.homotopyGroupOf_eq_one_iff n j _).1 hz
    refine ((liftSpectrum.{w} E).homotopyGroupOf_eq_one_iff n j x).2 ⟨k, h, ?_⟩
    rw [← levelEquiv_bonding] at e
    exact (MulEquiv.map_eq_one_iff _).1 e
  · obtain ⟨j, y, rfl⟩ := E.homotopyGroupOf_surjective n y
    exact ⟨(liftSpectrum.{w} E).homotopyGroupOf n j ((levelEquiv E _ _).symm y),
      congrArg (E.homotopyGroupOf n j) ((levelEquiv E _ _).apply_symm_apply y)⟩

/-- The group `π_0` of the lifted sphere spectrum is not trivial. -/
theorem nontrivial_homotopyGroup_sphereSpectrum :
    Nontrivial ((liftSpectrum.{w} sphereSpectrum).homotopyGroup 0) :=
  (bijective_homotopyGroupHom.{w} sphereSpectrum 0).surjective.nontrivial

/-- The singular complexes of the spaces of the lift are the lifted singular complexes. -/
noncomputable def singularIso (n : ℕ) :
    (singularSpectrum.obj (liftSpectrum.{w} E)).X n ≅ liftSSet.{w} ((singularSpectrum.obj E).X n) :=
  NatIso.ofComponents (fun k => Equiv.toIso
    ((TopCat.toSSetObjEquiv _ k).trans
      ((Equiv.trans
        { toFun := fun f => ⟨fun z => (f z).down, continuous_uliftDown.comp f.continuous⟩
          invFun := fun f => ⟨fun z => ULift.up (f z), continuous_uliftUp.comp f.continuous⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } (TopCat.toSSetObjEquiv (TopCat.of (E.space n)) k).symm).trans
            Equiv.ulift.symm))) fun f => by
    ext x
    rfl

/-- In the next universe there is a spectrum that is isomorphic to no lift. -/
theorem exists_forall_isEmpty_iso : ∃ X : SequentialSpectrum.{1},
    ∀ E : SequentialSpectrum.{0}, IsEmpty (liftSpectrum.{1} E ≅ X) := by
  let _ : TopologicalSpace Type := ⊤
  refine ⟨{ space := fun _ => Type
            base := fun _ => PUnit
            structMap := fun _ => ContinuousMap.const _ PUnit
            structMap_zero := fun _ _ => rfl
            structMap_one := fun _ _ => rfl
            structMap_base := fun _ _ => rfl }, fun E => ⟨fun e => not_small_type.{0} ?_⟩⟩
  have : Small.{0} ((liftSpectrum.{1} E).space 0) :=
    inferInstanceAs (Small.{0} (ULift.{1} (E.space 0)))
  exact small_of_injective (β := (liftSpectrum.{1} E).space 0) (f := Hom.app e.inv 0)
    (Function.LeftInverse.injective (g := Hom.app e.hom 0) fun x =>
      congrArg (fun f => Hom.app f 0 x) e.inv_hom_id)

end SpectraSanity

end StandardForms.AnySize
