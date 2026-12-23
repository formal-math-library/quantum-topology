import Canon.CobordismLurie.AnyUniverse.Proofs.Lift
import Canon.CobordismProgram.SpectrumMaps

/-!
# Spectra in a larger universe

The lift of simplicial sets to a larger universe, applied level by level, lifts spectra of
simplicial sets.  Coherent maps between lifted spectra are the lifted coherent maps.

## Main definitions

* `StandardForms.AnySize.liftSSetSpectrum`: the lift of spectra of simplicial sets, as a functor.
* `StandardForms.AnySize.coherentMapsLiftIso`: it commutes with spaces of coherent maps.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open CobordismLurie.AnyUniverse CobordismProgram

noncomputable section

namespace StandardForms.AnySize

/-- The base point of a lifted simplicial set. -/
def liftBase {L : SSet.{0}} (ℓ : 𝟙_ SSet.{0} ⟶ L) :
    𝟙_ SSet.{w} ⟶ SSet.uliftFunctor.{w, 0}.obj L where
  app k := ↾fun _ => ULift.up (ℓ.app k PUnit.unit)
  naturality _ _ θ := by
    ext
    exact congrArg ULift.up (NatTrans.naturality_apply ℓ θ PUnit.unit)

/-- A map out of a cylinder, lifted. -/
def liftCylinder {K L : SSet.{0}} (G : K ⊗ Δ[1] ⟶ L) :
    SSet.uliftFunctor.{w, 0}.obj K ⊗ Δ[1] ⟶ SSet.uliftFunctor.{w, 0}.obj L where
  app k := ↾fun p => ULift.up (G.app k (p.1.down, simplexLift.symm p.2))
  naturality _ _ θ := by
    ext p
    exact congrArg ULift.up (NatTrans.naturality_apply G θ
      ((p.1.down, simplexLift.symm p.2) : (K ⊗ Δ[1] : SSet.{0}).obj _))

/-- The **lift of spectra** of simplicial sets to a larger universe, level by level. -/
def liftSSetSpectrum : SSet.Spectrum.{0} ⥤ SSet.Spectrum.{w} where
  obj E := SSet.Spectrum.mk (fun n => SSet.uliftFunctor.{w, 0}.obj (E.X n))
    (fun n => liftBase (E.base n)) (fun n => liftCylinder (E.σ n))
    (fun n => by
      ext k p
      exact congrArg ULift.up
        (congrArg (fun φ => φ.app k (PUnit.unit, simplexLift.symm p.2)) (E.σ_base n)))
    (fun n => by
      ext k p
      exact congrArg ULift.up (congrArg (fun φ => φ.app k
        (p.1.down, ⟨simplexLift.symm p.2.1, p.2.2⟩)) (E.σ_boundary n)))
  map f := SSet.Spectrum.Hom.mk (fun n => SSet.uliftFunctor.{w, 0}.map (f.app n))
    (fun n => by
      ext k p
      exact congrArg ULift.up (congrArg (fun φ => φ.app k PUnit.unit) (f.base n)))
    (fun n => by
      ext k p
      exact congrArg ULift.up
        (congrArg (fun φ => φ.app k (p.1.down, simplexLift.symm p.2)) (f.σ n)))

section CoherentMaps

variable {E F : SSet.Spectrum.{0}} {m : SimplexCategory}

/-- A family of coherent maps, lifted. -/
def coherentUp (c : CoherentSpectrumMap E F (SSet.stdSimplex.obj m)) :
    CoherentSpectrumMap (liftSSetSpectrum.{w}.obj E) (liftSSetSpectrum.{w}.obj F)
      (SSet.stdSimplex.obj m) :=
  CoherentSpectrumMap.ofApply
    (fun n =>
      { app := fun k => ↾fun p => ULift.up ((c.app n).app k (p.1.down, simplexLift.symm p.2))
        naturality := fun k l θ => by
          ext p
          exact congrArg ULift.up (NatTrans.naturality_apply (c.app n) θ
            ((p.1.down, simplexLift.symm p.2) :
              (E.X n ⊗ SSet.stdSimplex.obj m : SSet.{0}).obj _)) })
    (fun n =>
      { app := fun k => ↾fun p => ULift.up ((c.homotopy n).app k
          (((p.1.1.1.down, simplexLift.symm p.1.1.2), simplexLift.symm p.1.2),
            simplexLift.symm p.2))
        naturality := fun k l θ => by
          ext p
          exact congrArg ULift.up (NatTrans.naturality_apply (c.homotopy n) θ
            ((((p.1.1.1.down, simplexLift.symm p.1.1.2), simplexLift.symm p.1.2),
              simplexLift.symm p.2) :
              (((E.X n ⊗ SSet.stdSimplex.obj m) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{0}).obj _)) })
    (fun n k κ => congrArg ULift.up (c.app_base_apply n k (simplexLift.symm κ)))
    (fun n k x κ e => congrArg ULift.up
      (c.homotopy_zero_apply n k x.down (simplexLift.symm κ) (simplexLift.symm e)))
    (fun n k x κ e => congrArg ULift.up
      (c.homotopy_one_apply n k x.down (simplexLift.symm κ) (simplexLift.symm e)))
    (fun n k κ e h => congrArg ULift.up
      (c.homotopy_base_apply n k (simplexLift.symm κ) (simplexLift.symm e) (simplexLift.symm h)))
    fun n k x κ e h he => congrArg ULift.up
      (c.homotopy_boundary_apply n k x.down (simplexLift.symm κ) he (simplexLift.symm h))

/-- A family of coherent maps between lifted spectra, lowered. -/
def coherentDown (c : CoherentSpectrumMap (liftSSetSpectrum.{w}.obj E) (liftSSetSpectrum.{w}.obj F)
    (SSet.stdSimplex.obj m)) : CoherentSpectrumMap E F (SSet.stdSimplex.obj m) :=
  CoherentSpectrumMap.ofApply
    (fun n =>
      { app := fun k => ↾fun p => ((c.app n).app k (ULift.up p.1, simplexLift p.2)).down
        naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun p =>
          congrArg ULift.down (NatTrans.naturality_apply (c.app n) θ
            ((ULift.up p.1, simplexLift p.2) :
              ((liftSSetSpectrum.obj E).X n ⊗ SSet.stdSimplex.obj m : SSet.{w}).obj _)) })
    (fun n =>
      { app := fun k => ↾fun p => ((c.homotopy n).app k
          (((ULift.up p.1.1.1, simplexLift p.1.1.2), simplexLift p.1.2), simplexLift p.2)).down
        naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun p =>
          congrArg ULift.down (NatTrans.naturality_apply (c.homotopy n) θ
            ((((ULift.up p.1.1.1, simplexLift p.1.1.2), simplexLift p.1.2), simplexLift p.2) :
              ((((liftSSetSpectrum.obj E).X n ⊗ SSet.stdSimplex.obj m) ⊗ Δ[1]) ⊗ Δ[1] :
                SSet.{w}).obj _)) })
    (fun n k κ => congrArg ULift.down (c.app_base_apply n k (simplexLift κ)))
    (fun n k x κ e => congrArg ULift.down
      (c.homotopy_zero_apply n k (ULift.up x) (simplexLift κ) (simplexLift e)))
    (fun n k x κ e => congrArg ULift.down
      (c.homotopy_one_apply n k (ULift.up x) (simplexLift κ) (simplexLift e)))
    (fun n k κ e h => congrArg ULift.down
      (c.homotopy_base_apply n k (simplexLift κ) (simplexLift e) (simplexLift h)))
    fun n k x κ e h he => congrArg ULift.down
      (c.homotopy_boundary_apply n k (ULift.up x) (simplexLift κ) (e := simplexLift e) he
        (simplexLift h))

/-- **Coherent maps between lifted spectra are the lifted coherent maps.** -/
def coherentMapsLiftIso (E : SSet.Spectrum.{0}) :
    liftSSetSpectrum.{w} ⋙ coherentMapsFunctor (liftSSetSpectrum.{w}.obj E) ≅
      coherentMapsFunctor E ⋙ SSet.uliftFunctor.{w, 0} :=
  NatIso.ofComponents
    (fun F => NatIso.ofComponents (fun k => Equiv.toIso
      { toFun := fun c => ULift.up (coherentDown c)
        invFun := fun c => coherentUp c.down
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
      fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
    fun _ => by
      ext k c
      rfl

end CoherentMaps

end StandardForms.AnySize
