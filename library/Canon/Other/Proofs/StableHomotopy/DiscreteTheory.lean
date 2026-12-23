import Canon.Other.Proofs.StableHomotopy.HomotopyGroup
import Canon.Other.Proofs.StableHomotopy.ReflectionPositive
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Discrete theories with reflection structure

The real structure on `Σⁿ IC^×` is the one for which `Σⁿ IC^× → Σ^(n+1) IZ(1)^γ` is the homotopy
fibre of the inclusion of the latter in `Σ^(n+1) HC` with complex conjugation.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory

/-- The homotopy fibre of an equivariant map, with the action on both components. -/
def borelFibreMap {G : Type} [Group G] [Finite G] {X Y : BorelSpectrum G} (i : X ⟶ Y) (g : G) :
    Spectrum.homotopyFibre i.hom ⟶ Spectrum.homotopyFibre i.hom where
  app n := ⟨fun p : Spectrum.FibreSpace i.hom n => (⟨((X.ρ g).app n p.1.1,
      ((Y.ρ g).app n).comp p.1.2),
      (congrArg ((Y.ρ g).app n) p.2.1).trans ((Y.ρ g).map_base n),
      (congrArg ((Y.ρ g).app n) p.2.2).trans
        (DFunLike.congr_fun (congrArg (fun φ => Spectrum.Hom.app φ n) (i.comm g)) p.1.1).symm⟩ :
        Spectrum.FibreSpace i.hom n),
    Continuous.subtype_mk (Continuous.prodMk
      ((map_continuous _).comp (continuous_fst.comp continuous_subtype_val))
      ((ContinuousMap.continuous_postcomp _).comp
        (continuous_snd.comp continuous_subtype_val))) _⟩
  map_base n := Subtype.ext (Prod.ext ((X.ρ g).map_base n)
    (ContinuousMap.ext fun _ => (Y.ρ g).map_base n))
  comm n t (p : Spectrum.FibreSpace i.hom n) := Subtype.ext (Prod.ext ((X.ρ g).comm n t p.1.1)
    (ContinuousMap.ext fun s => (Y.ρ g).comm n t (p.1.2 s)))

/-- The homotopy fibre of an equivariant map of Borel spectra, with the induced action: the point
and each value of the path are moved by the actions on the source and the target. -/
def borelFibre {G : Type} [Group G] [Finite G] {X Y : BorelSpectrum G} (i : X ⟶ Y) : BorelSpectrum G where
  V := Spectrum.homotopyFibre i.hom
  ρ :=
    { toFun := borelFibreMap i
      map_one' := by
        refine Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun
          (p : Spectrum.FibreSpace i.hom n) => Subtype.ext (Prod.ext ?_ (ContinuousMap.ext ?_)))
        · exact DFunLike.congr_fun (congrArg (fun φ => Spectrum.Hom.app φ n) X.ρ.map_one) p.1.1
        · exact fun s =>
            DFunLike.congr_fun (congrArg (fun φ => Spectrum.Hom.app φ n) Y.ρ.map_one) (p.1.2 s)
      map_mul' := fun g h => by
        refine Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun
          (p : Spectrum.FibreSpace i.hom n) => Subtype.ext (Prod.ext ?_ (ContinuousMap.ext ?_)))
        · exact DFunLike.congr_fun (congrArg (fun φ => Spectrum.Hom.app φ n) (X.ρ.map_mul g h)) p.1.1
        · exact fun s => DFunLike.congr_fun
            (congrArg (fun φ => Spectrum.Hom.app φ n) (Y.ρ.map_mul g h)) (p.1.2 s) }

/-- The projection of the equivariant homotopy fibre to the source. -/
def borelFibreProjection {G : Type} [Group G] [Finite G] {X Y : BorelSpectrum G} (i : X ⟶ Y) :
    borelFibre i ⟶ X where
  hom := Spectrum.fibreProjection i.hom
  comm _ := Spectrum.Hom.ext (funext fun _ => rfl)

/-- The twisted integers `Z(1) = 2πi ℤ` in the complex numbers. -/
def IsRealExponentialInclusion.twistedIntegers : AddSubgroup ℂ :=
  AddSubgroup.zmultiples (2 * Real.pi * Complex.I)

/-- The graded abelian group `C` is that of `ℂ` in degree `n + 1` alone, and an additive
identification carries `σ` to complex conjugation and `f` to an injection with image `Z(1)`: the
effect on homotopy of the `(n + 1)`-fold suspension of `Z(1) → ℂ` of real structures. -/
def IsRealExponentialInclusion.IsTwistedIntegersInclusion {A C : ℤ → Type} [∀ k, AddCommGroup (C k)] (n : ℕ)
    (σ : ∀ k, C k → C k) (f : ∀ k, A k → C k) : Prop :=
  (∀ k : ℤ, k ≠ n + 1 → Subsingleton (C k)) ∧ ∃ ι : C (n + 1) ≃+ ℂ,
    (∀ c, ι (σ _ c) = starRingEnd ℂ (ι c)) ∧ Function.Injective (ι ∘ f _) ∧
      Set.range (ι ∘ f _) = IsRealExponentialInclusion.twistedIntegers

/-- The source `Σ^(n+1) IZ(1)^γ` of the inclusion, for a model `J` of `IZ(1)`. -/
abbrev suspendedTwist (J : Spectrum) (n : ℕ) : BorelSpectrum TwoGroup :=
  gammaTwist (trivialBorel TwoGroup (J.shift (n + 1)))

/-- `J` is `IZ(1)` and `i : Σ^(n+1) IZ(1)^γ → H` is the first map of the `(n + 1)`-fold suspension
of the cofibration sequence `IZ(1)^γ → HC → IC^×` of real structures, the inclusion in
`Σ^(n+1) HC` with its complex conjugation: for an additive bijection `ι` of the stable homotopy of
`H` in degree `n + 1` with `ℂ`, the non-trivial element acts by conjugation and `i` is injective
there with image `Z(1)`, and the other stable homotopy groups of `H` are trivial. The real
structure of `Σⁿ IC^×` is then that of the homotopy fibre `borelFibre i`.


-/
def IsRealExponentialInclusion {J : Spectrum} {n : ℕ} {H : BorelSpectrum TwoGroup}
    (i : suspendedTwist J n ⟶ H) : Prop :=
  IsAndersonDual J ∧ StableHomotopy.IsRealExponentialInclusion.IsTwistedIntegersInclusion n
    (fun k => Spectrum.stableHomotopyMap (H.ρ (Multiplicative.ofAdd 1)) k)
    (fun k => Spectrum.stableHomotopyMap i.hom k)

/-- The theory with reflection structure underlying a reflection positive theory, the effect on
isomorphism classes of forgetting the positivity structure. -/
def forgetPositivity {X : RestrictionData} {J : Spectrum} {n : ℕ}
    (x : ReflectionPositiveTheoryClasses X J n) : ReflectionTheoryClasses X.bulk J n :=
  HomotopyPullbackClasses.toBulk x

/-- The deformation classes of discrete reflection positive theories: the image of the components
of the space of discrete theories among the isomorphism classes of continuous ones. The space of
discrete theories is the homotopy pullback of the continuous one and of the equivariant maps into
`Σⁿ (IC^×)^ν`, the homotopy fibre of `i : Σ^(n+1) IZ(1)^γ → Σ^(n+1) HC`, over the theories with
reflection structure, so this image is the set of classes whose reflection part lifts to that
fibre.


-/
def deformationClassesOfDiscreteTheories {X : RestrictionData} {J : Spectrum} {n : ℕ}
    {H : BorelSpectrum TwoGroup} (i : suspendedTwist J n ⟶ H) :
    Set (ReflectionPositiveTheoryClasses X J n) :=
  {x | ∃ v : BorelHomotopyClasses X.bulk (borelFibre i),
    v ≫ (borelEquivalences TwoGroup).Q.map (borelFibreProjection i) = forgetPositivity x}

end StableHomotopy

end Canon

end
