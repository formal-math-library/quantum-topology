import Canon.Other.Proofs.Lemmas.StableHomotopy.SigmaSuspension
import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelFibreMaps
import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreCofibre
import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreComposite
import Canon.Other.Proofs.Lemmas.StableHomotopy.ReverseLoop

/-!
# The unit of the suspension by the sign representation

The unit is a Borel equivalence: up to reparametrisation of the lines of the cone it is the
comparison of the homotopy fibre of the map to a point with the loops of its cone. So the stable
homotopy of the suspension is that of the spectrum one degree lower, and an element other than
the identity acts with the opposite sign.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Spectrum
open scoped unitInterval

namespace Spectrum

variable (E : Spectrum)

/-- A spectrum is the homotopy fibre of its map to a point. -/
def toPointFibre : E ⟶ homotopyFibre (trivialMap E pointSpectrum) where
  app n := ⟨fun x => ⟨(x, ContinuousMap.const I (pointSpectrum.base n)), rfl, rfl⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩
  map_base _ := rfl
  comm n t _ := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ =>
    (pointSpectrum.structureMap_collapse n t _ (.inr (.inr rfl))).symm))

theorem toPointFibre_mem : stableEquivalences E.toPointFibre := fun k => by
  have h₁ : E.toPointFibre ≫ fibreProjection (trivialMap E pointSpectrum) = 𝟙 E :=
    Hom.ext (funext fun _ => ContinuousMap.ext fun _ => rfl)
  have h₂ : fibreProjection (trivialMap E pointSpectrum) ≫ E.toPointFibre = 𝟙 _ :=
    Hom.ext (funext fun n => ContinuousMap.ext fun _ => Subtype.ext (Prod.ext rfl
      (ContinuousMap.ext fun _ => (subsingleton_pointSpace n).elim _ _)))
  refine ⟨Function.LeftInverse.injective
      (g := stableHomotopyMap (fibreProjection (trivialMap E pointSpectrum)) k) fun c => ?_,
    Function.RightInverse.surjective
      (g := stableHomotopyMap (fibreProjection (trivialMap E pointSpectrum)) k) fun c => ?_⟩
  · rw [← Function.comp_apply (f := stableHomotopyMap _ k), ← stableHomotopyMap_comp, h₁,
      stableHomotopyMap_id, id]
  · rw [← Function.comp_apply (f := stableHomotopyMap _ k), ← stableHomotopyMap_comp, h₂,
      stableHomotopyMap_id, id]

/-- The time of the cone at the stage `t` of the deformation of its lines. -/
def lineTime (t u : I) : I :=
  Set.projIcc 0 1 zero_le_one ((1 - (t : ℝ)) * u + t * max 0 (2 * (u : ℝ) - 1))

theorem continuous_lineTime : Continuous fun q : I × I => lineTime q.1 q.2 := by
  refine continuous_projIcc.comp ?_
  fun_prop

theorem lineTime_zero (u : I) : lineTime 0 u = u := by
  rw [lineTime]
  simp

theorem lineTime_ends (t : I) : lineTime t 0 = 0 ∧ lineTime t 1 = 1 := by
  unfold lineTime
  norm_num [Set.projIcc_left, Set.projIcc_right]

/-- The deformation of the lines of the cone, a path of loops over each point. -/
def lineHomotopy : E ⟶ (pointCone E).loop.paths where
  app n := ⟨fun x => (⟨fun t =>
      ({ toFun := fun u => coneMap (trivialMap E pointSpectrum) n (lineTime t u, x)
         continuous_toFun := (coneMap (trivialMap E pointSpectrum) n).continuous.comp
           ((continuous_lineTime.comp (continuous_const.prodMk continuous_id)).prodMk
             continuous_const)
         source' := coneMap_pointCone_ends E (.inl (lineTime_ends t).1) x
         target' := coneMap_pointCone_ends E (.inr (lineTime_ends t).2) x } :
        Path ((pointCone E).base n) ((pointCone E).base n)),
      Path.continuous_uncurry_iff.1 ((coneMap (trivialMap E pointSpectrum) n).continuous.comp
        ((continuous_lineTime.comp (continuous_fst.prodMk continuous_snd)).prodMk
          continuous_const))⟩ : C(I, (pointCone E).loop.space n)),
    ContinuousMap.continuous_of_continuous_uncurry _
      (Path.continuous_uncurry_iff.1 ((coneMap (trivialMap E pointSpectrum) n).continuous.comp
        ((continuous_lineTime.comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).prodMk
            (continuous_fst.comp continuous_fst))))⟩
  map_base _ := ContinuousMap.ext fun _ => Path.ext (funext fun _ =>
    coneMap_base (trivialMap E pointSpectrum) _)
  comm _ _ _ := ContinuousMap.ext fun _ => Path.ext rfl

end Spectrum

/-- The unit of the suspension by the sign representation is a Borel equivalence. -/
theorem sigmaUnit_mem (X : BorelSpectrum TwoGroup) : borelEquivalences TwoGroup (sigmaUnit X) := by
  intro k
  let ψ := X.V.toPointFibre ≫ fibreToCofibreLoop (trivialMap X.V pointSpectrum)
  have hψ : Function.Bijective (stableHomotopyMap ψ k) := by
    rw [stableHomotopyMap_comp]
    exact (fibreToCofibreLoop_mem _ k).comp (X.V.toPointFibre_mem k)
  have h₀ : X.V.lineHomotopy ≫ (pointCone X.V).loop.pathsEval 0 = (sigmaUnit X).hom :=
    Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x => Path.ext (funext fun u =>
      congrArg (fun v => coneMap _ n (v, x)) (lineTime_zero u)))
  have h₁ : X.V.lineHomotopy ≫ (pointCone X.V).loop.pathsEval 1 = ψ :=
    Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x => Path.ext (funext fun u => by
      refine Eq.trans ?_ (fibreCofibreLoop_apply _ ((X.V.toPointFibre).app n x) u).symm
      show coneMap _ n (lineTime 1 u, x) = _
      rw [lineTime, Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
      split_ifs with h
      · rw [max_eq_left (by linarith), Set.projIcc_left]
        exact coneMap_zero _ x
      · rw [max_eq_right (by linarith)]
        refine congrArg (fun v => coneMap _ n (v, x)) ?_
        rw [SquareSweep.clamp]
        congr 1
        ring))
  have e : stableHomotopyMap (sigmaUnit X).hom k = stableHomotopyMap ψ k := funext fun a =>
    (inducedMap_Q _ k a).symm.trans ((congrArg (fun z => inducedMap z k a)
      (Q_map_eq_of_homotopy X.V.lineHomotopy h₀ h₁)).trans (inducedMap_Q _ k a))
  change Function.Bijective (stableHomotopyMap (sigmaUnit X).hom k)
  rw [e]
  exact hψ

/-- The stable homotopy of a spectrum is that of its suspension by the sign representation one
degree higher. -/
def sigmaHomotopyEquiv (X : BorelSpectrum TwoGroup) (k : ℤ) :
    X.V.StableHomotopyGroup k ≃+ (sigmaSuspension X).V.StableHomotopyGroup (k + 1) where
  toEquiv := (Equiv.ofBijective _ (sigmaUnit_mem X k)).trans
    ((sigmaSuspension X).V.loopHomotopyEquiv k)
  map_add' a b := (congrArg ((sigmaSuspension X).V.loopHomotopyEquiv k)
    (stableHomotopyMap_add (sigmaUnit X).hom a b)).trans (loopHomotopyEquiv_add _ _)

/-- An element other than the identity acts on the stable homotopy of the suspension by the sign
representation as minus its action one degree lower. -/
theorem sigmaHomotopyEquiv_ρ (X : BorelSpectrum TwoGroup) {g : TwoGroup} (hg : g ≠ 1) (k : ℤ)
    (a : X.V.StableHomotopyGroup k) :
    stableHomotopyMap ((sigmaSuspension X).ρ g) (k + 1) (sigmaHomotopyEquiv X k a) =
      -sigmaHomotopyEquiv X k (stableHomotopyMap (X.ρ g) k a) := by
  let V := (sigmaSuspension X).V
  let e := AddMonoidHom.mk' (V.loopHomotopyEquiv k) fun a b => loopHomotopyEquiv_add a b
  let η := stableHomotopyMap (sigmaUnit X).hom k
  have hρ : η (stableHomotopyMap (X.ρ g) k a) =
      -stableHomotopyMap (loopMap ((sigmaSuspension X).ρ g)) k (η a) := by
    refine (stableHomotopyMap_hom_ρ (sigmaUnit X) g a).trans ?_
    refine (congrFun (stableHomotopyMap_comp _ (reflectLoop V g) k) _).trans ?_
    rw [show reflectLoop V g = V.reverse from
      if_neg fun h => hg (Multiplicative.toAdd.injective h)]
    exact stableHomotopyMap_reverse _
  refine Eq.trans ?_ (map_neg e _)
  refine (loopHomotopyEquiv_map _ _).symm.trans (congrArg (V.loopHomotopyEquiv k) ?_)
  exact (neg_eq_iff_eq_neg.2 hρ).symm

end StableHomotopy

end Canon

end
