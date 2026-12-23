import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereStabilisation
import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreMap

/-!
# The sphere family in the fibre of the quotient map

The sweep is a null homotopy of the collapse of the family of spheres followed by the quotient map
to the spectrum of the whole group of the family. So the collapse lifts to the homotopy fibre of
that quotient map, and the lift commutes with the symmetries of the family.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory
open scoped unitInterval

namespace Spectrum

variable {E F T : Spectrum}

/-- A map with a null homotopy of its composite with `φ` as a map into the homotopy fibre of
`φ`. -/
def fibreLift (φ : E ⟶ F) (ψ : T ⟶ E) (H : T ⟶ F.paths)
    (h₀ : H ≫ F.pathsEval 0 = ψ ≫ φ) (h₁ : H ≫ F.pathsEval 1 = trivialMap T F) :
    T ⟶ homotopyFibre φ where
  app n := ⟨fun x => (⟨(ψ.app n x, (show C(I, F.space n) from H.app n x).comp
      ⟨σ, unitInterval.continuous_symm⟩),
      (congrArg (show C(I, F.space n) from H.app n x) unitInterval.symm_zero).trans
        (DFunLike.congr_fun (congrFun (congrArg Hom.app h₁) n) x),
      (congrArg (show C(I, F.space n) from H.app n x) unitInterval.symm_one).trans
        (DFunLike.congr_fun (congrFun (congrArg Hom.app h₀) n) x)⟩ : FibreSpace φ n),
    ((ψ.app n).continuous.prodMk ((ContinuousMap.continuous_precomp _).comp
      (H.app n).continuous)).subtype_mk _⟩
  map_base n := Subtype.ext (Prod.ext (ψ.map_base n) (ContinuousMap.ext fun s =>
    congrArg (fun p : C(I, F.space n) => p (σ s)) (H.map_base n)))
  comm n t x := Subtype.ext (Prod.ext (ψ.comm n t x) (ContinuousMap.ext fun s =>
    congrArg (fun p : C(I, F.space (n + 1)) => p (σ s)) (H.comm n t x)))

end Spectrum

namespace ThomDatum.SphereFibration

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ThomDatum ι} {S : D.SphereFibration}
  (N' : Subgroup D.K) (hN' : IsClosed (N' : Set D.K)) (hle : S.group ≤ N') (hD : D.N ≤ N')

/-- The collapse of the family of spheres, lifted by the sweep to the homotopy fibre of the
quotient map to the spectrum of `N'`. -/
def sphereLift : S.sphereSource ⟶ Spectrum.homotopyFibre (widen (D := D) N' hN' hD) :=
  Spectrum.fibreLift _ S.sphereMap (sweep N' hN' hle) (sweep_pathsEval_zero N' hN' hle hD)
    (sweep_pathsEval_one N' hN' hle)

/-- The lift commutes with a symmetry and any map of the larger spectrum that translates the
classes by it. -/
theorem sphereSmulHom_comp_sphereLift (g : S.symmetries)
    (ψ : (widened (D := D) N' hN').madsenTillmann ⟶ (widened (D := D) N' hN').madsenTillmann)
    (hψ : ∀ (q : ℕ) (b : (widened (D := D) N' hN').Point q),
      ψ.app q (Quotient.mk _ b : (widened (D := D) N' hN').ThomSpace q) =
        (Quotient.mk _ ((g : D.K) • b) : (widened (D := D) N' hN').ThomSpace q))
    (w : widen (D := D) N' hN' hD ≫ ψ = S.smulHom g ≫ widen (D := D) N' hN' hD) :
    S.sphereSmulHom g ≫ sphereLift N' hN' hle hD =
      sphereLift N' hN' hle hD ≫ Spectrum.fibreMap (S.smulHom g) ψ w := by
  refine Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x => ?_)
  refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun s => ?_))
  · exact DFunLike.congr_fun (congrFun (congrArg Spectrum.Hom.app
      (S.sphereSmulHom_comp_sphereMap g)) n) x
  · rcases n with _ | q
    · exact (ψ.map_base 0).symm
    induction (x : Quotient (S.sphereSetoid q)) using Quotient.inductionOn with
    | _ a =>
      refine Eq.trans ?_ (hψ (q + 1) (sweepPoint N' hN' (σ s, a))).symm
      exact congrArg (Quotient.mk _) (sweepPoint_smul N' hN' (g : D.K) (σ s) a)

end ThomDatum.SphereFibration

end StableHomotopy

end Canon

end
