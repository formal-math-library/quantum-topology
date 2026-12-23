import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelHomotopies
import Canon.Other.Proofs.Lemmas.StableHomotopy.Cofibre

/-!
# Mapping cones of equivariant maps

The mapping cone of an equivariant map of Borel spectra carries the action on both pieces. An
equivariant map of the target extends over it equivariantly once an equivariant homotopy from its
restriction to the constant map is given.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory
open scoped unitInterval

variable {G : Type} [Group G] [Finite G] {X Y T X' Y' : BorelSpectrum G}

/-- The mapping cone of an equivariant map, each element acting on both pieces. -/
def borelCofibre (φ : X ⟶ Y) : BorelSpectrum G where
  V := Spectrum.cofibre φ.hom
  ρ :=
    { toFun := fun g => Spectrum.cofibreMap (X.ρ g) (Y.ρ g) (φ.comm g).symm
      map_one' := Spectrum.cofibre_hom_ext
        (fun n s x => congrArg (fun z => Spectrum.coneMap φ.hom n (s, z))
          (DFunLike.congr_fun (congrArg (fun a : X.V ⟶ X.V => a.app n) (map_one X.ρ)) x))
        (Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun y =>
          congrArg (Spectrum.coneTarget φ.hom n)
            (DFunLike.congr_fun (congrArg (fun a : Y.V ⟶ Y.V => a.app n) (map_one Y.ρ)) y)))
      map_mul' := fun g h => Spectrum.cofibre_hom_ext
        (fun n s x => congrArg (fun z => Spectrum.coneMap φ.hom n (s, z))
          (DFunLike.congr_fun (congrArg (fun a : X.V ⟶ X.V => a.app n) (map_mul X.ρ g h)) x))
        (Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun y =>
          congrArg (Spectrum.coneTarget φ.hom n)
            (DFunLike.congr_fun (congrArg (fun a : Y.V ⟶ Y.V => a.app n) (map_mul Y.ρ g h)) y))) }

/-- The inclusion of the target in the equivariant mapping cone. -/
def borelCofibreInclusion (φ : X ⟶ Y) : Y ⟶ borelCofibre φ where
  hom := Spectrum.cofibreInclusion φ.hom
  comm _ := rfl

/-- The equivariant map out of the cone given by a map of the target and an equivariant homotopy
from its restriction to the constant map. -/
def borelCofibreDesc (φ : X ⟶ Y) (ψ : Y ⟶ T) (H : X ⟶ borelPaths T)
    (h₀ : H.hom ≫ T.V.pathsEval 0 = φ.hom ≫ ψ.hom)
    (h₁ : H.hom ≫ T.V.pathsEval 1 = Spectrum.trivialMap X.V T.V) : borelCofibre φ ⟶ T where
  hom := Spectrum.cofibreDesc φ.hom ψ.hom H.hom h₀ h₁
  comm g := Spectrum.cofibre_hom_ext
    (fun n s x => congrArg (fun p => Spectrum.pathOf p s)
      (DFunLike.congr_fun (congrArg (fun a : X.V ⟶ T.V.paths => a.app n) (H.comm g)) x))
    (ψ.comm g)

theorem borelCofibreInclusion_desc (φ : X ⟶ Y) (ψ : Y ⟶ T) (H : X ⟶ borelPaths T)
    (h₀ : H.hom ≫ T.V.pathsEval 0 = φ.hom ≫ ψ.hom)
    (h₁ : H.hom ≫ T.V.pathsEval 1 = Spectrum.trivialMap X.V T.V) :
    borelCofibreInclusion φ ≫ borelCofibreDesc φ ψ H h₀ h₁ = ψ :=
  rfl

/-- The map of equivariant cones of a commutative square. -/
def borelCofibreMap {φ : X ⟶ Y} {φ' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y')
    (w : φ ≫ b = a ≫ φ') : borelCofibre φ ⟶ borelCofibre φ' where
  hom := Spectrum.cofibreMap a.hom b.hom (congrArg Action.Hom.hom w)
  comm g := Spectrum.cofibre_hom_ext
    (fun n s x => congrArg (fun z => Spectrum.coneMap φ'.hom n (s, z))
      (DFunLike.congr_fun (congrArg (fun f : X.V ⟶ X'.V => f.app n) (a.comm g)) x))
    (Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun y =>
      congrArg (Spectrum.coneTarget φ'.hom n)
        (DFunLike.congr_fun (congrArg (fun f : Y.V ⟶ Y'.V => f.app n) (b.comm g)) y)))

theorem borelCofibreInclusion_map {φ : X ⟶ Y} {φ' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y')
    (w : φ ≫ b = a ≫ φ') :
    borelCofibreInclusion φ ≫ borelCofibreMap a b w = b ≫ borelCofibreInclusion φ' :=
  rfl

end StableHomotopy

end Canon

end
