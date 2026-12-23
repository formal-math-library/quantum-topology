import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreComposite
import Canon.Other.Proofs.StableHomotopy.DiscreteTheory

/-!
# Maps of homotopy fibres of equivariant maps

A commutative square of equivariant maps induces an equivariant map of the homotopy fibres, and
the maps induced on stable homotopy by equivariant maps commute with the actions.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Spectrum

variable {G : Type} [Group G] [Finite G] {X Y X' Y' : BorelSpectrum G}

/-- The maps on stable homotopy of equivariant maps commute with the actions. -/
theorem stableHomotopyMap_hom_ρ (f : X ⟶ Y) (g : G) {k : ℤ} (c : X.V.StableHomotopyGroup k) :
    stableHomotopyMap f.hom k (stableHomotopyMap (X.ρ g) k c) =
      stableHomotopyMap (Y.ρ g) k (stableHomotopyMap f.hom k c) :=
  stableHomotopyMap_square (f.comm g) k c

/-- The map of equivariant homotopy fibres of a commutative square. -/
def borelFibreSquare {φ : X ⟶ Y} {φ' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y')
    (w : φ ≫ b = a ≫ φ') : borelFibre φ ⟶ borelFibre φ' where
  hom := fibreMap a.hom b.hom (congrArg Action.Hom.hom w)
  comm g := Hom.ext (funext fun n => ContinuousMap.ext fun p : FibreSpace φ.hom n =>
    Subtype.ext (Prod.ext
      (DFunLike.congr_fun (congrArg (fun f : X.V ⟶ X'.V => f.app n) (a.comm g)) p.1.1)
      (ContinuousMap.ext fun s =>
        DFunLike.congr_fun (congrArg (fun f : Y.V ⟶ Y'.V => f.app n) (b.comm g)) (p.1.2 s))))

/-- The boundary of an equivariant map commutes with the actions. -/
theorem boundaryHom_ρ (φ : X ⟶ Y) (g : G) {k : ℤ} (β : Y.V.StableHomotopyGroup (k + 1)) :
    stableHomotopyMap ((borelFibre φ).ρ g) k (boundaryHom φ.hom k β) =
      boundaryHom φ.hom k (stableHomotopyMap (Y.ρ g) (k + 1) β) :=
  boundaryHom_natural (φ.comm g).symm β

end StableHomotopy

end Canon

end
