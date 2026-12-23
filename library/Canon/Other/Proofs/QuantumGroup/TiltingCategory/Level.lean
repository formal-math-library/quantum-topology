import Canon.Other.Proofs.Category.DualClosed
import Canon.Other.Proofs.Category.NegligibleQuotient.Subcategory
import Canon.Other.Proofs.QuantumGroup.Alcove
import Canon.Other.Proofs.QuantumGroup.RMatrixAction
import Canon.Other.Proofs.QuantumGroup.TiltingCategory
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The categories of a quantum group at a level

At `ℓ = m (k + h^∨)` the category `G_k` is the quotient of tilting modules at `q = exp (π i / ℓ)`
by negligible morphisms. A set of weights cuts out a full subcategory; the whole weight lattice
gives `G_k` and the root lattice its subcategory of integer weights.

## Main definitions

* `Canon.CartanDatum.levelRoot`: the root `exp (π i / (ℓ L))` of the parameter.
* `Canon.CartanDatum.rootWeights`: the root lattice inside the weights.
* `Canon.LusztigSpecialisation.weightsIn`: tilting modules with all weights in a given set.
* `Canon.IsLevelCategory`: being, up to equivalence, such a subcategory of `G_k`.
-/

noncomputable section

open CategoryTheory

namespace Canon

namespace CartanDatum

variable {I : Type*} [Fintype I] (D : CartanDatum I)

/-- The root `exp (π i / (ℓ L))` of the parameter `q = exp (π i / ℓ)`, where `L` is the least
positive integer for which `L (λ | μ)` is always an integer, the form on weights being taken with
short roots of squared length two.


-/
def levelRoot (ℓ : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (Real.pi * Complex.I / (ℓ * D.weightDenominator)))
    (Complex.exp_ne_zero _)

/-- The subgroup of the weights spanned by the simple roots in fundamental coordinates. For a
datum of finite type the simple roots are independent, so this is a copy of the root lattice.


-/
def rootWeights : AddSubgroup (I → ℤ) :=
  AddSubgroup.closure (Set.range D.weightLattice.root)

end CartanDatum

namespace LusztigSpecialisation

variable {I : Type*} (D : CartanDatum I) {k : Type*} [Field k] [CharZero k] (ζ : kˣ)

/-- The tilting modules all of whose weights lie in a given set, as a property of objects of the
category of tilting modules.


-/
def weightsIn (Λ : Set (I → ℤ)) : ObjectProperty (tiltingModules D ζ).FullSubcategory :=
  fun X => ∀ μ, weightSpace D ζ X.obj μ ≠ ⊥ → μ ∈ Λ

end LusztigSpecialisation

open LusztigSpecialisation

/-- `C` is, up to linear ribbon equivalence, the category of the quantum group of the simple datum
`D`, normalised by symmetriser one on a short root, at `q = exp (π i / ℓ)`, cut down to the weights
in `Λ`, a union of cosets of the root lattice. The weight zero lies in the fundamental alcove at
`ℓ`; the tilting modules at `q` are closed under tensor products and duals; they form a ribbon
category in which, for every reduced word of the longest element, the braiding is the R-matrix of
that word at `exp (π i / (ℓ L))` and the twist its inverse ribbon element; and `C` is the full
subcategory of the quotient by negligible morphisms on the images of the modules with weights in
`Λ`. With all weights it is `G_k` and with the root lattice its subcategory of integer weights,
for `ℓ = m (k + h^∨)`.


-/
def IsLevelCategory {I : Type} [Fintype I] (D : CartanDatum I) (ℓ : ℕ) (Λ : Set (I → ℤ))
    (C : Type*) [Category C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C] : Prop :=
  D.IsSimple ∧ (∃ i, D.d i = 1) ∧ (0 : I → ℤ) ∈ D.fundamentalAlcove ℓ ∧
  (∀ μ ∈ Λ, ∀ ν ∈ D.rootWeights, μ + ν ∈ Λ) ∧
  ∃ (_ : (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).IsMonoidal)
    (_ : IsClosedUnderRightDuals (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)))
    (_ : BraidedCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory),
    letI := DualClosed.rightRigidCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator))
    ∃ (_ : RibbonCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory),
      (∀ word : List I, D.IsLongestWord word →
        ∀ X Y : (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory,
        IsRMatrixCommutor D (D.levelRoot ℓ ^ D.weightDenominator) (D.levelRoot ℓ) word X.obj Y.obj
          (BraidedCategory.braiding X Y).hom.hom.hom.hom.hom) ∧
      (∀ word : List I, D.IsLongestWord word →
        ∀ X : (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory,
        IsInverseRibbonAction D (D.levelRoot ℓ ^ D.weightDenominator) (D.levelRoot ℓ) word X.obj
          (RibbonCategory.twist X).hom.hom.hom.hom.hom) ∧
      IsQuotientSubcategory ℂ (weightsIn D (D.levelRoot ℓ ^ D.weightDenominator) Λ) C

end Canon

end
