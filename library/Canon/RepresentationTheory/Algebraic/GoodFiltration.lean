import Canon.AlgebraicGeometry.Group.Reductive.AdjointQuotient
import Canon.AlgebraicGeometry.Group.Reductive.Representation
import Canon.CategoryTheory.Triangulated.TStructure.Defs
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.SupIndep
import Mathlib.RingTheory.Bialgebra.Convolution


universe u

open CategoryTheory TensorProduct AlgebraicGeometry.AffineGroupScheme

noncomputable section

namespace HopfAlgebra

variable {k : Type u} [CommRing k] {X V : Type u} [AddCommGroup X] [AddCommGroup V] [Module k V]

def torusWeightSpace (ρ : Representation (convPointsFunctor k (AddMonoidAlgebra k X)) V) (μ : X) :
    Submodule k V :=
  LinearMap.ker ((Units.val (α := Module.End (AddMonoidAlgebra k X) (AddMonoidAlgebra k X ⊗[k] V))
      ((ρ.app (CommAlgCat.of k (AddMonoidAlgebra k X))).hom
        (torusPoint (AlgHom.id k (AddMonoidAlgebra k X)) (AddMonoidAlgebra.of k X)))
    ).restrictScalars k ∘ₗ TensorProduct.mk k _ V 1 -
      TensorProduct.mk k _ V (AddMonoidAlgebra.single μ 1))

def weightTruncation (Δ : Set X) (ν : ℚ ⊗[ℤ] X)
    (ρ : Representation (convPointsFunctor k (AddMonoidAlgebra k X)) V) : Submodule k V :=
  ⨆ (μ : X) (_ : (1 : ℚ) ⊗ₜ[ℤ] μ - ν ∈ PointedCone.hull ℚ ((fun α => (1 : ℚ) ⊗ₜ[ℤ] α) '' Δ)),
    torusWeightSpace ρ μ

variable {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H']

def pointsRestriction (π : H →ₐc[k] H') : convPointsFunctor k H' ⟶ convPointsFunctor k H where
  app R := GrpCat.ofHom (Units.map
    { toFun := fun g => WithConv.toConv (g.ofConv.comp (π : H →ₐ[k] H'))
      map_one' := WithConv.ofConv_injective (AlgHom.ext fun h => by
        simp only [AlgHom.coe_comp, BialgHom.coe_toAlgHom, Function.comp_apply,
          AlgHom.convOne_apply, CoalgHomClass.counit_comp_apply])
      map_mul' := fun f g =>
        WithConv.ofConv_injective (AlgHom.convMul_comp_bialgHom_distrib f g π) })
  naturality _ _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext rfl)

namespace SplitReductiveGroup

variable {ι Y : Type u} [Finite ι] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
  (G : SplitReductiveGroup k H ι X Y)

abbrev WeightProfile (_G : SplitReductiveGroup k H ι X Y) : Type u := ℚ ⊗[ℤ] X

def IsWeightFunctional (ρ : Representation (convPointsFunctor k H) V) (l : X) (ψ : V →ₗ[k] k) :
    Prop :=
  ∀ v : V, TensorProduct.rid k _ (ψ.lTensor _ (Units.val
    (α := Module.End (AddMonoidAlgebra k X) (AddMonoidAlgebra k X ⊗[k] V))
    ((ρ.app (CommAlgCat.of k (AddMonoidAlgebra k X))).hom (torusPoint
      (G.torus : H →ₐ[k] AddMonoidAlgebra k X) (AddMonoidAlgebra.of k X))) (1 ⊗ₜ v))) =
    AddMonoidAlgebra.single l (ψ v)

def IsCostandardModule (b : G.rootDatum.Base) (l : X)
    (ρ : Representation (convPointsFunctor k H) V) (φ : V →ₗ[k] k) : Prop :=
  b.IsDominant l ∧ G.IsWeightFunctional ρ l φ ∧
    (∀ μ, G.weightSpace ρ μ ≠ ⊥ → b.RationalDominanceLE μ l) ∧
    ∀ (M : Type u) [AddCommGroup M] [Module k M] (σ : Representation (convPointsFunctor k H) M),
      (∀ μ, G.weightSpace σ μ ≠ ⊥ → b.RationalDominanceLE μ l) → ∀ ψ : M →ₗ[k] k,
        G.IsWeightFunctional σ l ψ → ∃! f : M →ₗ[k] V, IsEquivariant σ ρ f ∧ φ ∘ₗ f = ψ

structure GoodFiltration (b : G.rootDatum.Base) (ρ : Representation (convPointsFunctor k H) V) where
  step : ℕ → Submodule k V
  step_zero : step 0 = ⊥
  monotone : Monotone step
  exhaustive : ⨆ i, step i = ⊤
  index : ℕ → Type u
  piece : ∀ i, index i → ModuleCat.{u} k
  pieceRep : ∀ i j, Representation (convPointsFunctor k H) (piece i j)
  weight : ∀ i, index i → X
  pieceFunctional : ∀ i j, piece i j →ₗ[k] k
  isCostandard : ∀ i j, G.IsCostandardModule b (weight i j) (pieceRep i j) (pieceFunctional i j)
  lift : ∀ i j, piece i j →ₗ[k] V
  lift_equivariant : ∀ i j (R : CommAlgCat.{u} k) (g : Points k H R) (w : piece i j),
    Units.val (α := Module.End R (R ⊗[k] V)) ((ρ.app R).hom g) ((lift i j).baseChange R (1 ⊗ₜ w)) -
      (lift i j).baseChange R (Units.val (α := Module.End R (R ⊗[k] piece i j))
        (((pieceRep i j).app R).hom g) (1 ⊗ₜ w)) ∈ (step i).baseChange R
  injective : ∀ i j, LinearMap.ker ((step i).mkQ ∘ₗ lift i j) = ⊥
  independent : ∀ i, iSupIndep fun j => LinearMap.range ((step i).mkQ ∘ₗ lift i j)
  iSup_eq : ∀ i, ⨆ j, LinearMap.range ((step i).mkQ ∘ₗ lift i j) = (step (i + 1)).map (step i).mkQ

def HasGoodFiltration (b : G.rootDatum.Base) (ρ : Representation (convPointsFunctor k H) V) :
    Prop :=
  Nonempty (G.GoodFiltration b ρ)

structure GoodFiltrationCoresolution (b : G.rootDatum.Base)
    (ρ : Representation (convPointsFunctor k H) V) (n : ℕ) where
  term : ℕ → ModuleCat.{u} k
  termRep : ∀ i, Representation (convPointsFunctor k H) (term i)
  hasGoodFiltration : ∀ i, G.HasGoodFiltration b (termRep i)
  subsingleton : ∀ i, n < i → Subsingleton (term i)
  augmentation : V →ₗ[k] term 0
  differential : ∀ i, term i →ₗ[k] term (i + 1)
  augmentation_equivariant : IsEquivariant ρ (termRep 0) augmentation
  differential_equivariant : ∀ i, IsEquivariant (termRep i) (termRep (i + 1)) (differential i)
  ker_augmentation : LinearMap.ker augmentation = ⊥
  exact_zero : LinearMap.range augmentation = LinearMap.ker (differential 0)
  exact_succ : ∀ i, LinearMap.range (differential i) = LinearMap.ker (differential (i + 1))

def goodFiltrationDim (b : G.rootDatum.Base) (ρ : Representation (convPointsFunctor k H) V) :
    ℕ∞ :=
  ⨅ (n : ℕ) (_ : Nonempty (G.GoodFiltrationCoresolution b ρ n)), (n : ℕ∞)

def IsDonkinSubgroup (b : G.rootDatum.Base) {ι' X' Y' : Type u} [Finite ι'] [AddCommGroup X']
    [AddCommGroup Y'] [Module.Finite ℤ X'] [Module.Finite ℤ Y'] {H' : Type u} [CommRing H']
    [HopfAlgebra k H'] (G' : SplitReductiveGroup k H' ι' X' Y') (b' : G'.rootDatum.Base)
    (π : H →ₐc[k] H') : Prop :=
  (∀ (W : Type u) [AddCommGroup W] [Module k W] (ρ : Representation (convPointsFunctor k H) W),
    G.HasGoodFiltration b ρ → G'.HasGoodFiltration b' (pointsRestriction π ≫ ρ)) ∧
    Function.Surjective π

def IsGoodFiltrationTStructure (b : G.rootDatum.Base) {C : Type*} [Category C] [Preadditive C]
    [Limits.HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] (t : Triangulated.TStructure C) (weyl costd : X → C) : Prop :=
  (∀ M, t.le 0 M ↔ ∀ μ, b.IsDominant μ → ∀ i : ℤ, 0 < i → ∀ f : weyl μ ⟶ M⟦i⟧, f = 0) ∧
    ∀ M, t.ge 0 M ↔ ∀ μ, b.IsDominant μ → ∀ i : ℤ, i < 0 → ∀ f : costd μ ⟶ M⟦i⟧, f = 0

end SplitReductiveGroup

end HopfAlgebra
