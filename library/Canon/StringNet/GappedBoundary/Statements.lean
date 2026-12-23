import Canon.CategoryTheory.Monoidal.Action.Indecomposable
import Canon.StringNet.BulkExcitation
import Canon.StringNet.BulkFusion
import Canon.StringNet.GappedBoundary.Model
import Canon.TensorCat.DrinfeldCenter.Rigid
import Canon.TensorCat.Functor
import Canon.TensorCat.GappedBoundary.Excitation
import Canon.TensorCat.OppositeDualCategory
import Canon.TensorCat.Unitarizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Gapped boundaries of Levin–Wen models

The theorem of Kitaev and Kong: the Levin–Wen model of a unitary fusion category `C` extends to
a boundary defined by an indecomposable module category `M`, with commuting orthogonal projectors;
the excitations on the boundary fuse as the category of module endofunctors of `M` and those in the
bulk fuse and braid as the Drinfeld centre of `C`, which is also the centre of the boundary
category.
-/

universe v u u₂

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

/-- **Gapped lattice boundaries of Levin–Wen models** (Kitaev and Kong). Let `C` be a unitary
fusion category with its spherical structure of positive dimensions and `M` an indecomposable
unitary `C`-module category.

1. On every finite trivalent lattice in a surface with boundary, the vertex and plaquette terms of
   the extended model are orthogonal projectors of its Hilbert space that commute, each is supported
   near a plaquette it sits on, and some nonzero state is fixed by all of them. The Hamiltonian is
   self-adjoint and its eigenvalues are natural numbers: the lowest, `0`, is separated from the
   others by a gap at least `1`.
2. The module endofunctors of `M`, with composition as product, form a unitary fusion category,
   and an equivalence to the boundary excitations carries this product to fusion, with the
   associativity and unit constraints.
3. The excitations of the bulk, which are those of the trivial domain wall `C` acted on from both
   sides, fuse and braid as the Drinfeld centre of `C`: an equivalence carries the product to
   fusion, the unit to the vacuum and the braiding to the exchange of two excitations. As
   excitations on a circle, the completion of the tube category, they form the same category. The
   centre is a unitary modular category, braided equivalent to the centre of the boundary category.

In (2) and (3) the first factor of a product is the excitation further along the boundary, the
bulk on its left.
That a category is unitary fusion, or unitary modular, is read up to equivalence
(`TensorCat.IsUnitarizable`, `TensorCat.IsUnitarizableModular`).
That `M` is semisimple with finitely many simples is part of its being a unitary module category
and is repeated only as instances for the terms of the model.

Catalogue: qt-thm-w-kitaevkong-gapped-lattice-boundaries-of-levinwen
Convention: the excitations are Kitaev–Kong's model-specific ones, those of (3) by their trivial-wall construction. The pivotal structure is the canonical one, with positive dimensions (`hdim`). `F ⊗ G = G ∘ F`, as on their p. 14.
First proved or stated (we believe): Levin, Wen (2005), String-net condensation: a physical mechanism for topological phases [bulk]; Kitaev, Kong (2012), Models for gapped boundaries and domain walls [boundary]. -/
theorem levinWen_gappedBoundary
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
    [IsFusion ℂ C] [IsSpherical C] [DaggerCategory C] [IsCStarFusion C]
    (hdim : ∀ X : C, Simple X →
      ∃ r : ℝ, 0 < r ∧ PivotalCategoryB.dim X = (r : ℂ) • 𝟙 (𝟙_ C))
    {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
    [DaggerCategory M] [IsCStarModuleCategory C M] [IsSemisimple M]
    [Finite (TensorCat.SimpleClass M)]
    (hM : IsIndecomposableModuleCategory C M) :
    (∀ (V W E : Type) (L : SurfaceLattice V W E),
      (∀ i, (L.term ℂ C M i).IsSymmetricProjection) ∧
      (∀ i j, Commute (L.term ℂ C M i) (L.term ℂ C M j)) ∧
      (∀ p, L.IsSupportedNear ℂ C M p (L.term ℂ C M (.inr (.inr p)))) ∧
      (∀ i, ∃ p, L.IsSupportedNear ℂ C M p (L.term ℂ C M i)) ∧
      (∃ ψ : L.Space ℂ C M, ψ ≠ 0 ∧ ∀ i, L.term ℂ C M i ψ = ψ) ∧
      (L.hamiltonian ℂ C M).IsSymmetric ∧
      ∀ z, Module.End.HasEigenvalue (L.hamiltonian ℂ C M) z → ∃ n : ℕ, z = (n : ℂ)) ∧
    (IsFusion ℂ (oppositeDualCat ℂ C M) ∧
      IsUnitarizable (oppositeDualCat ℂ C M) ∧
      Nonempty (BoundaryExcitation.FusionEquivalence (k := ℂ) (C := C) (M := M)
        (oppositeDualCat ℂ C M))) ∧
    Nonempty (BulkExcitation ℂ C ≌ DrinfeldCenter C) ∧
    ∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear ℂ (DrinfeldCenter C))
      (_ : Preadditive (DrinfeldCenter (oppositeDualCat ℂ C M)))
      (_ : Linear ℂ (DrinfeldCenter (oppositeDualCat ℂ C M))),
      DrinfeldCenter.IsInherited ℂ C ∧ DrinfeldCenter.IsInherited ℂ (oppositeDualCat ℂ C M) ∧
        IsFusion ℂ (DrinfeldCenter C) ∧
        Nonempty (BulkFusionEquivalence (k := ℂ) (C := C) (DrinfeldCenter C)) ∧
        IsUnitarizableModular (DrinfeldCenter C) ∧
        IsBraidedEquivalent ℂ (DrinfeldCenter C) (DrinfeldCenter (oppositeDualCat ℂ C M)) :=
  sorry

end StringNet
