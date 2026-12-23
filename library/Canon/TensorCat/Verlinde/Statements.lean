import Canon.TensorCat.Modular
import Canon.TensorCat.Verlinde
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Verlinde formula

Two statements about the S-matrix of a pre-modular category over an algebraically closed
field, indexed by the classes of simple objects.

* `TensorCat.verlinde_formula_premodular`: in a pre-modular category the products of two
  entries of a row of the S-matrix are given by the fusion multiplicities; in a modular
  category the S-matrix therefore diagonalises every fusion matrix.
* `TensorCat.verlinde_formula`: in a modular category the columns of the normalised S-matrix
  give pairwise distinct fusion characters, and the fusion multiplicities are recovered from
  the normalised S-matrix.

The fusion multiplicities of the category are the numbers `fusionCoeff k a.out b.out c.out`
for classes `a`, `b`, `c` of simple objects; fusion characters and fusion matrices are those of
`Canon.TensorCat.Verlinde`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The Verlinde formula in its pre-modular form.  Let `C` be a pre-modular category with
twist `θ` over an algebraically closed field `k`, with finitely many classes of simple
objects.  For classes `X`, `Y`, `Z` the S-matrix satisfies
`s_{XY} s_{XZ} = d(X) ∑_W N_{YZ}^W s_{XW}`.  If `C` is modular, then for each class `Y` the
S-matrix conjugates the fusion matrix of `Y` to the diagonal matrix with entries
`s_{XY} / d(X)`, and these scalars, for `X` running over the classes, are the eigenvalues of
the fusion matrix of `Y`.

Catalogue: qt-cor-verlinde-formula-the-s-matrix-diagonalises-the-fusion-matric
First proved or stated (we believe): Verlinde (1988), Fusion rules and modular transformations in 2D conformal field theory (statement); Moore, Seiberg (1988), Polynomial equations for rational conformal field theories (first proof); Rehren (1990), Braid group statistics and their superselection rules (product formula without non-degeneracy). -/
theorem verlinde_formula_premodular
    {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [IsFusion k C] [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
    (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsPremodular k θ) :
    (∀ X Y Z : SimpleClass C, sMatrix k θ X Y * sMatrix k θ X Z =
      ribbonScalarDim k θ X.out *
        ∑ W : SimpleClass C, (fusionCoeff k Y.out Z.out W.out : k) * sMatrix k θ X W) ∧
    (IsModular k θ →
      (∀ Y : SimpleClass C,
        sMatrix k θ *
            fusionMatrix k k Y * (sMatrix k θ)⁻¹ =
          Matrix.diagonal fun X : SimpleClass C =>
            sMatrix k θ X Y / ribbonScalarDim k θ X.out) ∧
      ∀ Y : SimpleClass C,
        spectrum k (fusionMatrix k k Y) =
          Set.range fun X : SimpleClass C => sMatrix k θ X Y / ribbonScalarDim k θ X.out) :=
  sorry

/-- The Verlinde formula.  Let `C` be a modular category with twist `θ` over an algebraically
closed field `k`, let `D` be a square root of the sum of the squares of the dimensions of the
simple objects, and write `s_{ab}` for the entry `S_{ab} / D` of the S-matrix divided by `D`.
Then the S-matrix has the dimensions of the simple objects in the row of the unit class, the
sum of their squares is not zero, and:

* no entry `s_{1x}` in the row of the unit class is zero, the function `a ↦ s_{ax} / s_{1x}`
  is a fusion character for every class `x`, and these characters are pairwise distinct;
* the fusion multiplicities are `N_{ab}^c = ∑_x s_{ax} s_{bx} s_{c^* x} / s_{1x}`, where `c^*`
  is the dual class.

Catalogue: qt-cor-verlinde-formula
First proved or stated (we believe): Verlinde (1988), Fusion rules and modular transformations in 2D conformal field theory (stated); Moore, Seiberg (1988), Polynomial equations for rational conformal field theories (proved). -/
theorem verlinde_formula
    {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [IsFusion k C] [Fintype (SimpleClass C)]
    (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsModular k θ) (D : k) (hD : D ^ 2 = premodularDim k θ) :
    (∀ a : SimpleClass C,
      sMatrix k θ (SimpleClass.unit k C) a = ribbonScalarDim k θ a.out) ∧
    premodularDim k θ ≠ 0 ∧
    (∀ x : SimpleClass C, sMatrix k θ (SimpleClass.unit k C) x / D ≠ 0) ∧
    (∀ x : SimpleClass C,
      IsFusionCharacter k
        fun a => sMatrix k θ a x / D / (sMatrix k θ (SimpleClass.unit k C) x / D)) ∧
    Function.Injective
      (fun (x a : SimpleClass C) =>
        sMatrix k θ a x / D / (sMatrix k θ (SimpleClass.unit k C) x / D)) ∧
    ∀ a b c : SimpleClass C, (fusionCoeff k a.out b.out c.out : k) =
      ∑ x : SimpleClass C,
        sMatrix k θ a x / D * (sMatrix k θ b x / D) *
            (sMatrix k θ (SimpleClass.dual k c) x / D) /
          (sMatrix k θ (SimpleClass.unit k C) x / D) :=
  sorry

end TensorCat
