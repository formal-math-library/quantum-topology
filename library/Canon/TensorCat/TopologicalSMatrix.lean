import Canon.TensorCat.Modular
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The topological S-matrix of an anyon model

In an anyon model, a braided fusion category over the complex numbers with a ribbon structure
and finitely many labels, the topological S-matrix has the entries
`s_{a b} = D⁻¹ Tr(c_{b^*, a} ∘ c_{a, b^*})`: the value of the link of two unknotted circles
labelled by `a` and `b`, divided by the total quantum dimension `D = √(∑ d_c ^ 2)`.  With this
factor the matrix of a modular category is unitary.

## Main definitions

* `TensorCat.topologicalSMatrix θ`: the matrix `(s_{a b})`, indexed by
  `TensorCat.SimpleClass C`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The topological S-matrix of an anyon model, a braided fusion category over `ℂ` with a ribbon
structure `θ` and finitely many classes of simple objects, its labels: the square matrix indexed
by these classes whose entry at `a` and `b` is `s_{a b} = D⁻¹ Tr(c_{b^*, a} ∘ c_{a, b^*})`, the
trace with respect to `θ` of the double braiding on `a ⊗ b^*`, read as a complex number, divided
by the total quantum dimension `D = √(∑ d_c ^ 2)`; here `d_c` is the dimension of the class `c`
and the sum is over all classes.  The entry is computed on the chosen representatives of the two
classes, with the right dual of the representative of `b`.

Convention: `D` is the non-negative real square root of the real part of `∑ d_c ^ 2`, a positive real number in the source's setting. The source's hypotheses, fusion and `θ` a ribbon structure, are dropped; an entry is `0` when `D = 0` or the trace is no unique scalar multiple of the identity of the unit.

See more: kitaev-anyons p.84; kitaev-anyons p.84 -/
noncomputable def topologicalSMatrix {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Fintype (SimpleClass C)]
    (θ : 𝟭 C ≅ 𝟭 C) : Matrix (SimpleClass C) (SimpleClass C) ℂ :=
  fun a b =>
    ((Real.sqrt (∑ c : SimpleClass C, ribbonScalarDim ℂ θ c.out ^ 2).re : ℝ) : ℂ)⁻¹ *
      endScalar ℂ (ribbonTrace θ ((β_ a.out (b.outᘁ : C)).hom ≫ (β_ (b.outᘁ : C) a.out).hom))

end TensorCat
