/-
The total quantum dimension of a pre-modular category over the complex numbers.
-/
import Canon.TensorCat.Modular
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Sqrt

/-!
# The total quantum dimension

The anyons of a topological phase form a pre-modular category over `ℂ`, the simple objects being
the superselection sectors. Its total quantum dimension is the positive square root of the sum of
the squared quantum dimensions, the number whose logarithm is the topological entanglement
entropy.

* `TensorCat.totalQuantumDimension θ`: the number `√(∑ d_a²)`, a real.
-/

universe v u

namespace TensorCat

open CategoryTheory

/-- The total quantum dimension of a pre-modular category over `ℂ` with twist `θ`: the non-negative
square root of its dimension `∑ d_a²`, summed over the classes of simple objects.

See more: kitaev-preskill-topological-entanglement-entropy p.2
Convention: the root is taken of the real part of the dimension, which for a pre-modular category is the dimension itself, a real number at least `1`; for a `θ` that does not make the category pre-modular the value is `0`. -/
noncomputable def totalQuantumDimension {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    (θ : 𝟭 C ≅ 𝟭 C) : ℝ :=
  Real.sqrt (premodularDim ℂ θ).re

end TensorCat
