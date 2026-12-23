import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Instances.Matrix

/-!
# Marks with a given value on a tangent vector

A mark at a point of a family of curves is a covector of the ambient space, read on the tangent
vector by the dot product.  When the tangent vector moves and the value on it is prescribed, the
mark changes along the tangent vector alone, so as to take the given value there.

## Main definitions

* `TangleGeneral.FramedFunctions.writeMark`: the mark with a given value on a vector.

## Main results

* `TangleGeneral.FramedFunctions.writeMark_dotProduct`: its value on the vector is the given one.
* `TangleGeneral.FramedFunctions.writeMark_dotProduct_self`: a mark with its own value is kept.
* `TangleGeneral.FramedFunctions.continuous_writeMark`: continuous where the vector does not
  vanish.
-/

open Matrix

noncomputable section

namespace TangleGeneral.FramedFunctions

variable {ι : Type*} [Fintype ι] {w v : ι → ℝ} {l : ℝ}

/-- The mark `w` changed along `v` so that its value on `v` is `l`. -/
def writeMark (w v : ι → ℝ) (l : ℝ) : ι → ℝ :=
  w + ((l - w ⬝ᵥ v) / (v ⬝ᵥ v)) • v

/-- The changed mark has the given value on the vector. -/
theorem writeMark_dotProduct (hv : v ≠ 0) : writeMark w v l ⬝ᵥ v = l := by
  have h : v ⬝ᵥ v ≠ 0 := fun h ↦ hv (dotProduct_self_eq_zero.1 h)
  rw [writeMark, add_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ h,
    add_sub_cancel]

/-- A mark with its own value on the vector is kept. -/
theorem writeMark_dotProduct_self (w v : ι → ℝ) : writeMark w v (w ⬝ᵥ v) = w := by
  simp [writeMark]

/-- The changed mark is continuous in the mark, the vector and the value, where the vector does
not vanish. -/
theorem continuous_writeMark {X : Type*} [TopologicalSpace X] {w v : X → ι → ℝ}
    {l : X → ℝ} (hw : Continuous w) (hv : Continuous v) (hl : Continuous l)
    (h : ∀ x, v x ≠ 0) :
    Continuous fun x ↦ writeMark (w x) (v x) (l x) :=
  hw.add (((hl.sub (hw.dotProduct hv)).div (hv.dotProduct hv)
    fun x hx ↦ h x (dotProduct_self_eq_zero.1 hx)).smul hv)

end TangleGeneral.FramedFunctions
