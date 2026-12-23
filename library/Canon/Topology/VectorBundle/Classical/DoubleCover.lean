import Canon.Topology.VectorBundle.Classical.Defs
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

open Bundle Finsupp

noncomputable section

namespace Bundle

variable {X B : Type*} (p : X → B)

/-- The relations of the fibre of the line bundle of a double cover over `b`: the real subspace
of the free real vector space on the fibre `p⁻¹(b)` spanned by `[x] + [x']` for every pair of
distinct points `x ≠ x'` of `p⁻¹(b)`. Quotienting by it identifies `t • [x]` with `-t • [x']`,
i.e. `(x, t)` with `(x', -t)`.
Original citation: Milnor, Stasheff, Characteristic Classes, §12.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297.
Catalogue: ht-con-line-bundle-associated-to-a-double-covering. -/
def doubleCoverRelations (b : B) : Submodule ℝ (p ⁻¹' {b} →₀ ℝ) :=
  Submodule.span ℝ {v | ∃ x y : p ⁻¹' {b}, x ≠ y ∧ v = single x 1 + single y 1}

/-- The fibre over `b` of the line bundle `ξ` of a 2-fold covering `p : X → B`: the free real
vector space on `p⁻¹(b)` modulo `[x] + [x'] = 0` for `x ≠ x'` over `b`. The class of `(x, t)`
in `(X × ℝ)/((x, t) ~ (x', -t))` is `t • [x]`; for a fibre `{x, x'}` of two points this is a
real line, spanned by `[x] = -[x']`. Defined for every map `p`.
Original citation: Milnor, Stasheff, Characteristic Classes, §12.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297.
Catalogue: ht-con-line-bundle-associated-to-a-double-covering. -/
def DoubleCoverLine (b : B) : Type _ :=
  (p ⁻¹' {b} →₀ ℝ) ⧸ doubleCoverRelations p b

/-- The fibres of the line bundle of a double cover are abelian groups, as quotients of the free
real vector space on `p⁻¹(b)`.
Original citation: Milnor, Stasheff, Characteristic Classes, §12.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297.
Catalogue: ht-con-line-bundle-associated-to-a-double-covering. -/
instance (b : B) : AddCommGroup (DoubleCoverLine p b) := by
  delta DoubleCoverLine; infer_instance

/-- The fibres of the line bundle of a double cover are real vector spaces, as quotients of the
free real vector space on `p⁻¹(b)`.
Original citation: Milnor, Stasheff, Characteristic Classes, §12.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297.
Catalogue: ht-con-line-bundle-associated-to-a-double-covering. -/
instance (b : B) : Module ℝ (DoubleCoverLine p b) := by
  delta DoubleCoverLine; infer_instance

/-- The class map `X × ℝ → E` of the line bundle of a double cover: `(x, t)` goes to the vector
`t • [x]` in the fibre over `p x`. It identifies `(x, t)` with `(x', -t)` for the other point
`x'` over `p x`, and the total space `E` carries the quotient topology along it.
Original citation: Milnor, Stasheff, Characteristic Classes, §12.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297.
Catalogue: ht-con-line-bundle-associated-to-a-double-covering. -/
def DoubleCoverLine.mk (x : X × ℝ) : TotalSpace ℝ (DoubleCoverLine p) :=
  ⟨p x.1, Submodule.Quotient.mk (single ⟨x.1, rfl⟩ x.2)⟩

/-- The class map `Bundle.DoubleCoverLine.mk` lies over `p`: the class of `(x, t)` is in the
fibre over `p x`.
Original citation: Milnor, Stasheff, Characteristic Classes, §12.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297.
Catalogue: ht-con-line-bundle-associated-to-a-double-covering. -/
@[simp]
theorem DoubleCoverLine.proj_mk (x : X × ℝ) : (DoubleCoverLine.mk p x).proj = p x.1 :=
  rfl

variable [TopologicalSpace X]

/-- The topology on the total space of the line bundle `DoubleCoverLine p` of a double cover:
the quotient topology, coinduced from `X × ℝ` by the class map `Bundle.DoubleCoverLine.mk`.
No topology on `B` enters; the projection `E → B` is continuous when `p` is.
Original citation: Milnor, Stasheff, Characteristic Classes, §12.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297.
Catalogue: ht-con-line-bundle-associated-to-a-double-covering. -/
instance DoubleCoverLine.instTopologicalSpaceTotalSpace :
    TopologicalSpace (TotalSpace ℝ (DoubleCoverLine p)) :=
  TopologicalSpace.coinduced (DoubleCoverLine.mk p) inferInstance

end Bundle

end
