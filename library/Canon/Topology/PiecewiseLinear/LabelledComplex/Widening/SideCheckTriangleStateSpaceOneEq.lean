import Canon.Topology.PiecewiseLinear.LabelledComplex.Sanity

universe u

namespace LabelledComplexSanity

/-- The positively oriented triangle on the labels `e₁₂, e₀₂, e₀₁` of `e` has state space
`e.triangleSpace H = H(e₁₂, e₀₂, e₀₁)`, for a field `k` at any universe `u`.
Catalogue: qt-def-state-space-of-a-labelled-triangle. -/
theorem SimplexLabelling.triangleStateSpace_one_eq {k : Type u} [Field k] {I : Type*}
    (H : I → I → I → ModuleCat.{u} k) (e : SimplexLabelling 2 I) :
    triangleStateSpace H 1 (e ⟨(1, 2), by decide⟩) (e ⟨(0, 2), by decide⟩)
      (e ⟨(0, 1), by decide⟩) = e.triangleSpace H :=
  if_pos rfl

end LabelledComplexSanity
