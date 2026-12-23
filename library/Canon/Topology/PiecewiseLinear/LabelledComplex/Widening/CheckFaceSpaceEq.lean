import Canon.Topology.PiecewiseLinear.LabelledComplex

universe u

/-- For a field `k` at any universe `u`, a family `H(a, b, c)` of `k`-modules in that universe and
a labelling `e` of the edges of the standard tetrahedron (`e_ij` the label of the edge on the
vertices `i < j`), the spaces `H(∂₀A), …, H(∂₃A)` of the faces omitting the vertices `0, …, 3`
are `H(e₂₃,e₁₃,e₁₂)`, `H(e₂₃,e₀₃,e₀₂)`, `H(e₁₃,e₀₃,e₀₁)`, `H(e₁₂,e₀₂,e₀₁)`: the factors of the
printed displays of the partition functions.
See more: Barrett–Westbury, Invariants of piecewise-linear 3-manifolds, Definition 1.5.
Catalogue: qt-def-partition-function-of-a-labelled-tetrahedron. -/
theorem SimplexLabelling.faceSpace_eq {k : Type u} [Field k] {I : Type*}
    {H : I → I → I → ModuleCat.{u} k} (e : SimplexLabelling 3 I) :
    e.faceSpace H 0 = H (e ⟨(2, 3), of_decide_eq_true rfl⟩) (e ⟨(1, 3), of_decide_eq_true rfl⟩)
        (e ⟨(1, 2), of_decide_eq_true rfl⟩) ∧
      e.faceSpace H 1 = H (e ⟨(2, 3), of_decide_eq_true rfl⟩)
        (e ⟨(0, 3), of_decide_eq_true rfl⟩) (e ⟨(0, 2), of_decide_eq_true rfl⟩) ∧
      e.faceSpace H 2 = H (e ⟨(1, 3), of_decide_eq_true rfl⟩)
        (e ⟨(0, 3), of_decide_eq_true rfl⟩) (e ⟨(0, 1), of_decide_eq_true rfl⟩) ∧
      e.faceSpace H 3 = H (e ⟨(1, 2), of_decide_eq_true rfl⟩)
        (e ⟨(0, 2), of_decide_eq_true rfl⟩) (e ⟨(0, 1), of_decide_eq_true rfl⟩) :=
  ⟨rfl, rfl, rfl, rfl⟩
