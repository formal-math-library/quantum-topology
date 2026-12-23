import Canon.Topology.PiecewiseLinear.LabelledComplex
import Mathlib.LinearAlgebra.Dimension.Constructions

universe u

variable {k : Type u} [Field k] {I : Type*} (H : I → I → I → ModuleCat.{u} k)

/-- The state space of the positively oriented triangle on the labels `e₁₂, e₀₂, e₀₁` of `e`
(`∂₀T ↦ e₁₂`, `∂₁T ↦ e₀₂`, `∂₂T ↦ e₀₁`) is the space `e.triangleSpace H = H(e₁₂, e₀₂, e₀₁)`.
This is the property promised in the definition of `SimplexLabelling.triangleSpace`.
See more: Barrett–Westbury, Invariants of piecewise-linear 3-manifolds, Definition 1.4.
Catalogue: qt-def-state-space-of-a-labelled-triangle. -/
theorem SimplexLabelling.triangleStateSpace_one_eq (e : SimplexLabelling 2 I) :
    triangleStateSpace H 1 (e ⟨(1, 2), by decide⟩) (e ⟨(0, 2), by decide⟩)
      (e ⟨(0, 1), by decide⟩) = e.triangleSpace H :=
  if_pos rfl

/-- An instance of `SimplexLabelling.triangleStateSpace_one_eq`: with `H(a, b, c) = ℚ^a` and the
labels `e_ij = 10 i + j`, the positively oriented triangle on `e₁₂ = 12, e₀₂ = 2, e₀₁ = 1` has
state space `ℚ^12`, of dimension `12` (the first label, not another label's;
the dual has the same dimension, so this example does not test ε).
Catalogue: qt-def-state-space-of-a-labelled-triangle. -/
theorem SimplexLabelling.finrank_triangleStateSpace_one_example :
    Module.finrank ℚ (triangleStateSpace (fun a _ _ : ℕ => ModuleCat.of ℚ (Fin a → ℚ)) 1
      12 2 1) = 12 :=
  (congrArg (fun V : ModuleCat.{0} ℚ => Module.finrank ℚ V)
    (SimplexLabelling.triangleStateSpace_one_eq (fun a _ _ : ℕ => ModuleCat.of ℚ (Fin a → ℚ))
      (fun p : {p : Fin 3 × Fin 3 // p.1 < p.2} => 10 * p.1.1.val + p.1.2.val))).trans
    (Module.finrank_fin_fun ℚ)
