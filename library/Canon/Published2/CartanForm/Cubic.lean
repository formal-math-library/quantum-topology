import Canon.Geometry.Manifold.DifferentialCharacter
import Canon.Published2.GaugeTheory.PureGauge
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The Cartan three-form of a map to a group of matrices

The Cartan three-form of the general linear group is `Tr (θ ∧ θ ∧ θ) / (24 π²)` for its
Maurer–Cartan form `θ`. A smooth map `g` from a manifold to the group pulls it back to
`Tr (g⁻¹ dg)³ / (24 π²)`, the integrand of the winding number of `g` and of the Wess–Zumino term.

## Main definitions

* `Published2.CartanForm.cubicForm I g`: the three-form `Tr (g⁻¹ dg)³ / (24 π²)`.
* `Published2.CartanForm.cubicPeriod I g`: its integrals over the smooth singular chains.
-/

universe u

noncomputable section

namespace Published2.CartanForm

open GaugeTheory
open scoped Manifold Matrix.Norms.L2Operator Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The three-form `Tr (g⁻¹ dg)³ / (24 π²)` on the manifold `M` of a smooth map `g` from `M` to a
group of complex `n × n` matrices: the **pull-back of the Cartan three-form** by `g`. The wedge
products of the one-form `g⁻¹ dg` are combined with matrix multiplication.

See more: standard textbooks
See more: standard textbooks
Convention: no factorial factors in wedge products, so on `u, v, w` the value is `Tr (A u (A v A w - A w A v)) / (8 π²)` for `A = g⁻¹ dg`; where `g` is not differentiable or not invertible the form is zero. -/
def cubicForm (g : M → Matrix (Fin n) (Fin n) ℂ) (x : M) : TangentSpace I x [⋀^Fin 3]→L[ℝ] ℂ :=
  (1 / (24 * π ^ 2) : ℝ) • (LinearMap.toContinuousLinearMap
    (Matrix.traceLinearMap (Fin n) ℝ ℂ)).compContinuousAlternatingMap
      (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) (pureGauge I g)
        (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) (pureGauge I g)
          (pureGauge I g)) x)

/-- The **periods of the Cartan three-form** along a smooth map `g` from the manifold `M` to a group
of complex matrices: the homomorphism that sends a smooth singular three-chain `c` of `M` to the
complex number `(1 / (24 π²)) ∫_c Tr (g⁻¹ dg)³`. On a fundamental cycle of a closed oriented
three-manifold it is the **winding number** of `g`.

See more: standard textbooks
Convention: on every smooth singular three-chain, the source's being the whole of a closed oriented three-manifold; the real and the imaginary part are integrated apart, and for unitary matrices the value is real. -/
def cubicPeriod (g : M → Matrix (Fin n) (Fin n) ℂ) : (Manifold.SmoothSimplex I M 3 →₀ ℤ) →+ ℂ where
  toFun c :=
    ⟨Manifold.chainIntegral I
        (fun x => Complex.reCLM.compContinuousAlternatingMap (cubicForm I g x)) c,
      Manifold.chainIntegral I
        (fun x => Complex.imCLM.compContinuousAlternatingMap (cubicForm I g x)) c⟩
  map_zero' := by rw [map_zero, map_zero]; rfl
  map_add' c d := by rw [map_add, map_add]; rfl

end Published2.CartanForm
