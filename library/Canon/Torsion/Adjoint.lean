/-
The adjoint Reidemeister torsion with respect to curves on torus boundary components.
-/
import Canon.Torsion.Basic
import Canon.Triangulation.Torsion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# The adjoint torsion in Porti's normalisation

A representation into `PSL(2, ℂ)` acts on the Lie algebra `sl(2, ℂ)` by conjugation.  For a
manifold with torus boundary whose twisted homology has rank one per component in degrees one
and two, a curve `μ` on each component and a vector `P` fixed by its peripheral group give
homology bases `μ ⊗ P` and `[∂] ⊗ P`; the torsion of the twisted complex in these bases is
Porti's torsion.

## Main definitions

* `Hyperbolic.adjointPSL`: the adjoint representation of `PSL(2, ℂ)` in coordinates.
* `TriangulationB.IsAdjointTorsion`: the torsion with respect to curves on boundary components.
-/

noncomputable section

open Matrix
open scoped MatrixGroups unitInterval

namespace Hyperbolic

/-- Conjugation by `g` on traceless matrices, in the coordinates `(a, b, c)` of
`!![b, a; c, -b]`. -/
def adjointMatrixHom : SL(2, ℂ) →* Matrix (Fin 3) (Fin 3) ℂ where
  toFun g :=
    !![g 0 0 ^ 2, -2 * g 0 0 * g 0 1, -g 0 1 ^ 2;
      -(g 0 0 * g 1 0), g 0 0 * g 1 1 + g 0 1 * g 1 0, g 0 1 * g 1 1;
      -g 1 0 ^ 2, 2 * g 1 0 * g 1 1, g 1 1 ^ 2]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' g h := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] <;> ring

/-- The adjoint representation of `PSL(2, ℂ)` on `sl(2, ℂ)`, in the coordinates `(a, b, c)` of
`!![b, a; c, -b]`. -/
def adjointPSL :
    Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ →* Matrix.GeneralLinearGroup (Fin 3) ℂ :=
  QuotientGroup.lift (Subgroup.center SL(2, ℂ)) adjointMatrixHom.toHomUnits fun g hg => by
    obtain ⟨r, hr, hg⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hg
    have h : ∀ i j, g i j = if i = j then r else 0 := fun i j => by
      rw [← hg]
      simp [Matrix.diagonal_apply]
    rw [Fintype.card_fin] at hr
    refine Units.ext ?_
    ext i j
    rcases sq_eq_one_iff.1 hr with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
      simp [adjointMatrixHom, h]

end Hyperbolic

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {x₀ : X}

/-- The closed simplex on the vertices `s`, as a subset of the triangulated space. -/
def carrier (s : Finset (Fin T.numVertices)) : Set X :=
  T.toHomeomorph '' {p | (p : Fin T.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace s}

/-- The loop `c` runs through the vertices `v 0, …, v m, v 0` of a closed edge path in `A` at
equal intervals of time, and between consecutive ones in their common edge. -/
def IsEdgeLoop (A : Set X) {m : ℕ} (v : Fin (m + 1) → Fin T.numVertices) (c : C(Circle, X)) :
    Prop :=
  ∀ k : Fin (m + 1), {v k, v (k + 1)} ∈ T.faces ∧ T.carrier {v k, v (k + 1)} ⊆ A ∧
    c (Circle.exp (2 * Real.pi * ((k : ℝ) / (m + 1)))) = T.vertex (v k) ∧
    ∀ s : I, c (Circle.exp (2 * Real.pi * (((k : ℝ) + s) / (m + 1)))) ∈
      T.carrier {v k, v (k + 1)}

open Classical in
/-- The twisted chain `c ⊗ P` of a closed edge path, `P` being the vector `u x` at each vertex
`x`. -/
def edgeLoopChain {m : ℕ} (v : Fin (m + 1) → Fin T.numVertices)
    (u : Fin T.numVertices → Fin 3 → ℂ) : T.Simplex 1 × Fin 3 → ℂ :=
  fun q => ∑ k, if q.1.1 = {v k, v (k + 1)} then
    (if v k < v (k + 1) then 1 else -1) * u (q.1.vertex 0) q.2 else 0

/-- The signs `ε` are `1` or `-1` on the triangles in `A` and `0` on the others. -/
def IsTriangleSigning (A : Set X) (ε : T.Simplex 2 → ℤ) : Prop :=
  ∀ s, (T.carrier s.1 ⊆ A → ε s = 1 ∨ ε s = -1) ∧ (¬T.carrier s.1 ⊆ A → ε s = 0)

/-- The scalar `τ` is an **adjoint Reidemeister torsion in Porti's normalisation** of `X` twisted
by `Ad ∘ ρ` on `sl(2, ℂ)`, with respect to the closed curves `μ i` on the surfaces `A i`: for a
finite triangulation in which each `A i` is a subcomplex, with parallel sections `u i` of nowhere
vanishing vectors `P_i` over the `A i`, the twisted homology vanishes outside degrees one and two,
has the bases `μ i ⊗ P_i` and `[A i] ⊗ P_i` there, and `τ` is the torsion in these bases.
Here `[A i] ⊗ P_i` is the sum of the triangles in `A i`, tensored with `P_i`, with signs that
make it a cycle.

See more: dimofte-garoufalidis-quantum-content-gluing p.5
Convention: torsion as in `Torsion.torsion` (exponents `(-1)^(i+1)`: longer curves in degree one multiply `τ`; so defined up to sign); `μ i` enters by a freely homotopic edge loop in `A i`; coefficients as `TriangulationB.twistedBoundary`; any triangulation, lifts, orders; meant for the boundary tori `A i`. -/
def IsAdjointTorsion
    (ρ : FundamentalGroup X x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) {n : ℕ}
    (A : Fin n → Set X) (μ : Fin n → C(Circle, X)) (τ : ℂ) : Prop :=
  ∃ (T : TriangulationB X) (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (N : ℕ → ℕ)
    (e : ∀ k, T.Simplex k × Fin 3 ≃ Fin (N k))
    (h : ∀ k, Module.Basis (Fin (if k = 1 ∨ k = 2 then n else 0)) ℂ
      ((T.twistedChainComplex (Hyperbolic.adjointPSL.comp ρ) γ).homology k))
    (u : Fin n → Fin T.numVertices → Fin 3 → ℂ) (m : Fin n → ℕ)
    (v : ∀ i, Fin (m i + 1) → Fin T.numVertices) (c : Fin n → C(Circle, X))
    (ε : Fin n → T.Simplex 2 → ℤ)
    (z₁ : Fin n → (T.twistedChainComplex (Hyperbolic.adjointPSL.comp ρ) γ).cycles 1)
    (z₂ : Fin n → (T.twistedChainComplex (Hyperbolic.adjointPSL.comp ρ) γ).cycles 2),
    (∀ i, ∀ x ∈ A i, ∃ s ∈ T.faces, T.carrier s ⊆ A i ∧ x ∈ T.carrier s) ∧
    (∀ i x, T.vertex x ∈ A i → u i x ≠ 0) ∧
    (∀ i x y, {x, y} ∈ T.faces → T.carrier {x, y} ⊆ A i →
      ((Hyperbolic.adjointPSL (ρ (T.edgeLoop γ x y)) : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ u i x =
        u i y) ∧
    (∀ i, T.IsEdgeLoop (A i) (v i) (c i) ∧
      (c i).HomotopicWith (μ i) (fun l => ∀ θ, l θ ∈ A i) ∧
      T.IsTriangleSigning (A i) (ε i)) ∧
    (∀ i,
      ((T.twistedChainComplex (Hyperbolic.adjointPSL.comp ρ) γ).iCycles 1).hom (z₁ i) =
          T.edgeLoopChain (v i) (u i) ∧
        ((T.twistedChainComplex (Hyperbolic.adjointPSL.comp ρ) γ).homologyπ 1).hom (z₁ i) =
          h 1 (Fin.cast (by simp) i) ∧
      ((T.twistedChainComplex (Hyperbolic.adjointPSL.comp ρ) γ).iCycles 2).hom (z₂ i) =
          (fun q => (ε i q.1 : ℂ) * u i (q.1.vertex 0) q.2) ∧
        ((T.twistedChainComplex (Hyperbolic.adjointPSL.comp ρ) γ).homologyπ 2).hom (z₂ i) =
          h 2 (Fin.cast (by simp) i)) ∧
    τ = Torsion.torsion (T.twistedChainComplex (Hyperbolic.adjointPSL.comp ρ) γ)
      (T.twistedBasis (Hyperbolic.adjointPSL.comp ρ) γ e) h

end TriangulationB

end
