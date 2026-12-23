/-
The weight system of Rozansky and Witten, built from the Atiyah class.
-/
import Canon.Jacobi.Truncation
import Canon.Manifold.AtiyahClass
import Canon.Manifold.HolomorphicSymplecticForm
import Mathlib.Algebra.DirectSum.Module
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Rozansky–Witten weight system

Let `X` be a complex manifold with a nondegenerate holomorphic 2-form `σ`.
Lowering the vector index of the Atiyah class of the tangent bundle with `σ` gives a class `Θ` in
`H^{0,1}(X, (T*)^{⊗3})`.  A closed trivalent diagram with `2k` vertices has then a form of type
`(0, 2k)`: a representative of `Θ` at every vertex, wedged together and contracted along the edges
with the bivector `σ⁻¹`.

## Main definitions

* `RozanskyWitten.IsThetaRepresentative σ Φ`: `Φ` is a Dolbeault representative of `Θ`.
* `RozanskyWitten.Choices D`: the orderings used to write the form of a diagram.
* `RozanskyWitten.weightForm σ Φ D c`: the form of a diagram.
* `RozanskyWitten.IsWeightSystem σ W`: the linear map `W` is the weight system.
-/

open scoped Manifold ContDiff DirectSum

set_option maxSynthPendingDepth 3

noncomputable section

namespace RozanskyWitten

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

/-- A 2-form as a bilinear form: `(u, v) ↦ s (u, v)`. -/
def pairing (s : E [⋀^Fin 2]→L[ℂ] ℂ) : E →L[ℂ] E →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => LinearMap.toContinuousLinearMap
        { toFun := fun v => s ![u, v]
          map_add' := fun x y => by
            have e : ∀ z : E, Function.update ![u, (0 : E)] 1 z = ![u, z] := fun z => by
              funext i; fin_cases i <;> simp
            have h := s.map_update_add ![u, 0] 1 x y
            rwa [e, e, e] at h
          map_smul' := fun c x => by
            have e : ∀ z : E, Function.update ![u, (0 : E)] 1 z = ![u, z] := fun z => by
              funext i; fin_cases i <;> simp
            have h := s.map_update_smul ![u, 0] 1 c x
            rwa [e, e] at h }
      map_add' := fun x y => by
        ext v
        have e : ∀ z : E, Function.update ![(0 : E), v] 0 z = ![z, v] := fun z => by
          funext i; fin_cases i <;> simp
        have h := s.map_update_add ![0, v] 0 x y
        rwa [e, e, e] at h
      map_smul' := fun c x => by
        ext v
        have e : ∀ z : E, Function.update ![(0 : E), v] 0 z = ![z, v] := fun z => by
          funext i; fin_cases i <;> simp
        have h := s.map_update_smul ![0, v] 0 c x
        rwa [e, e] at h }

@[simp]
theorem pairing_apply (s : E [⋀^Fin 2]→L[ℂ] ℂ) (u v : E) : pairing s u v = s ![u, v] := rfl

/-- Lowering the vector index with a 2-form `s`: a bilinear map `R` with values in vectors goes to
the tensor `(u, v, w) ↦ s (u, R v w)`. -/
def lowerIndex (s : E [⋀^Fin 2]→L[ℂ] ℂ) :
    (E →L[ℂ] E →L[ℂ] E) →L[ℂ] CovariantTensor E 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun R =>
        { toFun := fun a => pairing s (a 0) (R (a 1) (a 2))
          map_update_add' := by
            intro inst a i x y
            obtain rfl : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
            fin_cases i <;> simp [-pairing_apply]
          map_update_smul' := by
            intro inst a i c x
            obtain rfl : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
            fin_cases i <;> simp [-pairing_apply]
          cont := by fun_prop }
      map_add' := fun R R' => by
        ext a
        exact map_add (pairing s (a 0)) (R (a 1) (a 2)) (R' (a 1) (a 2))
      map_smul' := fun c R => by
        ext a
        exact map_smul (pairing s (a 0)) c (R (a 1) (a 2)) }

@[simp]
theorem lowerIndex_apply (s : E [⋀^Fin 2]→L[ℂ] ℂ) (R : E →L[ℂ] E →L[ℂ] E) (a : Fin 3 → E) :
    lowerIndex s R a = s ![a 0, R (a 1) (a 2)] := rfl

/-- The form `x ↦ ((0,1)-vector u ↦ ((u', v, w) ↦ σ (u', R_u (v, w))))`, for `R` the (1,1)-part
of the curvature of the connection `Γ`. -/
def thetaForm (σ : (x : X) → TangentSpace 𝓘(ℂ, E) x [⋀^Fin 2]→L[ℂ] ℂ)
    (Γ : X → E →L[ℂ] E →L[ℂ] E) :
    (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] CovariantTensor E 3 := fun x =>
  show E [⋀^Fin 1]→L[ℝ] CovariantTensor E 3 from
    ((lowerIndex (show E [⋀^Fin 2]→L[ℂ] ℂ from σ x)).restrictScalars
      ℝ).compContinuousAlternatingMap
        (show E [⋀^Fin 1]→L[ℝ] (E →L[ℂ] E →L[ℂ] E) from atiyahForm Γ x)

/-- The form `Φ` is a Dolbeault representative of the class `Θ ∈ H^{0,1}(X, (T*)^{⊗3})`,
`Θ (u, v, w) = σ (u, α (v, w))`, obtained from the Atiyah class `α` of the tangent bundle: `Φ` is
a smooth form of type `(0, 1)`, killed by `∂̄`, and for some smooth connection whose part of type
`(0, 1)` is `∂̄` it differs from the lowered (1,1)-part of the curvature by `∂̄` of a smooth
tensor field.

See more: kapranov-rozansky-witten-invariants p.28
Convention: the index lowered is the vector index, put first; the antiholomorphic direction is the argument of the form; no symmetry of the tensors is asked; `σ` is a parameter, meant nondegenerate and holomorphic as in the source: that hypothesis is carried by the statements, not by this predicate. -/
def IsThetaRepresentative (σ : (x : X) → TangentSpace 𝓘(ℂ, E) x [⋀^Fin 2]→L[ℂ] ℂ)
    (Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] CovariantTensor E 3) : Prop :=
  (∃ hΦ : IsSmoothTensorForm Φ, tensorDolbeault Φ hΦ = 0) ∧
  ∃ (Γ : X → E →L[ℂ] E →L[ℂ] E)
    (ψ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] CovariantTensor E 3),
    IsConnectionOneZero Γ ∧ ∃ hψ : IsSmoothTensorForm ψ,
      Φ = thetaForm σ Γ + tensorDolbeault ψ hψ

/-- The choices made to write the form of a closed trivalent diagram with `2 k` vertices: the
order of the vertices, the half-edge with which the cyclic order at each of them starts to be
listed, and the list of the edges with the two half-edges of each in an order. -/
structure Choices {k : ℕ} (D : Jacobi.Diagram (Fin (2 * k)) Empty) where
  /-- The `i`-th vertex. -/
  vertex : Equiv.Perm (Fin (2 * k))
  /-- The slot in which the list of the half-edges at each vertex starts. -/
  start : Fin (2 * k) → Fin 3
  /-- The two half-edges of each edge. -/
  edge : Fin (3 * k) × Fin 2 ≃ Fin (2 * k) × Fin 3
  /-- The two half-edges listed for an edge are the two halves of one edge. -/
  pair_edge : ∀ j, D.pair (Sum.inl (edge (j, 0))) = Sum.inl (edge (j, 1))

namespace Choices

variable {k : ℕ} {D : Jacobi.Diagram (Fin (2 * k)) Empty} (c : Choices D)

/-- The `s`-th of the three half-edges listed at the `i`-th vertex: they follow each other in the
cyclic order of the vertex. -/
def vertexSlot : Fin (2 * k) × Fin 3 ≃ Fin (2 * k) × Fin 3 where
  toFun p := (c.vertex p.1, p.2 + c.start (c.vertex p.1))
  invFun p := (c.vertex.symm p.1, p.2 - c.start p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- The permutation `σ` of the half-edges that sends the list by vertices `h₁, …, h_{6k}` to the
list by edges `x₁, y₁, …, x_{3k}, y_{3k}`. -/
def shuffle : Equiv.Perm (Fin (2 * k) × Fin 3) :=
  c.vertexSlot.symm.trans <| finProdFinEquiv.trans <|
    (finCongr (by omega : 2 * k * 3 = 3 * k * 2)).trans <| finProdFinEquiv.symm.trans c.edge

end Choices

section Euclidean

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℂ (Fin m)) Y]
  [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) ω Y]

/-- The matrix `π` of the bivector `σ⁻¹` at `x` in the chart at `x`, whose induced map
`ξ ↦ π (ξ, ·)` from covectors to vectors inverts `v ↦ σ (v, ·)`: the inverse of the matrix of the
values of `σ x` on the standard basis.  It is meant for nondegenerate `σ`. -/
def poissonBivector
    (σ : (x : Y) → TangentSpace 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) x [⋀^Fin 2]→L[ℂ] ℂ) (x : Y) :
    Matrix (Fin m) (Fin m) ℂ :=
  (Matrix.of fun a b =>
    (show EuclideanSpace ℂ (Fin m) [⋀^Fin 2]→L[ℂ] ℂ from σ x)
      ![EuclideanSpace.single a (1 : ℂ), EuclideanSpace.single b (1 : ℂ)])⁻¹

/-- The form of type `(0, 2k)` of the closed trivalent diagram `D` with `2 k` vertices, for the
tensor valued one-form `Φ` and the choices `c`: the sign of `c.shuffle` times the full contraction
of `Φ ∧ ⋯ ∧ Φ`, the three slots of the `i`-th factor at the three half-edges listed at the `i`-th
vertex, and on each edge the slot of its first half-edge fed into the first argument of `σ⁻¹` and
that of its second one into the second.

See more: kapranov-rozansky-witten-invariants p.28
Convention: the wedge of `2k` one-forms is the signed sum over the orders of the arguments, without factorial factors; the contraction is the sum over labellings of the half-edges by the standard basis in the chart at the point; meant for `m` the dimension of `X` and nondegenerate `σ`. -/
def weightForm
    (σ : (x : Y) → TangentSpace 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) x [⋀^Fin 2]→L[ℂ] ℂ)
    (Φ : (x : Y) → TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) x [⋀^Fin 1]→L[ℝ]
      CovariantTensor (EuclideanSpace ℂ (Fin m)) 3)
    {k : ℕ} (D : Jacobi.Diagram (Fin (2 * k)) Empty) (c : Choices D) :
    (x : Y) → TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) x [⋀^Fin (2 * k)]→L[ℝ] ℂ := fun x =>
  show EuclideanSpace ℂ (Fin m) [⋀^Fin (2 * k)]→L[ℝ] ℂ from
    let φ : EuclideanSpace ℂ (Fin m) →L[ℝ] CovariantTensor (EuclideanSpace ℂ (Fin m)) 3 :=
      (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℂ (Fin m))
        (CovariantTensor (EuclideanSpace ℂ (Fin m)) 3) (0 : Fin 1)).symm
        (show EuclideanSpace ℂ (Fin m) [⋀^Fin 1]→L[ℝ]
          CovariantTensor (EuclideanSpace ℂ (Fin m)) 3 from Φ x)
    ((Equiv.Perm.sign c.shuffle : ℤ) : ℂ) • ContinuousMultilinearMap.alternatization
      (∑ l : Fin (2 * k) × Fin 3 → Fin m,
        (∏ j : Fin (3 * k), poissonBivector σ x (l (c.edge (j, 0))) (l (c.edge (j, 1)))) •
          (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin (2 * k)) ℂ).compContinuousLinearMap
            fun i => ((ContinuousMultilinearMap.apply ℂ
                (fun _ : Fin 3 => EuclideanSpace ℂ (Fin m)) ℂ
                fun s => EuclideanSpace.single (l (c.vertexSlot (i, s))) (1 : ℂ)).restrictScalars
                  ℝ).comp φ)

/-- The linear map `W` from closed trivalent diagrams modulo AS and IHX to `⊕_k H^{0,2k}(X)` is
the weight system of Rozansky and Witten of `(X, σ)`: for every diagram with `2 k` vertices, every
representative `Φ` of `Θ` and every choice of orderings, the form of the diagram represents the
component of degree `k` of its value, and the other components are zero.

See more: kapranov-rozansky-witten-invariants p.28
Convention: a predicate, as that such a map exists is a theorem; coefficients complex; degree `k` means `2 k` vertices, with value in `H^{0,2k}`. `σ` is a parameter, meant nondegenerate and holomorphic as in the source, a hypothesis the statements carry; for any other `σ` the condition is formal and is not the source's notion. -/
def IsWeightSystem
    (σ : (x : Y) → TangentSpace 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) x [⋀^Fin 2]→L[ℂ] ℂ)
    (W : Jacobi.Space ℂ Empty →ₗ[ℂ]
      ⨁ k : ℕ, DolbeaultCohomology (EuclideanSpace ℂ (Fin m)) Y (2 * k)) : Prop :=
  ∀ (k : ℕ) (D : Jacobi.Diagram (Fin (2 * k)) Empty)
    (Φ : (x : Y) → TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) x [⋀^Fin 1]→L[ℝ]
      CovariantTensor (EuclideanSpace ℂ (Fin m)) 3)
    (c : Choices D),
    IsThetaRepresentative σ Φ →
      ∃ a : DolbeaultCohomology (EuclideanSpace ℂ (Fin m)) Y (2 * k),
        DolbeaultCohomology.IsClassOf (weightForm σ Φ D c) a ∧
          W (Jacobi.Space.of ℂ (2 * k) D) = DirectSum.lof ℂ ℕ _ k a

end Euclidean

end RozanskyWitten

end
