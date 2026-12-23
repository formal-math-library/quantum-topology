import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Global frames of oriented three-manifolds

A positive frame on an oriented three-manifold is a triple of smooth vector fields which is a
positive basis at every point. It determines the Riemannian metric for which it is orthonormal, so
the operations of that metric are written in the coefficients of the frame: the Levi-Civita
connection, the divergence and the curl of a vector of coefficients, and the Hodge star.

## Main definitions

* `Canon.PositiveFrame o`, with `basis` and `coord`;
* `Canon.PositiveFrame.deriv`, `structureFunction`, `connectionCoeff`;
* `Canon.PositiveFrame.divergence`, `curl`, `hodgeTwoForm`, `hodgeOneForm`.
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Canon

/-- A two-form on a three-manifold, of no particular regularity: an alternating bilinear form on
every tangent space. Continuity, Sobolev regularity and closedness are separate properties of it.

-/
abbrev TwoForm (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    Type :=
  ∀ x : M, TangentSpace (𝓡 3) x [⋀^Fin 2]→ₗ[ℝ] ℝ

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A global frame of an oriented three-manifold: three smooth vector fields forming a positive
basis of every tangent space. It stands for the metric making it orthonormal, together with a
global oriented orthonormal frame of that metric.

-/
structure PositiveFrame (o : ManifoldOrientation (𝓡 3) M) where
  /-- The three vector fields. -/
  field : Fin 3 → ∀ x : M, TangentSpace (𝓡 3) x
  /-- The vector fields are smooth. -/
  contMDiff_field : ∀ i,
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, field i x⟩ : TangentBundle (𝓡 3) M)
  /-- The vector fields are a positive frame at every point. -/
  isPositiveFrame : ∀ x, IsPositiveFrame (o.orient x)
    fun k => field (Fin.cast finrank_euclideanSpace_fin k) x

namespace PositiveFrame

variable {o : ManifoldOrientation (𝓡 3) M} (e : PositiveFrame o)

theorem linearIndependent (x : M) : LinearIndependent ℝ fun i => e.field i x := by
  obtain ⟨f, hf, -, hpos⟩ := e.isPositiveFrame x
  have h : LinearIndependent ℝ fun k => e.field (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) k) x := by
    by_contra hd
    exact hpos.ne' (f.map_linearDependent _ hd)
  exact (linearIndependent_equiv
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)))).1 h

/-- The basis of a tangent space given by the frame. -/
def basis (x : M) : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x) :=
  basisOfLinearIndependentOfCardEqFinrank (e.linearIndependent x)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm

@[simp]
theorem basis_apply (x : M) (i : Fin 3) : e.basis x i = e.field i x := by
  unfold basis
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i

/-- The coefficients of a tangent vector in the frame. -/
def coord (x : M) : TangentSpace (𝓡 3) x ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  (e.basis x).equivFun

theorem coord_field (x : M) (i : Fin 3) : e.coord x (e.field i x) = Pi.single i 1 := by
  rw [← basis_apply, coord]
  funext j
  rw [Basis.equivFun_self, Pi.single_apply]
  exact if_congr eq_comm rfl rfl

/-- The derivative of a function along the `i`-th vector of the frame. -/
def deriv {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : M → W) (i : Fin 3) (x : M) :
    W :=
  mvfderiv (𝓡 3) f x (e.field i x)

/-- The structure functions of the frame: the `k`-th coefficient of the bracket of the `i`-th
and the `j`-th vector field. -/
def structureFunction (i j k : Fin 3) (x : M) : ℝ :=
  e.coord x (VectorField.mlieBracket (𝓡 3) (e.field i) (e.field j) x) k

/-- The Levi-Civita connection of the metric in which the frame is orthonormal:
`connectionCoeff k i j` is the inner product of `∇_{eₖ} eᵢ` with `eⱼ`, by the Koszul formula.
-/
def connectionCoeff (k i j : Fin 3) (x : M) : ℝ :=
  (e.structureFunction k i j x - e.structureFunction i j k x + e.structureFunction j k i x) / 2

/-- The divergence `∑ₖ g(∇_{eₖ} X, eₖ)` of the vector field `X` with coefficients `b` in the
metric of the frame; the codifferential of the one-form with these coefficients is its negative.

-/
def divergence (b : M → Fin 3 → ℝ) (x : M) : ℝ :=
  ∑ k, e.deriv (fun y => b y k) k x + ∑ k, ∑ j, b x j * e.connectionCoeff k j k x

/-- The coefficient on `(eᵢ, eⱼ)` of the exterior derivative of the one-form with coefficients
`a` in the coframe. -/
def oneFormDeriv (a : M → Fin 3 → ℝ) (i j : Fin 3) (x : M) : ℝ :=
  e.deriv (fun y => a y j) i x - e.deriv (fun y => a y i) j x -
    ∑ l, e.structureFunction i j l x * a x l

/-- The curl `∗da` of the one-form with coefficients `a` in the coframe, again in coefficients.

-/
def curl (a : M → Fin 3 → ℝ) (x : M) (k : Fin 3) : ℝ :=
  e.oneFormDeriv a (k + 1) (k + 2) x

/-- The Hodge star of a two-form in the metric of the frame, a one-form given by its coefficients
in the coframe: the `k`-th is the value on the two following frame vectors, in cyclic order.
-/
def hodgeTwoForm (μ : TwoForm M) (x : M) (k : Fin 3) : ℝ :=
  μ x ![e.field (k + 1) x, e.field (k + 2) x]

/-- The Hodge star of the one-form with coefficients `a` in the coframe: the two-form sending
`X, Y` to the determinant of `a`, `X` and `Y` in the frame.
-/
def hodgeOneForm (a : M → Fin 3 → ℝ) : TwoForm M := fun x =>
  ((Matrix.detRowAlternating (R := ℝ) (n := Fin 3)).curryLeft (a x)).compLinearMap
    (e.coord x).toLinearMap

end PositiveFrame

end Canon
