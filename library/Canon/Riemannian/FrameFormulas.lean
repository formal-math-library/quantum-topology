/-
Frame formulas for the Levi-Civita coefficients, the curl and the divergence on an oriented
Riemannian 3-manifold with a global positively oriented orthonormal frame.
-/
import Canon.Manifold.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Frame formulas for curl, divergence and Levi-Civita coefficients

Let `M` be a smooth 3-manifold with a Riemannian metric `g` and an orientation `o`, and let
`e₀, e₁, e₂` be a global orthonormal frame of vector fields which is positively oriented at every
point. With the Levi-Civita connection `∇` of `g` and indices read in `ℤ/3` (Lean's `Fin 3`), the
frame gives closed formulas for the basic operators of vector calculus.

The manifold is modelled on `ℝ³` through any model with corners `I`, so it may have a boundary;
the model `𝓡 3` gives the manifolds without boundary.

## Main definitions

* `Riemannian.LeviCivitaFrame g o`: the type of pairs of the Levi-Civita connection of `g` and a
  global positively oriented orthonormal frame of `(M, g, o)`.
* `Riemannian.LeviCivitaFrame.coeff F i j k`: the coefficient `∇_{e_i} e_j · e_k` of the
  Levi-Civita connection in the frame.
* `Riemannian.LeviCivitaFrame.curl F X`: the curl of the vector field `X`.
* `Riemannian.LeviCivitaFrame.div F X`: the divergence of the vector field `X`.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Riemannian

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The connection `cov` on the tangent bundle of `M` is the Levi-Civita connection of the
Riemannian metric `g`: it has no torsion, `∇_Y Z - ∇_Z Y = [Y, Z]`, and it is compatible with the
metric, `v (Y · Z) = ∇_v Y · Z + Y · ∇_v Z` for every tangent vector `v` at every point where the
vector fields `Y` and `Z` are differentiable. Here `cov Y x v` is `∇_v Y` at `x`, as for every
covariant derivative of Mathlib. -/
def IsLeviCivita
    (g : ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3)) (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I (EuclideanSpace ℝ (Fin 3)) (fun x : M ↦ TangentSpace I x)) :
    Prop :=
  cov.torsion = 0 ∧
    ∀ (Y Z : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x),
      MDiffAt (T% Y) x → MDiffAt (T% Z) x →
        mvfderiv I (fun y ↦ g.inner y (Y y) (Z y)) x v =
          g.inner x (cov Y x v) (Z x) + g.inner x (Y x) (cov Z x v)

/-- The vector fields `e 0, e 1, e 2` are a global orthonormal frame of the Riemannian manifold
`(M, g)` which is positively oriented at every point for the orientation `o`: they are smooth,
`e i · e j` is `1` for `i = j` and `0` otherwise at every point, and at every point they are the
vectors of a basis of the tangent space whose orientation is the one that `o` gives there. -/
def IsPositiveOrthonormalFrame
    (g : ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3)) (fun x : M ↦ TangentSpace I x))
    (o : Manifold.Orientation I M) (e : Fin 3 → Π x : M, TangentSpace I x) : Prop :=
  (∀ i, CMDiff ∞ (T% (e i))) ∧
    (∀ (x : M) (i j : Fin 3), g.inner x (e i x) (e j x) = if i = j then 1 else 0) ∧
    ∀ x : M, ∃ b : Module.Basis (Fin 3) ℝ (TangentSpace I x), (∀ i, b i = e i x) ∧
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation =
        o.toFun x

/-- The data for the frame formulas on the 3-manifold `M` with Riemannian metric `g` and
orientation `o`: the pairs of the Levi-Civita connection of `g` and a global positively oriented
orthonormal frame `e₀, e₁, e₂`. -/
def LeviCivitaFrame
    (g : ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3)) (fun x : M ↦ TangentSpace I x))
    (o : Manifold.Orientation I M) : Type _ :=
  {p : CovariantDerivative I (EuclideanSpace ℝ (Fin 3)) (fun x : M ↦ TangentSpace I x) ×
      (Fin 3 → Π x : M, TangentSpace I x) //
    IsLeviCivita g p.1 ∧ IsPositiveOrthonormalFrame g o p.2}

namespace LeviCivitaFrame

variable {g : ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M ↦ TangentSpace I x)} {o : Manifold.Orientation I M}

/-- The Levi-Civita connection `∇` of the metric. -/
def conn (F : LeviCivitaFrame g o) :
    CovariantDerivative I (EuclideanSpace ℝ (Fin 3)) (fun x : M ↦ TangentSpace I x) :=
  (Subtype.val F).1

/-- The three vector fields `e₀, e₁, e₂` of the frame. -/
def vec (F : LeviCivitaFrame g o) : Fin 3 → Π x : M, TangentSpace I x :=
  (Subtype.val F).2

/-- The **Levi-Civita coefficients** in the frame `e₀, e₁, e₂` of an oriented Riemannian
3-manifold: `coeff i j k` is the function `∇_{e_i} e_j · e_k`, the component along `e_k` of the
covariant derivative of the frame field `e_j` in the direction `e_i`, for the Levi-Civita
connection `∇`. The nine vector fields `∇_{e_i} e_j` describe the connection in the frame, and
each is recovered as `∇_{e_i} e_j = ∑ k, coeff i j k • e_k`.

See more: thurston-gt3m-notes p.308
See more: thurston-gt3m-notes p.310
Convention: the first index is the direction of differentiation, the second the frame field that is differentiated, the third the component, so coeff i j k = g(∇_{e_i} e_j, e_k); indices are in Fin 3, read as ℤ/3. -/
def coeff (F : LeviCivitaFrame g o) (i j k : Fin 3) (x : M) : ℝ :=
  g.inner x (F.conn (F.vec j) x (F.vec i x)) (F.vec k x)

open scoped Classical in
/-- The **curl** of a vector field `X` on an oriented Riemannian 3-manifold, by the frame formula
`curl X = ∑_{i ∈ ℤ/3} (∇_{e_i} X · e_{i+1} - ∇_{e_{i+1}} X · e_i) e_{i+2}` in a global positively
oriented orthonormal frame `e₀, e₁, e₂`, with `∇` the Levi-Civita connection. It is the vector
field along the axis of the antisymmetric part of `∇X`: that part sends `Y` to
`½ (curl X) × Y`. It does not depend on the frame.

See more: thurston-gt3m-notes p.308
See more: thurston-gt3m-notes p.310
Convention: X is any vector field; at a point where X is not differentiable the curl is 0. On ℝ³ with the standard frame this is the classical curl (∂₁X₂ − ∂₂X₁, ∂₂X₀ − ∂₀X₂, ∂₀X₁ − ∂₁X₀). -/
def curl (F : LeviCivitaFrame g o) (X : Π x : M, TangentSpace I x) :
    Π x : M, TangentSpace I x := fun x ↦
  if MDiffAt (T% X) x then
    ∑ i : Fin 3, (g.inner x (F.conn X x (F.vec i x)) (F.vec (i + 1) x)
      - g.inner x (F.conn X x (F.vec (i + 1) x)) (F.vec i x)) • F.vec (i + 2) x
  else 0

open scoped Classical in
/-- The **divergence** of a vector field `X` on an oriented Riemannian 3-manifold, by the frame
formula `div X = ∑ i, ∇_{e_i} X · e_i` in a global orthonormal frame `e₀, e₁, e₂`, with `∇` the
Levi-Civita connection. It is the trace of the endomorphism `Y ↦ ∇_Y X` of each tangent space, so
it does not depend on the frame.

See more: thurston-gt3m-notes p.308
See more: thurston-gt3m-notes p.310
Convention: X is any vector field; at a point where X is not differentiable the divergence is 0. -/
def div (F : LeviCivitaFrame g o) (X : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  if MDiffAt (T% X) x then ∑ i : Fin 3, g.inner x (F.conn X x (F.vec i x)) (F.vec i x) else 0

end LeviCivitaFrame

end Riemannian
