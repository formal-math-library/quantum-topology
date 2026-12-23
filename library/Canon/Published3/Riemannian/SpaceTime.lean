/-
The space-time connection of Chow and Chu for the Ricci flow.
-/
import Canon.Published3.Riemannian.ConnectionCurvature
import Canon.Published3.Riemannian.ContravariantDerivative
import Canon.Published3.Riemannian.CurvatureOperator
import Canon.Published3.Riemannian.CurvatureReaction
import Canon.Published3.Riemannian.InverseMetric
import Canon.Published3.Riemannian.ScalarCurvature
import Canon.Published3.Riemannian.TensorComponents
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The space-time connection of a Ricci flow

Chow and Chu found that the quantities in Hamilton's Harnack inequality are the curvature tensor of
a connection on space-time. A family `g` of metrics in coordinates on `ℝⁿ`, with the time `t` as its
parameter, gives tensors on `ℝⁿ⁺¹`, whose coordinate `0` is the time. The family is a solution of
`∂_t g = -2 (Ric + μ g)`, the Ricci flow with the cosmological constant `μ`. For `μ = 0` this is the
Ricci flow. A Ricci flow `g` on positive times gives the solution `e^{-s} g(e^s)` for `μ = 1 / 2`,
with the time `s = log t`, and this is the case of the Harnack inequality.

* `Published3.Riemannian.spaceTimeInverseMetric g z`: the degenerate inverse metric on space-time.
* `Published3.Riemannian.spaceTimeConnection μ g z u v`: the symbols of the space-time connection.
* `Published3.Riemannian.IsSpaceTimeStructure μ Γ H S U`: the properties that characterise them,
  where `S` is the curvature tensor.
-/

namespace Published3.Riemannian

variable {n : ℕ}

/-- The space part of a point or a vector of space-time: all coordinates except the time. -/
def spacePart (z : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Fin.tail z.ofLp)

/-- The **inverse metric on space-time** of a family `g` of metrics in coordinates: at the point `z`
with the time `t` and the space part `x` it has the components `g^ij(t, x)` in the space directions,
and every component with a time index is zero. It is degenerate.

See more: standard notion (Chow and Chu, A geometric interpretation of Hamilton's Harnack inequality for the Ricci flow)
Convention: the coordinate 0 of space-time is the time. -/
noncomputable def spaceTimeInverseMetric
    (g : ℝ → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (Fin.cons 0 fun i => Fin.cons 0 (inverseMetric (g (z 0)) (spacePart z) i))

/-- The **space-time connection** of Chow and Chu for a solution `g` of `∂_t g = -2 (Ric + μ g)` in
coordinates, given by its symbols at the point `z` of space-time, so that `∇_u w = D_u w + Γ(u, w)`.
The symbols `Γ^k_ij` are the Christoffel symbols of the metric at the time of `z`, the others are
`Γ^k_i0 = Γ^k_0i = -(R_i^k + μ δ_i^k)`, `Γ^k_00 = -½ ∇^k R` and `Γ^0_00 = -μ`, and the rest is zero.

See more: standard notion (Chow and Chu, A geometric interpretation of Hamilton's Harnack inequality for the Ricci flow)
Convention: the coordinate 0 of space-time is the time; the Ricci flow is the case μ = 0, and Hamilton's terms with 1 / (2t) come from μ = 1 / 2 and the time log t. -/
noncomputable def spaceTimeConnection (μ : ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (z u v : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  let m := g (z 0)
  let x := spacePart z
  let A (w : EuclideanSpace ℝ (Fin n)) := ricciEndomorphism m x w + μ • w
  WithLp.toLp 2 (Fin.cons (-(μ * (u 0 * v 0)))
    (_root_.Riemannian.christoffel m x (spacePart u) (spacePart v) - u 0 • A (spacePart v) -
      v 0 • A (spacePart u) - (u 0 * v 0 / 2) • gradient m (scalarCurvature m) x).ofLp)

/-- The **space-time structure** of Chow and Chu in coordinates on the set `U` of points of
space-time: a torsion-free connection, given by its symbols `Γ`, and an inverse metric `H` that is
degenerate in the time direction alone, such that

* `H` is parallel,
* the curvature tensor of the connection is the four-tensor `S` with its last index raised by `H`,
  and `S` has the symmetries of a curvature operator,
* the derivative of the time field is given by the Ricci tensor: `∇_a ∂_0 = -(R_a^b + μ δ_a^b) ∂_b`,
  where `R_ab` is the Ricci contraction of `S`.

For the space-time connection of a Ricci flow `S` consists of the curvature tensor and of the
quantities in Hamilton's Harnack inequality.

See more: standard notion (Chow and Chu, A geometric interpretation of Hamilton's Harnack inequality for the Ricci flow)
Convention: the coordinate 0 of space-time is the time; S_abcd has the sign of g(R(∂_a, ∂_b) ∂_c, ∂_d), so that R_abba is positive on spheres. -/
structure IsSpaceTimeStructure (μ : ℝ)
    (Γ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (H : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (S : CovariantTensor (n + 1) 4) (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop where
  /-- The connection has no torsion. -/
  symm : ∀ z ∈ U, ∀ u v, Γ z u v = Γ z v u
  /-- The inverse metric is non-negative. -/
  posSemidef : ∀ z ∈ U, (H z).PosSemidef
  /-- The covectors of length zero are the multiples of the differential of the time. -/
  mulVec_eq_zero_iff : ∀ z ∈ U, ∀ ω, (H z).mulVec ω = 0 ↔ ∀ i : Fin n, ω i.succ = 0
  /-- The inverse metric is parallel. -/
  parallel : ∀ z ∈ U, ∀ u, contravariantDerivative Γ H z u = 0
  /-- The four-tensor has the symmetries of a curvature operator. -/
  isCurvatureOperator : ∀ z ∈ U, IsCurvatureOperator fun I => S I z
  /-- The four-tensor is the curvature tensor of the connection with its last index lowered. -/
  curvature_eq : ∀ z ∈ U, ∀ a b c d, connectionCurvature Γ z (EuclideanSpace.single a 1)
    (EuclideanSpace.single b 1) (EuclideanSpace.single c 1) d = ∑ m, S ![a, b, c, m] z * H z m d
  /-- The derivative of the time field. -/
  time_eq : ∀ z ∈ U, ∀ a b, Γ z (EuclideanSpace.single a 1) (EuclideanSpace.single 0 1) b =
    -(ricciContraction (H z) (fun I => S I z) * H z) a b - if a = b then μ else 0

end Published3.Riemannian
