/-
Hamilton's Harnack quantities for the Ricci flow.
-/
import Canon.Published3.Riemannian.Hessian
import Canon.Published3.Riemannian.RoughLaplacian
import Canon.Published3.Riemannian.ScalarCurvature
import Canon.Published3.Riemannian.TwoTensor
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Hamilton's Harnack quantities

Hamilton's Harnack inequality for the Ricci flow says that on a complete solution with bounded
non-negative curvature operator, `M_ij Wⁱ Wʲ + 2 P_ijk U^ij Wᵏ + R_ijkl U^ij U^lk ≥ 0` at every time
`t > 0`, for all vectors `W` and bivectors `U`. The tensors `P` and `M` are made of the metric at
the time `t`, here written in coordinates on `ℝⁿ`.

* `Published3.Riemannian.harnackP g`: the tensor `P_ijk = ∇_i R_jk − ∇_j R_ik`.
* `Published3.Riemannian.harnackM g t`: the tensor `M_ij`.
* `Published3.Riemannian.harnackTensor g t y`: the four-tensor on space-time made of `R_ijkl`,
  `P_ijk` and `M_ij`. The inequality says that it is a non-negative curvature operator.
-/

namespace Published3.Riemannian

variable {n : ℕ}

/-- Hamilton's tensor **`P`** of a metric `g` in coordinates, the antisymmetrised derivative of the
Ricci tensor: `P_ijk = ∇_i R_jk − ∇_j R_ik`.

Original citation: Hamilton, The Harnack estimate for the Ricci flow.
See more: standard notion (Cao and Zhu, Hamilton-Perelman's Proof of the Poincaré Conjecture and the
Geometrization Conjecture, arXiv:math/0612069, (4.3.1), with Theorem 2.5.4 (after Hamilton, 1993))
Convention: the first two indices are the antisymmetric ones. -/
noncomputable def harnackP
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) : CovariantTensor n 3 :=
  fun I y => covariantDerivative g (ricciComponents g) I y -
    covariantDerivative g (ricciComponents g) ![I 1, I 0, I 2] y

/-- Hamilton's tensor **`M`** of a metric `g` in coordinates, at the time `t` of a Ricci flow:
`M_ij = ΔR_ij − ½ ∇_i ∇_j R + 2 R_ikjl R^kl − R_i^k R_kj + R_ij / (2t)`, where `R_ikjl R^kl` stands
for the action of the curvature tensor on the Ricci tensor, which is positive on spheres. For a
solution of the Ricci flow it is `∂_t R_ij + R_i^k R_kj − ½ ∇_i ∇_j R + R_ij / (2t)`.

Original citation: Hamilton, The Harnack estimate for the Ricci flow.
See more: standard notion (Cao and Zhu, Hamilton-Perelman's Proof of the Poincaré Conjecture and the
Geometrization Conjecture, arXiv:math/0612069, (4.3.1), with Theorem 2.5.4 (after Hamilton, 1993))
Convention: times are positive, and the flow starts at the time 0; at t = 0 the last term is 0. -/
noncomputable def harnackM
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (t : ℝ) : CovariantTensor n 2 := fun I y =>
  roughLaplacian (_root_.Riemannian.christoffel g) (inverseMetric g) (ricciComponents g) I y -
      hessian g (scalarCurvature g) y (EuclideanSpace.single (I 0) 1)
        (EuclideanSpace.single (I 1) 1) / 2 +
      2 * curvatureAction g (ricciComponents g) I y -
      composeTwoTensors g (ricciComponents g) (ricciComponents g) I y +
    ricciComponents g I y / (2 * t)

/-- The **Harnack tensor** of a metric `g` in coordinates, at the time `t` of a Ricci flow: the
four-tensor on space-time with the components of the curvature tensor in the space directions,
`S_ijkl = R_ijkl`, with `S_ijk0 = t P_ijk` and `S_0ij0 = t² M_ij` for the time direction `0`, and
with the symmetries of a curvature operator. Hamilton's matrix Harnack inequality says that it is
non-negative: its quadratic form at the bivector with the components `U_ij` and
`U_0k = −U_k0 = Wₖ / (2t)` is `M_ij Wⁱ Wʲ + 2 P_ijk U^ij Wᵏ + R_ijkl U^ij U^lk`.

See more: standard notion (Chow and Chu, A geometric interpretation of Hamilton's Harnack inequality for the Ricci flow)
Convention: the index 0 belongs to the vector field t ∂_t and the index i + 1 to the coordinate field ∂_i; R_ijkl = g(R(∂_i, ∂_j) ∂_k, ∂_l), with R_ijji positive on spheres. -/
noncomputable def harnackTensor
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) (I : Fin 4 → Fin (n + 1)) : ℝ :=
  match finSuccEquiv n (I 0), finSuccEquiv n (I 1), finSuccEquiv n (I 2), finSuccEquiv n (I 3) with
  | some i, some j, some k, some l => g y (_root_.Riemannian.curvature g y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1))
        (EuclideanSpace.single l 1)
  | some i, some j, some k, none => t * harnackP g ![i, j, k] y
  | some i, some j, none, some k => -(t * harnackP g ![i, j, k] y)
  | some k, none, some i, some j => t * harnackP g ![i, j, k] y
  | none, some k, some i, some j => -(t * harnackP g ![i, j, k] y)
  | none, some i, some j, none => t ^ 2 * harnackM g t ![i, j] y
  | none, some i, none, some j => -(t ^ 2 * harnackM g t ![i, j] y)
  | some i, none, some j, none => -(t ^ 2 * harnackM g t ![i, j] y)
  | some i, none, none, some j => t ^ 2 * harnackM g t ![i, j] y
  | _, _, _, _ => 0

end Published3.Riemannian
