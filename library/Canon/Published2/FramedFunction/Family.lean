import Canon.Bordism.Higher.PBordSimplex
import Canon.Published2.FramedFunction.Point

/-!
# Families of framed functions

A framed function has only non-degenerate critical points and birth–death singularities, and comes
with a frame of the negative directions at each of them.  In a family of framed functions the
function depends smoothly on the parameter, and the frames depend on it continuously.  The manifolds
of the family are submanifolds of `ℝ^r × ℝ^d`, which may depend on the parameter as well.

## Main definitions

* `Published2.FramedFunction.IsTypicalFamily n k M f v`: the function `f` with the vectors `v` is a
  family of `k`-typical framed functions on the family `M` of `n`-dimensional manifolds.
-/

open Filter HigherBord
open scoped ContDiff Manifold Topology

namespace Published2.FramedFunction

variable {r n d l : ℕ}

/-- The map `c` is a local parametrisation at `x` of the member through `x` of a family `M` of
`n`-dimensional submanifolds of `ℝ^r × ℝ^d`: it is smooth near `0`, takes `0` to `x`, has an
injective differential there, and near `0` its values lie in the member. -/
def IsParametrization (M : Set (Total r d l)) (x : Total r d l)
    (c : EuclideanSpace ℝ (Fin n) → (Fin r → ℝ) × (Fin d → ℝ)) : Prop :=
  (∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ c y) ∧ c 0 = (x.1, x.2.1) ∧ Function.Injective (fderiv ℝ c 0) ∧
    ∀ᶠ y in 𝓝 0, ((c y).1, (c y).2, x.2.2) ∈ M

/-- The function `f` on the member through `x`, read in the local parametrisation `c` at `x`. -/
def inMember (f : Total r d l → ℝ) (x : Total r d l)
    (c : EuclideanSpace ℝ (Fin n) → (Fin r → ℝ) × (Fin d → ℝ)) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f ((c y).1, (c y).2, x.2.2)

/-- At the point `x` of a family `M` of `n`-dimensional manifolds the functions `f` with the vectors
`v` are `k`-typical framed functions.  In the local parametrisation `c` of the member through `x`
this is one of the following cases, for some number `j` of vectors.

* The point is not critical, and `j = 0`.
* It is a non-degenerate critical point, framed by `j` vectors, and its index `j` is at most `k`.
* It is a birth–death singularity, framed by `j` vectors and a vector `w` of the kernel of the
  Hessian, and its index `j` is less than `k`.  The vector `w` is not part of the data.  But where
  critical points near `x` have one vector more, the direction of this vector tends to that of `w`.

The `j` vectors are `v x 0, …, v x (j - 1)`, and the others are zero. -/
def IsTypicalPoint (k : ℤ) (M : Set (Total r d l)) (f : Total r d l → ℝ)
    (v : Total r d l → ℕ → (Fin r → ℝ) × (Fin d → ℝ)) (x : Total r d l)
    (c : EuclideanSpace ℝ (Fin n) → (Fin r → ℝ) × (Fin d → ℝ)) : Prop :=
  ∃ (j : ℕ) (u : Fin j → EuclideanSpace ℝ (Fin n)),
    (∀ i : Fin j, v x i = fderiv ℝ c 0 (u i)) ∧ (∀ i, j ≤ i → v x i = 0) ∧
      ((fderiv ℝ (inMember f x c) 0 ≠ 0 ∧ j = 0) ∨
        (IsFramedMorsePoint 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (inMember f x c) 0 u ∧ j ≤ k) ∨
        ∃ w, IsFramedBirthDeathPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (inMember f x c) 0
          (Fin.snoc u w : Fin (j + 1) → EuclideanSpace ℝ (Fin n)) ∧ j < k ∧
            Tendsto (fun y => ‖v y j‖⁻¹ • v y j) (𝓝[{y ∈ M | v y j ≠ 0}] x)
              (𝓝 (‖fderiv ℝ c 0 w‖⁻¹ • fderiv ℝ c 0 w)))

/-- The functions `f` with the vectors `v` are a **family of `k`-typical framed functions** on the
members of `M`, a family of `n`-dimensional submanifolds of `ℝ^r × ℝ^d` over the extended simplex.

Near each point of the family `f` is the restriction of a smooth function.  On each member it has
only non-degenerate critical points, of index at most `k`, and birth–death singularities, of index
less than `k`.  The vectors `v x 0, v x 1, …` at a point `x` are zero with the exception of the
first ones at a critical point.  There they are as many as the index, and the Hessian `D` of the
function on the member has the values `D(vᵢ, vᵢ) = -2` and `D(vᵢ, vⱼ) = 0` for `i ≠ j`.  They depend
continuously on the critical point.  Where a critical point with one vector more tends to a
birth–death singularity, this vector turns to the side on which the cubic term of the function is
positive.

See more: lurie-classification-tft-cobordism-hypothesis p.73
See more: lurie-classification-tft-cobordism-hypothesis p.72
See more: eliashberg-mishachev-framed-functions p.4
Convention: the values of f and v outside M do not matter; without a metric the vectors are normalised by the Hessian, and so only the direction of the additional vector has a limit. -/
structure IsTypicalFamily (n : ℕ) (k : ℤ) (M : Set (Total r d l)) (f : Total r d l → ℝ)
    (v : Total r d l → ℕ → (Fin r → ℝ) × (Fin d → ℝ)) : Prop where
  submersion : ∀ x ∈ M, IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (simplexProj r d l)
    (simplexDirection l) x.toAmbient
  exists_contDiff : ∀ x ∈ M, ∃ g : Ambient r d l → ℝ, ContDiff ℝ ∞ g ∧
    ∀ᶠ y in 𝓝[M] x, f y = g y.toAmbient
  isTypicalPoint : ∀ x ∈ M, ∃ c : EuclideanSpace ℝ (Fin n) → (Fin r → ℝ) × (Fin d → ℝ),
    IsParametrization M x c ∧ IsTypicalPoint k M f v x c
  continuousOn (i : ℕ) : ContinuousOn (fun x => v x i) {x ∈ M | v x i ≠ 0}

end Published2.FramedFunction
