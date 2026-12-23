/-
Submersive points of functions on a submanifold, and cuts by time functions.
-/
import Canon.Bordism.Higher.TangentSpace

/-!
# Submersive points of functions on a submanifold

A function on a vector space, restricted to a submanifold `M`, is submersive at a point of `M` when
its derivative maps the tangent space of `M` onto the target.  Time functions on `M` cut it
transversally over given intervals when, at every point at which the `i`-th time lies in one of the
intervals of the `i`-th direction, the times from the `i`-th on are submersive together.

## Main definitions

* `Published3.Submanifold.IsSubmersiveAt M f x`: the restriction of `f` to `M` is submersive at `x`.
* `Published3.Submanifold.IsCutTransversally M t I`: the time functions `t` cut `M` transversally
  over the intervals `I`.
-/

namespace Published3.Submanifold

open HigherBord

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

/-- The restriction to a submanifold `M` of the vector space `V` of a map `f` from `V` to a normed
space `G` is *submersive* at the point `x` of `M`: `f` is differentiable at `x`, and its derivative
at `x` maps the tangent space of `M` at `x` onto `G`.  If `f` is a real function, this says that `x`
is a regular point of the restriction; if `f` is a pair of real functions, the two functions are
jointly submersive at `x`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.35
See more: standard textbooks
Convention: the map is the restriction of a map `f` on `V`, of which only differentiability at `x` is asked; for the sources it is smooth. -/
def IsSubmersiveAt {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (M : {M : Set V // IsSubmanifold n M}) (f : V → G) (x : M.1) : Prop :=
  DifferentiableAt ℝ f x ∧ ∀ w : G, ∃ v ∈ tangentSpace M.1 (x : V), fderiv ℝ f x v = w

/-- The time functions `t = (t_1, …, t_d)` *cut* the submanifold `M` of `V` *transversally* over the
intervals `I`.  Here `I i` lists the left and the right end points of `k_i + 1` closed intervals for
the `i`-th time.  The condition is: at every point of `M` whose `i`-th time lies in one of the
intervals of `I i`, the times `t_i, …, t_d` together are submersive on `M`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.35
See more: calaque-scheimbauer-infinity-n-cobordisms p.35
Convention: `M` lies in any vector space `V` and the times are functions on `V`; for the source `V` is a product with `ℝ^d` and the times are the coordinates in `ℝ^d`. -/
def IsCutTransversally (M : {M : Set V // IsSubmanifold n M}) {d : ℕ} {k : Fin d → ℕ}
    (t : V → Fin d → ℝ) (I : ∀ i : Fin d, (Fin (k i + 1) → ℝ) × (Fin (k i + 1) → ℝ)) : Prop :=
  ∀ (i : Fin d) (j : Fin (k i + 1)) (x : M.1), (I i).1 j ≤ t x i → t x i ≤ (I i).2 j →
    IsSubmersiveAt M (fun y (m : Set.Ici i) => t y m) x

end Published3.Submanifold
