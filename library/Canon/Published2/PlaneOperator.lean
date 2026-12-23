/-
Real linear Cauchy-Riemann operators on plane regions with strip-like ends, and their coefficients.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator

/-!
# Cauchy-Riemann operators on regions with ends

The coordinates of the plane are `(s, t)`.  On a region `U` of the plane, such as the strip
`[0, 1] × ℝ` or the strip without some points of its boundary, a real linear Cauchy-Riemann operator
is `ξ ↦ ρ (∂ξ/∂s + A ∂ξ/∂t + B ξ)`.  Here `A` is a field of complex structures on the values of `ξ`,
`B` is a term of order zero, and the positive weight `ρ` measures the values of the operator in the
metric `(ds² + dt²) / ρ²`, in which the punctures may lie infinitely far away.

Near an infinite end or a puncture one uses holomorphic coordinates `e` that run through half of a
strip.  If `k` is the complex derivative of `e`, the operator without its weight becomes
`∂/∂s + A ∂/∂t + B'` in these coordinates, after multiplication by the conjugate of `k`, and `B'` is
the conjugate of `k` times `B`.

The operator acts on maps with values in given totally real subspaces at the boundary.  Its
coefficients and these subspaces are to be smooth and, in the coordinates of every end, to approach
limits that do not depend on the time `t`.

## Main definitions

* `Published2.PlaneOperator.cauchyRiemann U ρ A B`: the operator `ξ ↦ ρ (∂ξ/∂s + A ∂ξ/∂t + B ξ)`.
* `Published2.PlaneOperator.termAtEnd e A B`: the term of order zero in the coordinates `e`.
* `Published2.PlaneOperator.HasAsymptotics U A e σ l B`: the term `B` has the limits `l` at the
  ends.
* `Published2.PlaneOperator.HasStripLikeEnds U e σ R`: the ends of the region `U` are the half
  strips with the coordinates `e`.
* `Published2.PlaneOperator.IsAdmissible U F e σ A B`: the coefficients and the totally real
  boundary condition `F` are smooth and have limits at the ends.
-/

open Set HeegaardFloer Topology

open scoped ContDiff

noncomputable section

namespace Published2.PlaneOperator

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The *real linear Cauchy-Riemann operator* with the coefficients `A` and `B` and the weight `ρ`
on the plane region `U`: it carries the map `ξ` of `U` to `ρ (∂ξ/∂s + A ∂ξ/∂t + B ξ)`, which is
extended by zero off `U`.

See more: standard textbooks
Convention: `A` is meant to have square `-1` and `U` to have unique derivatives, which are taken within `U`; with the weight `1` it is the operator in the metric of the plane. -/
def cauchyRiemann (U : Set (ℝ × ℝ)) (ρ : ℝ × ℝ → ℝ) (A B : ℝ × ℝ → V →L[ℝ] V) (ξ : ℝ × ℝ → V)
    (p : ℝ × ℝ) : V :=
  open Classical in
  if p ∈ U then
    ρ p • (fderivWithin ℝ ξ U p (1, 0) + A p (fderivWithin ℝ ξ U p (0, 1)) + B p (ξ p))
  else 0

/-- The term `B` of order zero *read in the holomorphic coordinates* `e` that run through a part of
the strip: at the point `q` it is the conjugate of the complex derivative `a + i b` of `e` in the
complex structure `A`, that is `a - b A`, times `B`. -/
def termAtEnd (e : ℝ × ℝ → ℝ × ℝ) (A B : ℝ × ℝ → V →L[ℝ] V) (q : ℝ × ℝ) : V →L[ℝ] V :=
  ((fderivWithin ℝ e strip q (1, 0)).1 • ContinuousLinearMap.id ℝ V -
    (fderivWithin ℝ e strip q (1, 0)).2 • A (e q)).comp (B (e q))

/-- The term `B` of order zero of a Cauchy-Riemann operator on the region `U` *has the limits* `l i`
*at the ends* of `U`: it is smooth on `U`, and at every end, in the coordinates `e i` of that end,
it converges exponentially with all derivatives to the function `l i` of `s`, as `t → ∞` if
`σ i = 1` and as `t → -∞` if `σ i = -1`.

See more: standard textbooks
Convention: the ends are listed by their coordinates `e`, which for the two ends of the strip itself are the identity. -/
structure HasAsymptotics {ι : Type*} (U : Set (ℝ × ℝ)) (A : ℝ × ℝ → V →L[ℝ] V)
    (e : ι → ℝ × ℝ → ℝ × ℝ) (σ : ι → ℤˣ) (l : ι → ℝ → V →L[ℝ] V) (B : ℝ × ℝ → V →L[ℝ] V) :
    Prop where
  /-- The term is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ B U
  /-- It converges at every end. -/
  convergesAtEnd : ∀ i, ConvergesAtEnd (termAtEnd (e i) A B) (l i) (σ i)

/-- The part of the strip after the time `R` if `σ = 1`, and before the time `-R` if `σ = -1`. -/
def endStrip (σ : ℤˣ) (R : ℝ) : Set (ℝ × ℝ) :=
  {q ∈ strip | R < ((σ : ℤ) : ℝ) * q.2}

/-- The region `U` of the plane is a surface with smooth boundary, and it has the *strip-like ends*
`e i`: from the time `R` on these maps are holomorphic embeddings of half strips into `U`, the half
strip `[0, 1] × (R, ∞)` if `σ i = 1` and `[0, 1] × (-∞, -R)` if `σ i = -1`.  Exactly the lines
`s = 0` and `s = 1` go to the boundary of `U`, the images are disjoint and leave every compact part
of `U` in the course of time, and what is left of `U` without them is compact.

See more: standard textbooks
Convention: the time is `t`, and `σ` says where it goes at the end; the ends of `U` are infinite ends or punctures at the boundary, and all of them are listed. -/
structure HasStripLikeEnds {ι : Type*} (U : Set (ℝ × ℝ)) (e : ι → ℝ × ℝ → ℝ × ℝ) (σ : ι → ℤˣ)
    (R : ℝ) : Prop where
  /-- Near a boundary point the region is given by one smooth inequality. -/
  smooth_boundary : ∀ p ∈ U ∩ frontier U, ∃ f : ℝ × ℝ → ℝ,
    ContDiff ℝ ∞ f ∧ fderiv ℝ f p ≠ 0 ∧ ∀ᶠ q in 𝓝 p, q ∈ U ↔ 0 ≤ f q
  /-- The coordinates of the ends are smooth. -/
  contDiffOn : ∀ i, ContDiffOn ℝ ∞ (e i) (endStrip (σ i) R)
  /-- They are holomorphic: the derivative in the direction `t` is `i` times that in the direction
  `s`. -/
  holomorphic : ∀ i, ∀ q ∈ endStrip (σ i) R, fderivWithin ℝ (e i) strip q (0, 1) =
    (-(fderivWithin ℝ (e i) strip q (1, 0)).2, (fderivWithin ℝ (e i) strip q (1, 0)).1)
  /-- They are injective, and the images of different ends are disjoint. -/
  injective : ∀ i j, ∀ q ∈ endStrip (σ i) R, ∀ q' ∈ endStrip (σ j) R,
    e i q = e j q' → i = j ∧ q = q'
  /-- Their values lie in the region. -/
  mapsTo : ∀ i, MapsTo (e i) (endStrip (σ i) R) U
  /-- Exactly the edges of the half strips go to the boundary. -/
  mem_frontier_iff : ∀ i, ∀ q ∈ endStrip (σ i) R, e i q ∈ frontier U ↔ q.1 = 0 ∨ q.1 = 1
  /-- Every end leaves every compact part of the region. -/
  exists_notMem : ∀ i, ∀ K ⊆ U, IsCompact K → ∃ r, ∀ q ∈ endStrip (σ i) r, e i q ∉ K
  /-- The region without its ends is compact, however late they begin. -/
  isCompact : ∀ r ≥ R, IsCompact (U \ ⋃ i, e i '' endStrip (σ i) r)

/-- The function `f` of the strip *has a limit* at the end `t → ∞` if `σ = 1`, at the end `t → -∞`
if `σ = -1`: it converges with all derivatives, uniformly in `s`, to a smooth function of `s`. -/
def HasLimitAtEnd {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : ℝ × ℝ → W) (σ : ℤˣ) :
    Prop :=
  ∃ l : ℝ → W, ContDiffOn ℝ ∞ l (Icc 0 1) ∧ ∀ n : ℕ, ∀ ε > 0, ∃ R : ℝ, ∀ q ∈ endStrip σ R,
    ‖iteratedFDerivWithin ℝ n (fun q => f q - l q.1) strip q‖ ≤ ε

/-- Let the region `U` have the strip-like ends `e i`.  The coefficients `A` and `B` of a
Cauchy-Riemann operator on `U`, together with the boundary condition that asks for values in the
subspace `F p` of `V` at the boundary point `p`, are *admissible*: they are smooth, `A` has square
`-1`, the subspaces `F p` are totally real of half the dimension, and everything is asymptotically
constant.  This means that at every end, in its coordinates, `A`, the term of order zero and the
subspaces `F p` converge with all derivatives to limits that do not depend on the time `t`, and the
limits of the subspaces are totally real as well.

See more: standard textbooks
Convention: the family `F` is smooth, and has limits, when its members are the images of projections of `V` that do so; totally real of half the dimension means that `V` is the direct sum of `F p` and `A (F p)`, and the uniform bound `c` gives this for the limits too; that the asymptotic operators at the ends are nondegenerate, which makes the operator a Fredholm operator, is a separate condition. -/
structure IsAdmissible {ι : Type*} (U : Set (ℝ × ℝ)) (F : ℝ × ℝ → Submodule ℝ V)
    (e : ι → ℝ × ℝ → ℝ × ℝ) (σ : ι → ℤˣ) (A B : ℝ × ℝ → V →L[ℝ] V) : Prop where
  /-- The region has the ends `e i`. -/
  hasStripLikeEnds : ∃ R, HasStripLikeEnds U e σ R
  /-- The complex structure is smooth. -/
  contDiffOn_structure : ContDiffOn ℝ ∞ A U
  /-- The term of order zero is smooth. -/
  contDiffOn_term : ContDiffOn ℝ ∞ B U
  /-- The first coefficient is a complex structure. -/
  sq : ∀ p ∈ U, ∀ v, A p (A p v) = -v
  /-- The complex structure has limits at the ends. -/
  limit_structure : ∀ i, HasLimitAtEnd (A ∘ e i) (σ i)
  /-- The term of order zero has limits at the ends. -/
  limit_term : ∀ i, HasLimitAtEnd (termAtEnd (e i) A B) (σ i)
  /-- The boundary condition is smooth and has limits at the ends. -/
  boundary : ∃ P : ℝ × ℝ → V →L[ℝ] V, ContDiffOn ℝ ∞ P U ∧
    (∀ i, HasLimitAtEnd (P ∘ e i) (σ i)) ∧ ∀ p ∈ U ∩ frontier U, LinearMap.IsProj (F p) (P p)
  /-- With its image under the complex structure it spans `V`. -/
  sup_eq_top : ∀ p ∈ U ∩ frontier U, F p ⊔ (F p).map (A p : V →ₗ[ℝ] V) = ⊤
  /-- The complex structure carries it away from itself, uniformly. -/
  totallyReal : ∃ c > 0, ∀ p ∈ U ∩ frontier U, ∀ v ∈ F p, c * ‖v‖ ≤ Metric.infDist (A p v) (F p)

end Published2.PlaneOperator
