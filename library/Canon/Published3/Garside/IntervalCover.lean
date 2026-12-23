import Canon.GarsideBaxter.IntervalComplex
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# The universal cover of the interval complex

The interval complex of an element `w` of a Coxeter group has a simplex `[x₁|⋯|x_d]` for each
product `x₁ ⋯ x_d` of additive length in the interval `[1, w]`. Its universal cover is a simplicial
complex: the vertices are the elements of the dual Artin group, and the simplices over `[x₁|⋯|x_d]`
are the translates of the set of the partial products `1, x₁, x₁ x₂, …, x₁ ⋯ x_d`.

## Main definitions

* `Published3.liftedVertex φ g hx j`: the vertices of such a translate.
* `Published3.intervalCover φ`: the simplicial complex.
* `Published3.IsIntervalCoverMap φ p`: the map `p` is the covering map to the interval complex.
-/

namespace Published3

open GarsideBaxter Opposite Simplicial

variable {B W G : Type*} [Group W] [Group G] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {w : W}

/-- The vertex `g * φ (x₁ ⋯ x_j)` over the vertex number `j` of the simplex `[x₁|⋯|x_d]` of the
interval complex. -/
def liftedVertex (φ : reflectionInterval cs w → G) (g : G) {d : ℕ} {x : Fin d → W}
    (hx : IsIntervalSimplex cs w x) (j : Fin (d + 1)) : G :=
  g * φ ⟨blockProd x 0 j, hx.blockProd_mem cs (Fin.zero_le j)⟩

/-- The **universal cover of the interval complex** of `w`, as a simplicial complex with the
elements of a group `G` as vertices. The map `φ` sends the elements of the interval `[1, w]` to `G`.
The simplices are the sets

`{g, g * φ x₁, g * φ (x₁ * x₂), …, g * φ (x₁ * ⋯ * x_d)}`

for the elements `g` of `G` and the simplices `[x₁|⋯|x_d]` of the interval complex, with their
nonempty subsets.

See more: standard textbooks
Convention: for the universal cover `G` is the dual Artin group and `φ` maps an element of the interval to its simple element; for other maps `φ` the same rule need not give a covering. -/
def intervalCover (φ : reflectionInterval cs w → G) : PreAbstractSimplicialComplex G where
  faces := {s | s.Nonempty ∧ ∃ (g : G) (d : ℕ) (x : Fin d → W) (hx : IsIntervalSimplex cs w x),
    (s : Set G) ⊆ Set.range (liftedVertex φ g hx)}
  isRelLowerSet_faces := fun _ ⟨hs, g, d, x, hx, h⟩ => ⟨hs, fun _ hts ht =>
    ⟨ht, g, d, x, hx, (Finset.coe_subset.2 hts).trans h⟩⟩

/-- The map `p` is the **covering map** from the universal cover to the interval complex. On the
simplex with the vertices

`g, g * φ x₁, g * φ (x₁ * x₂), …, g * φ (x₁ * ⋯ * x_d)`

it sends the point with the barycentric coordinates `t₀, …, t_d` to the point with the same
coordinates on the simplex `[x₁|⋯|x_d]`.

See more: standard textbooks
Convention: the universal cover is given by its set of points, the formal convex combinations of the vertices of a simplex. -/
def IsIntervalCoverMap [DecidableEq G] (φ : reflectionInterval cs w → G)
    (p : (intervalCover φ).realization.space → IntervalComplex cs w) : Prop :=
  ∀ (g : G) (d : ℕ) (x : (intervalSimplices cs w).obj (op ⦋d⦌ₛ)) (t : stdSimplex ℝ (Fin (d + 1)))
    (z : (intervalCover φ).realization.space),
    z = ∑ j, Finsupp.single (liftedVertex φ g x.2 j) (t j) → p z = Quot.mk _ ⟨⟨d, x⟩, t⟩

end Published3
