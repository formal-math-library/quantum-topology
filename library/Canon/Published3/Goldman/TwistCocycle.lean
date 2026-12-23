/-
The cocycles of Goldman's twist flows.
-/
import Canon.AlgebraicGeometry.CharacterVariety.InvariantFunction
import Canon.Goldman.CupPairing
import Canon.Published3.Goldman.FundamentalCycle
import Canon.Published3.Goldman.SurfaceGenerators

/-!
# Twist cocycles

An invariant function `f` on a Lie group `G` and a loop `α` on a surface give a function on the
space of representations of the surface group in `G`.  Its Hamiltonian vector field for the
symplectic form of the cup product is, at each representation, the class of a cocycle with values in
the Lie algebra; for a simple loop it is the direction of the twist flow along `α`.

## Main definitions

* `Published3.IsTwistCocycle m f a b φ α u`: the cocycle `u` represents the Hamiltonian vector at
  `φ` of the function of `α`, for a surface group with the standard generators `a i`, `b i`.
-/

open scoped Manifold ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {π : Type*} [Group π]

/-- The cochain `u` is a **twist cocycle** of the representation `φ` of a surface group in the Lie
group `G` along the loop `α`, for the invariant function `f`: a cocycle with values in the Lie
algebra that represents the Hamiltonian vector `ω⁻¹(d f_α)` at `φ` of the function
`f_α : ψ ↦ f (ψ α)`.  That is, for every cocycle `v` the symplectic product `ω(v, u)` is the
derivative of `f_α` in the direction of `v`.

* The elements `a i`, `b i` are standard generators of the surface group.
* The symplectic product is the cup product, paired by the orthogonal structure `m` of `G` and
  evaluated on the fundamental cycle of the surface.
* The derivative of `f_α` in the direction of `v` is the value at `v α` of the differential of `f`
  at `φ α`, read in the Lie algebra.

See more: goldman-invariant-functions p.16; goldman-invariant-functions p.17
Convention: the closed surface may have any genus and has the orientation of its standard generators; `ω(X, H) = df(X)` for the Hamiltonian vector `H`. -/
def IsTwistCocycle (m : LieGroup.OrthogonalStructure I G) (f : LieGroup.InvariantFunction I G)
    {g : ℕ} (a b : Fin g → π) (φ : π →* G) (α : π) (u : π → GroupLieAlgebra I G) : Prop :=
  let Z := {v : π → GroupLieAlgebra I G |
    ∀ x y, v (x * y) = v x + LieGroup.adRepresentation I G (φ x) (v y)}
  IsSurfaceGenerators a b ∧ u ∈ Z ∧ ∀ v ∈ Z,
    Goldman.cupPairing I m.form φ (surfaceFundamentalCycle a b) v u =
      f.equivariantDifferential (φ α) (v α)

end Published3
