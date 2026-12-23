/-
Stratified spaces given by a filtration by closed subsets, with conical neighbourhoods.
-/
import Canon.Lemmas.Topology.OpenCone
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Filtered stratified spaces

A filtration `∅ = X_{≤-1} ⊆ X_{≤0} ⊆ ⋯` of a space `X` by closed subsets is recorded by the
function `s : X → ℕ` giving each point the index of its stratum, so that `X_{≤p}` is
`{x | s x ≤ p}` and the stratum `X_p` is `{x | s x = p}`.  The space is stratified when the
stratum `X_p` is a manifold of dimension `p` and each of its points has small neighbourhoods of
the form `ℝ^p × C(L)`, for a compact stratified space `L` of dimension `n - p - 1`.

## Main definitions

* `Topology.coneLevel p sL`: the stratum of a point of the open cone on a filtered space, shifted
  for a product with `ℝ^p`.
* `Topology.IsBasicNbhd P s U x`: `U` is a basic neighbourhood centred at `x`, with a link that
  satisfies `P`.
* `Topology.IsFilteredStratification m s`: `s` makes the space a stratified space with strata of
  dimensions less than `m`.
-/

universe u

namespace Topology

/-- The index of the stratum of a point of `ℝ^p × C(L)`, read off its component in the open cone
`C(L)`, for `L` filtered by `sL`: the cone point lies in the stratum `p`, and a point of positive
radius over `l` in the stratum `p + 1 + sL l`. -/
noncomputable def coneLevel {L : Type u} (p : ℕ) (sL : L → ℕ) : OpenCone L → ℕ :=
  Quotient.lift
    (Sum.elim (fun _ => p) fun z : NNReal × L => if z.1 = 0 then p else p + 1 + sL z.2)
    fun a b h => by
      rcases h with rfl | ⟨ha, hb⟩
      · rfl
      · rcases a with _ | ⟨t, l⟩ <;> rcases b with _ | ⟨t', l'⟩
        · rfl
        · exact (if_pos hb).symm
        · exact if_pos ha
        · exact (if_pos ha).trans (if_pos hb).symm

/-- The open set `U` is a *basic neighbourhood centred at `x`* in the space `X` filtered by `s`,
with links satisfying `P`: for `p = s x` there are a compact filtered space `(L, sL)` that
satisfies `P p` and a homeomorphism of `U` with `ℝ^p × C(L)` that preserves the strata and takes
`x` to the origin times the cone point. -/
def IsBasicNbhd {X : Type u} [TopologicalSpace X]
    (P : ℕ → ∀ (L : Type u) [TopologicalSpace L], (L → ℕ) → Prop) (s : X → ℕ)
    (U : TopologicalSpace.Opens X) (x : X) : Prop :=
  ∃ hx : x ∈ U, ∃ (L : Type u) (_ : TopologicalSpace L) (_ : CompactSpace L) (sL : L → ℕ)
    (e : U ≃ₜ EuclideanSpace ℝ (Fin (s x)) × OpenCone L),
    P (s x) L sL ∧ (∀ y : U, s y = coneLevel (s x) sL (e y).2) ∧
      e ⟨x, hx⟩ = (0, OpenCone.apex)

/-- The function `s` makes `X` a *stratified space whose strata have dimensions less than `m`*,
that is, of dimension at most `m - 1`, its stratum of dimension `p` being `{x | s x = p}`:
`X` is Hausdorff and paracompact, every `s x` is less than `m`, the subsets `{x | s x ≤ p}` are
closed, the stratum `p` is a topological manifold of dimension `p`, and every neighbourhood of
a point `x` contains a basic neighbourhood centred at `x`, whose link is a compact stratified
space with strata of dimensions less than `m - (s x + 1)`.  For `m = 0` the space is empty.

See more: standard notion (topologically stratified space of Goresky and MacPherson: a paracompact Hausdorff
space filtered by closed subsets, with manifold strata and conical neighbourhoods whose links are
compact stratified spaces of lower dimension; Friedman, Superperverse intersection cohomology:
stratification (in)dependence, arXiv:math/0407302, Definition 2.1 (after Goresky, MacPherson, 1980);
Friedman, Singular intersection homology (2019 manuscript); Lurie, Higher Algebra, Definition A.5.5)
Convention: the filtration is recorded by the index `s` of the stratum of each point and the dimension by the exclusive bound `m`, so the empty space is allowed and the link of a point of the stratum `p` in an `n`-dimensional space has strata of dimensions at most `n - p - 1`. -/
def IsFilteredStratification (m : ℕ) (X : Type u) [TopologicalSpace X] (s : X → ℕ) : Prop :=
  T2Space X ∧ ParacompactSpace X ∧ (∀ x, s x < m) ∧ (∀ p, IsClosed {x | s x ≤ p}) ∧
    (∀ p, Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin p)) {x // s x = p})) ∧
    ∀ (x : X) (V : Set X), V ∈ nhds x → ∃ U : TopologicalSpace.Opens X, (U : Set X) ⊆ V ∧
      IsBasicNbhd
        (fun p L _ sL => ∃ _ : p < m, IsFilteredStratification (m - (p + 1)) L sL) s U x
  termination_by m
  decreasing_by omega

/-- The open set `U` is a basic neighbourhood centred at `x` of the stratified space `X` with
strata of dimensions less than `m`: its link is such a space too, of dimensions less than
`m - (s x + 1)`. -/
def IsStratifiedBasicNbhd (m : ℕ) {X : Type u} [TopologicalSpace X] (s : X → ℕ)
    (U : TopologicalSpace.Opens X) (x : X) : Prop :=
  IsBasicNbhd (fun p L _ sL => IsFilteredStratification (m - (p + 1)) L sL) s U x

end Topology
