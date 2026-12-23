import Canon.Bordism.FundamentalClass
import Canon.Topology.ClassifyingMap

/-!
# The obstruction class of a principal bundle over a closed oriented manifold

Let `G` be a topological group with universal principal bundle `π : EG → BG`, and let
`p : P → M` be a principal `G`-bundle over a closed oriented manifold `M` of dimension `m`, with
classifying map `γ : M → BG`.  The push-forward `γ_*[M] ∈ H_m(BG; ℤ)` of the fundamental class of
`M` is the obstruction class of the bundle: for a fundamental cycle `z` of `M`, the cycle `γ_♯ z`
of `BG` is the boundary of a singular chain of `BG` exactly when this class vanishes.  The
sources take `m = 3`, where the chain is a `4`-chain.

## Main definitions

* `IsPrincipalBundle.IsObstructionClass G π M p c`: the class `c ∈ H_m(BG; ℤ)` is the obstruction
  class `γ_*[M]` of the principal `G`-bundle `p` over the closed oriented manifold `M`.

## Implementation notes

The class is given by a relation, as a classifying map is chosen in forming it; exactly one class
satisfies the relation (`Canon.Lemmas.Topology.ObstructionClass`).
-/

open CategoryTheory AlgebraicTopology

/-- The class `c ∈ H_m(BG; ℤ)` is the **obstruction class** `γ_*[M]` of the principal `G`-bundle
`p : P → M` over the closed oriented manifold `M` of dimension `m`, with respect to the universal
principal `G`-bundle `π : EG → BG`: it is the image of the fundamental class `[M] ∈ H_m(M; ℤ)`
under the map of singular homology induced by a classifying map `γ : M → BG` of `p`.

See more: standard textbooks
Convention: for a closed oriented manifold of any dimension m, the source's being 3, and any topological group; a relation, one classifying map being chosen, satisfied by exactly one class; singular homology is Mathlib's, with integer coefficients; spaces in the lowest universe. -/
def IsPrincipalBundle.IsObstructionClass (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {EG : Type*} {BG : Type} [TopologicalSpace EG] [TopologicalSpace BG]
    [MulAction G EG] (π : EG → BG) {m : ℕ} (M : BordismB.ClosedOrientedManifold m) {P : Type*}
    [TopologicalSpace P] [MulAction G P] (p : P → M.carrier)
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of BG)) : Prop :=
  ∃ γ : C(M.carrier, BG), IsPrincipalBundle.IsClassifyingMap G π p γ ∧
    c = (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom γ)).hom M.fundamentalClass
