import Canon.Topology.ObstructionClass

/-!
# Bundles of order `n` over a closed oriented manifold

Let `G` be a topological group with universal principal bundle `π : EG → BG`, and let
`p : P → M` be a principal `G`-bundle over a closed oriented manifold `M` of dimension `m`, with
obstruction class `γ_*[M] ∈ H_m(BG; ℤ)`.  For a positive integer `n`, the bundle is of order `n`
when `n · γ_*[M] = 0`: when `n` copies of the image of a fundamental cycle of `M` under a
classifying map bound a singular chain of `BG`.  The definition says of `π` that it is a
universal principal bundle and of `p` that it is a principal bundle.  The sources take `m = 3`
and a compact Lie group, where the homology of `BG` in odd degrees is torsion and every bundle
has an order.

## Main definitions

* `IsPrincipalBundle.IsOfOrder G π M p n`: the principal `G`-bundle `p` over the closed oriented
  manifold `M` is a bundle of order `n`.
-/

open CategoryTheory AlgebraicTopology

/-- The map `p : P → M` to the closed oriented manifold `M` of dimension `m` is a **bundle of
order `n`**, with respect to the map `π : EG → BG`: `π` is a universal principal `G`-bundle, so
that `BG` is a classifying space of `G`; `p` is a principal `G`-bundle over `M`; the integer `n`
is positive; and `n · γ_*[M] = 0` in `H_m(BG; ℤ)`, where `γ_*[M]` is the obstruction class of
the bundle, the image of the fundamental class of `M` under a classifying map `γ : M → BG`.

See more: standard textbooks
Convention: for a closed oriented manifold of any dimension m, the source's being 3, and any topological group, the source's being a compact Lie group; n is a natural number, and no bundle is of order 0; the two conditions on π and p are also contained in the existence of an obstruction class. -/
def IsPrincipalBundle.IsOfOrder (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {EG : Type*} {BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG]
    (π : EG → BG) {m : ℕ} (M : BordismB.ClosedOrientedManifold m) {P : Type*}
    [TopologicalSpace P] [MulAction G P] (p : P → M.carrier) (n : ℕ) : Prop :=
  IsUniversalPrincipalBundle G π ∧ IsPrincipalBundle G p ∧ 0 < n ∧
    ∃ c, IsPrincipalBundle.IsObstructionClass G π M p c ∧ n • c = 0
