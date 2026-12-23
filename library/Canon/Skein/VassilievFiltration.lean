/-
The Vassiliev filtration of the vector space on the framed links of a 3-manifold.
-/
import Canon.Skein.DecoratedSingularLink

/-!
# The Vassiliev filtration `V_n(M)`

Let `CL_M` be the complex vector space with the isotopy classes of framed links of a 3-manifold
`M` as a basis.  A decorated singular link with `n` double points stands for an element of
`CL_M`, the signed sum of its `2 ^ n` resolutions, and `V_n(M)` is the subspace of `CL_M` spanned
by the elements of all decorated links with exactly `n` double points.  Another decoration
changes the element of a singular link by a sign only, so the span does not depend on the
decorations.  A decorated link without double points is a framed link, and a decorated link
with `n + 1` double points stands for a difference of two decorated links with `n` double
points, so these subspaces form a decreasing chain `CL_M = V_0(M) ⊇ V_1(M) ⊇ V_2(M) ⊇ ⋯`.

## Main definitions

* `Skein.vassilievFiltration I M n`: the subspace `V_n(M)` of `CL_M`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- The `n`-th term `V_n(M)` of the Vassiliev filtration of the complex vector space `CL_M` on
the isotopy classes of framed links of the manifold `M`: the linear span of the elements of
`CL_M` that the decorated singular links of `M` with exactly `n` double points stand for.

See more: cdm-vassiliev-book p.74
See more: habiro-bottom-tangles p.70
See more: bullock-frohman-kania-bartoszynska-understanding p.10
Convention: framed links are taken up to isotopy, so `CL_M` is the free complex vector space on the isotopy classes (`Skein.LinkClass`). The span runs over all decorated links, with every decoration; another decoration changes an element by a sign only.
-/
def vassilievFiltration [IsManifold I ∞ M] [T2Space M] (n : ℕ) :
    Submodule ℂ (LinkClass I M →₀ ℂ) :=
  Submodule.span ℂ (Set.range fun K : DecoratedSingularLink I M n => K.resolutionSum)

end Skein
