/-
Finite type invariants of framed links in a 3-manifold, and their order.
-/
import Canon.Skein.VassilievFiltration

/-!
# Finite type invariants of framed links

Let `𝓛(M)` be the set of isotopy classes of unoriented framed links of a 3-manifold `M`, and let
`V_0(M) ⊇ V_1(M) ⊇ V_2(M) ⊇ ⋯` be the Vassiliev filtration of the complex vector space on
`𝓛(M)`.  A function `f : 𝓛(M) → ℂ` is a finite type invariant if its linear extension vanishes
on `V_{n + 1}(M)` for some `n`, and the order of `f` is the smallest such `n`.

## Main definitions

* `Skein.IsFiniteTypeInvariant I M f`: the function `f` is a finite type invariant.
* `Skein.finiteTypeOrder I M f`: the order of `f`, an element of `ℕ∞`.
-/

open scoped ContDiff Manifold

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- The function `f` on the isotopy classes of framed links of the manifold `M` is a finite type
invariant: there is an integer `n ≥ 0` such that the linear extension of `f` to the complex
vector space on the isotopy classes vanishes on the term `V_{n + 1}(M)` of the Vassiliev
filtration.

See more: bullock-frohman-kania-bartoszynska-understanding p.9
See more: bullock-frohman-kania-bartoszynska-understanding p.10
See more: bullock-frohman-kania-bartoszynska-understanding p.10
Convention: the links are unoriented framed links up to isotopy (`Skein.LinkClass`), and the linear extension of `f` is `Finsupp.linearCombination ℂ f`.
-/
def IsFiniteTypeInvariant [T2Space M] [IsManifold I ∞ M] (f : LinkClass I M → ℂ) : Prop :=
  ∃ n : ℕ, vassilievFiltration I M (n + 1) ≤ LinearMap.ker (Finsupp.linearCombination ℂ f)

/-- The order of a function `f` on the isotopy classes of framed links of the manifold `M`: the
smallest integer `n ≥ 0` such that the linear extension of `f` vanishes on the term
`V_{n + 1}(M)` of the Vassiliev filtration.  It is `⊤` if there is no such `n`, that is, if `f`
is not a finite type invariant.

See more: bullock-frohman-kania-bartoszynska-understanding p.10
Convention: the order is an element of `ℕ∞`; it is the smallest `n` of the source when `f` is a finite type invariant, and `⊤` exactly when `f` is not one, a case in which the source defines no order.
-/
def finiteTypeOrder [T2Space M] [IsManifold I ∞ M] (f : LinkClass I M → ℂ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : vassilievFiltration I M (n + 1) ≤
    LinearMap.ker (Finsupp.linearCombination ℂ f)), (n : ℕ∞)

end Skein
