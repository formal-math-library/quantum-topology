import Mathlib.RingTheory.SimpleModule.Basic

universe u v

namespace Module

variable (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M]

/-- A filtration of the `R`-module `M`: a finite chain of submodules
`0 = M₀ ≤ M₁ ≤ ⋯ ≤ M_k = M`, recorded as a `RelSeries` for `≤` with head `⊥` and last `⊤`.

See more: Ridout–Saint-Aubin, Standard modules, induction and the structure of the Temperley–Lieb
algebra, Appendix B, Equation (B.3).
Catalogue: qt-def-filtration-of-a-module. -/
structure Filtration where
  /-- The chain of submodules `M₀ ≤ M₁ ≤ ⋯ ≤ M_k`. -/
  toRelSeries : RelSeries {(A, B) : Submodule R M × Submodule R M | A ≤ B}
  /-- The chain starts at `0`. -/
  head_eq_bot : toRelSeries.head = ⊥
  /-- The chain ends at `M`. -/
  last_eq_top : toRelSeries.last = ⊤

namespace Filtration

variable {R M}

/-- The `i`-th subquotient `M_{i+1} / M_i` of a filtration, as an `R`-module; for a composition
series these are the composition factors of `M`.

See more: Ridout–Saint-Aubin, Standard modules, induction and the structure of the Temperley–Lieb
algebra, Appendix B, prose.
Catalogue: qt-def-composition-series. -/
abbrev Factor (F : Filtration R M) (i : Fin F.toRelSeries.length) : Type v :=
  F.toRelSeries i.succ ⧸ (F.toRelSeries i.castSucc).comap (F.toRelSeries i.succ).subtype

/-- A filtration is a composition series when every subquotient `M_{i+1} / M_i` is a simple
(irreducible and nonzero) module.

See more: Ridout–Saint-Aubin, Standard modules, induction and the structure of the Temperley–Lieb
algebra, Appendix B, prose.
Catalogue: qt-def-composition-series. -/
def IsCompositionSeries (F : Filtration R M) : Prop :=
  ∀ i, IsSimpleModule R (F.Factor i)

end Filtration

/-- The radical series `rad^j M`: `rad^0 M = M`, and `rad^{j+1} M` is the intersection of the
maximal submodules of `rad^j M` (equal to `rad^j M` when it has none).

See more: Ridout–Saint-Aubin, Standard modules, induction and the structure of the Temperley–Lieb
algebra, §9, unnumbered.
Catalogue: qt-def-loewy-diagram. -/
def radicalSeries : ℕ → Submodule R M
  | 0 => ⊤
  | j + 1 => radicalSeries j ⊓ sInf {N | N ⋖ radicalSeries j}

/-- A Loewy diagram of `M`: for each radical layer `rad^j M / rad^{j+1} M` a family of nodes,
node `a` carrying a submodule `rad^{j+1} M ⋖ D.submodule a`, such that the simple modules
`D.submodule a / rad^{j+1} M` decompose the layer as an internal direct sum; the radical series
reaches `0`, so the nodes present all composition factors of `M`. Arrows are `Arrow`.

See more: Ridout–Saint-Aubin, Standard modules, induction and the structure of the Temperley–Lieb
algebra, §9, unnumbered.
Catalogue: qt-def-loewy-diagram. -/
structure LoewyDiagram where
  /-- The nodes of layer `j`. -/
  Node : ℕ → Type v
  /-- The preimage in `rad^j M` of the simple summand of layer `j` at node `a`. -/
  submodule : ∀ {j : ℕ}, Node j → Submodule R M
  /-- Each node is a simple summand of its layer. -/
  covBy_submodule : ∀ {j : ℕ} (a : Node j), radicalSeries R M (j + 1) ⋖ submodule a
  /-- The summands of layer `j` span the layer. -/
  sup_submodule : ∀ j, radicalSeries R M (j + 1) ⊔ ⨆ a : Node j, submodule a = radicalSeries R M j
  /-- The summands of layer `j` are independent modulo `rad^{j+1} M`. -/
  inf_submodule : ∀ j (a : Node j), submodule a ⊓
      (radicalSeries R M (j + 1) ⊔ ⨆ (b : Node j) (_ : b ≠ a), submodule b) =
    radicalSeries R M (j + 1)
  /-- The radical series reaches `0`. -/
  exhaustive : ∃ n, radicalSeries R M n = ⊥

namespace LoewyDiagram

variable {R M}

/-- The composition factor of `M` presented by the node `a` of layer `j`:
`D.submodule a / rad^{j+1} M`, a simple module.

See more: Ridout–Saint-Aubin, Standard modules, induction and the structure of the Temperley–Lieb
algebra, §9, unnumbered.
Catalogue: qt-def-loewy-diagram. -/
abbrev Factor (D : LoewyDiagram R M) {j : ℕ} (a : D.Node j) : Type v :=
  D.submodule a ⧸ (radicalSeries R M (j + 1)).comap (D.submodule a).subtype

/-- The sum of `rad^{j+1} M` and the other summands of layer `j`: the kernel of the projection of
`rad^j M` onto the summand `D.Factor b`.

See more: Ridout–Saint-Aubin, Standard modules, induction and the structure of the Temperley–Lieb
algebra, §9, unnumbered.
Catalogue: qt-def-loewy-diagram. -/
def complement (D : LoewyDiagram R M) {j : ℕ} (b : D.Node j) : Submodule R M :=
  radicalSeries R M (j + 1) ⊔ ⨆ (b' : D.Node j) (_ : b' ≠ b), D.submodule b'

/-- The arrow `a → b` from a node of layer `j` to a node of layer `j + 1`: the extension
`0 → D.Factor b → D.submodule a / D.complement b → D.Factor a → 0` does not split, i.e. no
submodule `N` meets `rad^{j+1} M` in `D.complement b` and spans `D.submodule a` with it. The
arrow points from the quotient factor to the submodule factor.

See more: Ridout–Saint-Aubin, Standard modules, induction and the structure of the Temperley–Lieb
algebra, §9, unnumbered.
Catalogue: qt-def-loewy-diagram. -/
def Arrow (D : LoewyDiagram R M) {j : ℕ} (a : D.Node j) (b : D.Node (j + 1)) : Prop :=
  ¬ ∃ N : Submodule R M, N ⊓ radicalSeries R M (j + 1) = D.complement b ∧
    N ⊔ radicalSeries R M (j + 1) = D.submodule a

end LoewyDiagram

end Module
