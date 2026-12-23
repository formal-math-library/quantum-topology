import Canon.Skein.Hecke.RibbonCategory
import Mathlib.Data.ZMod.Basic

namespace Homfly.LabelledFramedPoints

variable {N K : ℕ}

/-- The degree of an object `(D², ℓ, λ)` of `H^{Γ_{N,K}}` modulo `N`: the signed count
`Σ_p ε_p |λ_p|` of the cells of its labels, read by the source as the algebraic number of points
in the expansion.
See more: Blanchet, Hecke algebras, modular categories and 3-manifolds quantum invariants, §2.4,
unnumbered, pdf p. 21.
Catalogue: qt-def-z-n-grading-of-the-verlinde-category-of-sl-n. -/
def degree (α : LabelledFramedPoints N K) : ZMod N :=
  ∑ p, ((α.sign p : ℤ) : ZMod N) * ((α.label p).cells.card : ZMod N)

/-- The homogeneous component of degree `a`: the objects of `H^{Γ_{N,K}}` whose degree modulo `N`
is `a`. The component of degree `0` is the library's form of the objects of the source's
`H^{PSU(N,K)}`.
See more: Blanchet, Hecke algebras, modular categories and 3-manifolds quantum invariants, §2.4,
unnumbered, pdf p. 21.
Catalogue: qt-def-z-n-grading-of-the-verlinde-category-of-sl-n. -/
def component (a : ZMod N) : Set (LabelledFramedPoints N K) :=
  {α | α.degree = a}

end Homfly.LabelledFramedPoints

namespace YoungDiagram

/-- `Γ⁰_{N,K} = {λ ∈ Γ_{N,K} | |λ| ≡ 0 mod N}`: the labels in `Γ_{N,K}` with a number of cells
divisible by `N`.
See more: Blanchet, Hecke algebras, modular categories and 3-manifolds quantum invariants, §2.4,
unnumbered, pdf p. 20.
Catalogue: qt-def-zero-graded-young-diagrams-gamma-0-n-k. -/
def admissibleZero (N K : ℕ) : Set YoungDiagram :=
  {μ | μ ∈ admissible N K ∧ (μ.cells.card : ZMod N) = 0}

end YoungDiagram
