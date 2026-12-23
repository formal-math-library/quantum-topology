import Canon.Topology.Knot.FiniteType.ChordDiagram.Symbol
import Mathlib.GroupTheory.Nilpotent

noncomputable section

/-- A product `(x₁ - 1)(x₂ - 1) ⋯ (x_s - 1) y` in the group ring `ℤ[G]` (the source: `G = P_∞`),
given by its factors; its length is `s`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.6.6, unnumbered
(within the proof of Proposition 12.6.6).
Catalogue: qt-def-length-and-degree-of-a-product-x1-1-xs-1-y. -/
structure AugmentationProduct (G : Type*) [Group G] where
  /-- The length `s`: the number of factors `xᵢ - 1`. -/
  length : ℕ
  /-- The elements `x₁, …, x_s`. -/
  factor : Fin length → G
  /-- The last factor `y`. -/
  tail : G

namespace AugmentationProduct

variable {G : Type*} [Group G] (p : AugmentationProduct G)

/-- The element `(x₁ - 1) ⋯ (x_s - 1) y` of `ℤ[G]`, the factors in the order of their indices.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.6.6, unnumbered
(within the proof of Proposition 12.6.6).
Catalogue: qt-def-length-and-degree-of-a-product-x1-1-xs-1-y. -/
def value : MonoidAlgebra ℤ G :=
  (List.ofFn fun i => MonoidAlgebra.single (p.factor i) (1 : ℤ) - 1).prod *
    MonoidAlgebra.single p.tail 1

/-- The product has degree `d`: `xᵢ ∈ γ_{dᵢ} G` for some `dᵢ ≥ 1` with `∑ dᵢ = d`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.6.6, unnumbered
(within the proof of Proposition 12.6.6).
Catalogue: qt-def-length-and-degree-of-a-product-x1-1-xs-1-y. -/
def IsOfDegree (d : ℕ) : Prop :=
  ∃ e : Fin p.length → ℕ,
    (∀ i, 1 ≤ e i ∧ p.factor i ∈ (⊤ : Subgroup G).lowerCentralSeries (e i - 1)) ∧ ∑ i, e i = d

/-- The exact degree: the largest `d` for which the product has degree `d`, in `ℕ∞` (`⊤` when
some `xᵢ` lies in every `γ_d G`, e.g. `xᵢ = 1`).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.6.6, unnumbered
(within the proof of Proposition 12.6.6).
Catalogue: qt-def-exact-degree-of-a-product. -/
def exactDegree : ℕ∞ := ⨆ (d : ℕ) (_ : p.IsOfDegree d), (d : ℕ∞)

end AugmentationProduct

namespace MonoidAlgebra

variable {G X : Type*} [Group G] (S : G → X)

/-- `r ∈ ℤ[X]` is a relator of order `d` and length `s` relative to `S`:
`r = S((x₁ - 1) ⋯ (x_s - 1) y)` for a product of degree `d` and length `s`, `S` extended linearly
(in the source `S : P_∞ → 𝒦` is the short-circuit closure).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.5.5, unnumbered.
Catalogue: qt-def-relator-of-order-d-and-length-s. -/
def IsRelator (r : MonoidAlgebra ℤ X) (d s : ℕ) : Prop :=
  ∃ p : AugmentationProduct G, p.length = s ∧ p.IsOfDegree d ∧ mapDomain S p.value = r

/-- The exact order of a relator `r`: the largest `d` such that `r` is a relator of order `d`, in
`ℕ∞` (`⊤` for `r = 0`; `0` if `r` is no relator, and `0` is also the genuine value at `S(y)`).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.5.5, unnumbered.
Catalogue: qt-def-exact-order-of-a-relator. -/
def relatorExactOrder (r : MonoidAlgebra ℤ X) : ℕ∞ :=
  ⨆ (d : ℕ) (_ : ∃ s, IsRelator S r d s), (d : ℕ∞)

end MonoidAlgebra
