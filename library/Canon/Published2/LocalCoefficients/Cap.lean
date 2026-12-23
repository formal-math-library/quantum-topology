import Canon.Lemmas.Links2.LocalCoefficients.Cap
import Canon.Published2.LocalCoefficients.Chains
import Canon.Published2.LocalCoefficients.Cochains

/-!
# The cap product with local coefficients

A cochain with coefficients in a system `L` and a chain with coefficients in a system `M` on the
same space have a cap product, a chain with coefficients in `L ⊗ M`.  The cochain is evaluated on
the back face of each simplex of the chain, and the front face is kept.

## Main definition

* `Published2.LocalCoefficients.cap L M h`: the cap product of `q`-cochains with `n`-chains, for
  `p + q = n`.
-/

universe u v w w'

noncomputable section

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]

/-- The **cap product** of cochains and chains with local coefficients.  For a `q`-cochain `c` with
coefficients in `L` and a singular simplex `σ` of dimension `n = p + q` with the coefficient `b` in
`M`, the product `c ∩ b σ` is the front `p`-face of `σ`, spanned by the vertices `0, …, p`, with the
coefficient `c(σ') ⊗ b`; here `σ'` is the back `q`-face, spanned by the vertices `p, …, n`, and the
value `c(σ')` is transported from the vertex `p` to the vertex `0` inside `σ`.

See more: fnop-foundations-four-manifolds p.135
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.75.
See more: Sun, An elementary proof of Poincaré duality with local coefficients, arXiv:1709.00569, §2.5
(Cap Products); Friedl, Algebraic topology I-VI
Convention: the cochain is evaluated on the back face, as in both sources; the first has modules over the fundamental group in place of systems of local coefficients, the second constant coefficients. -/
def cap (L : LocalSystem.{u, v, w} R X) (M : LocalSystem.{u, v, w'} R X) {p q n : ℕ}
    (h : p + q = n) : Cochain L q →ₗ[R] Chain M n →ₗ[R] Chain (tensor L M) p :=
  evaluate L M (simplexMap fun i => ⟨i, by omega⟩) (simplexMap fun i => ⟨p + i, by omega⟩)

end Published2.LocalCoefficients
