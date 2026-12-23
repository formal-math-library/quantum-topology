import Canon.Hecke.Tower
import Canon.Lemmas.Links.Hecke.WenzlMatrix

/-!
# Wenzl's representations of the Hecke algebras at a root of unity

For `q = e^{±2πi/r}` the Hecke algebra of type `A` on `n` strands has one representation for each
`(k, r)`-diagram `μ` with `n` cells, on the vector space with a basis indexed by the
`(k, r)`-admissible standard tableaux of shape `μ`. These are the representations of the braid
group that Jones found for `k = 2` and Wenzl for all `k`.

## Main definitions

* `Published.Hecke.wenzlRepresentation k hr hq μ n`: the representation of the diagram `μ`.
* `Published.Hecke.jonesWenzlRepresentation k hr hq n`: the direct sum of the representations of
  all `(k, r)`-diagrams with `n` cells.
-/

noncomputable section

namespace Published.Hecke

open Real Young

variable (k : ℕ) {r : ℕ} {q : ℂ} (hr : 2 < r)
  (hq : q = Complex.exp (2 * π * Complex.I / r) ∨ q = Complex.exp (-(2 * π * Complex.I / r)))

/-- *Wenzl's representation* of the Hecke algebra `H_n(q)` at `q = e^{±2πi/r}` for a diagram `μ`
with `n` cells, on the vector space with a basis indexed by the `(k, r)`-admissible standard
tableaux of shape `μ`. It sends the idempotent generator `e_i` to `E_i = wenzlMatrix k r μ n i`, so
that the generator `T_i = q - (1 + q) e_i`, the image of a generator of the braid group, acts by
`q - (1 + q) E_i`.

See more: flw-two-eigenvalue-problem p.9
Convention: operators are matrices in the basis of tableaux; the source has `2 ≤ k < r` and `μ` a `(k, r)`-diagram with `n` cells, for all other diagrams the space is `0`. -/
def wenzlRepresentation (μ : YoungDiagram) (n : ℕ) :
    HeckeAlgebraB ℂ (q - 1) q n →ₐ[ℂ]
      Matrix (AdmissibleTableau k r μ n) (AdmissibleTableau k r μ n) ℂ :=
  HeckeAlgebraB.lift (q - 1) q
    (fun i => q • 1 - (1 + q) • (wenzlMatrix k r μ n i).map Complex.ofReal)
    (fun _ => wenzlGenerator_mul_self hr _) (fun _ _ h => by exact wenzlGenerator_braid hr hq h)
    (fun _ _ h => by exact wenzlGenerator_comm hr h)

/-- The *Jones–Wenzl representation* of the Hecke algebra `H_n(q)` at `q = e^{±2πi/r}`: the direct
sum of Wenzl's representations of all `(k, r)`-diagrams with `n` cells, as a homomorphism to the
product of the matrix algebras of these diagrams.

See more: flw-two-eigenvalue-problem p.10
Convention: a representation of the Hecke algebra, of which the source takes the restriction to the braid group. -/
def jonesWenzlRepresentation (n : ℕ) :
    HeckeAlgebraB ℂ (q - 1) q n →ₐ[ℂ]
      ∀ μ : {μ : YoungDiagram // μ.IsWenzlDiagram k r ∧ μ.card = n},
        Matrix (AdmissibleTableau k r μ.1 n) (AdmissibleTableau k r μ.1 n) ℂ :=
  AlgHom.pi fun μ => wenzlRepresentation k hr hq μ n

end Published.Hecke

end
