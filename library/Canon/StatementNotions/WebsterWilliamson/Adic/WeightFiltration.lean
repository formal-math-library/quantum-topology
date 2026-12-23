import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.HypercohomologyExact
import Canon.StatementNotions.WebsterWilliamson.Adic.Perverse
import Canon.StatementNotions.WebsterWilliamson.Adic.Weights
import Canon.StatementNotions.WebsterWilliamson.FilteredObject
import Canon.StatementNotions.WebsterWilliamson.WeilWeights

/-!
# Weight filtrations and the chromatographic spectral sequence

The graded pieces of a weight filtration of a complex are pure. The spectral sequence of the
filtration for hypercohomology is the chromatographic spectral sequence of Webster and Williamson.
For the sheaf of a link diagram with the weight filtration of a perverse sheaf, its pages are the
geometric invariants of the link.

## Main definitions

* `WebsterWilliamson.Adic.PureFiltration K`: the filtrations of `K` with pure graded pieces.
* `WebsterWilliamson.Adic.PureFiltration.spectralSequence`: the chromatographic spectral sequence.
* `WebsterWilliamson.Adic.PureFiltration.page`: its pages with their three gradings.
* `WebsterWilliamson.Adic.WeightFiltration K`: the weight filtrations of a shifted perverse sheaf `K`.
-/

open CategoryTheory Limits

noncomputable section

namespace WebsterWilliamson.Adic

variable {Fq : Type} [Field Fq] [Fintype Fq] {S : QuotientStack Fq} [S.IsAlgebraic] {F : Type}
  [Field F] [Algebra Fq F] [IsAlgClosure Fq F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : Fq)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The finite increasing filtrations `W` of a complex `K` whose graded pieces `W i / W (i - 1)` are
pure of weight `i`. Such a filtration is given by all quotients `W j / W i` of its steps, with
functorial distinguished triangles. The weight of a graded piece is its weight as a complex. -/
structure PureFiltration (K : RationalComplex S F E) extends
    Triangulated.SpectralObject (RationalComplex S F E) EInt where
  /-- The last step of the filtration is `K`. -/
  iso : toSpectralObject.quotient (bot_le : ⊥ ≤ ⊤) ≅ K
  /-- The filtration is finite. -/
  finite : ∃ a b : ℤ, (∀ i ≤ a, IsZero (toSpectralObject.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
    ∀ i ≥ b, IsZero (toSpectralObject.quotient (le_top : (i : EInt) ≤ ⊤))
  /-- The graded pieces are pure. -/
  isPure (i : ℤ) : IsPure i (toSpectralObject.graded i)

namespace PureFiltration

variable {K : RationalComplex S F E} (W : PureFiltration K)

/-- The filtration `W` consists of perverse sheaves: one shift makes all quotients `W j / W i` of its
steps perverse, and so the complex `K = W ⊤ / W ⊥`. After the shift, `W` is a filtration of a perverse
sheaf in the abelian category of perverse sheaves. -/
def IsPerverse : Prop :=
  ∃ d : ℤ, ∀ ⦃i j : EInt⦄ (h : i ≤ j), Adic.IsPerverse ((W.quotient h)⟦d⟧)

/-- The chromatographic spectral sequence of a complex with a filtration `W`: the spectral
sequence of the filtration for hypercohomology, with
`E₁ ^ (p, q) = H ^ (p + q) (W (-p) / W (-p - 1))`.

See more: webster-williamson-geometric-construction-colored p.13
See more: webster-williamson-geometric-construction-colored p.12 -/
def spectralSequence :
    CohomologicalSpectralSequence (Rep.{1} (AlgebraicClosure ℚ_[ℓ]) (Multiplicative ℤ)) 1 :=
  (filtrationSpectralSequence W.toSpectralObject W.finite (hypercohomology S F E 0)).1

/-- The page `i` of the chromatographic spectral sequence with its three gradings. The part with the
indices `j`, `k` and `l` is a subquotient of the part of weight `j - k` of
`H ^ (j - l) (W l / W (l - 1))`. For the sheaf of a link diagram this is the geometric invariant `KMᵢ`
of the link.

See more: webster-williamson-geometric-construction-colored p.16
See more: webster-williamson-geometric-construction-colored p.13
See more: webster-williamson-geometric-construction-colored p.14 -/
def page (i j k l : ℤ) (hi : 1 ≤ i := by lia) : ModuleCat.{1} (AlgebraicClosure ℚ_[ℓ]) :=
  (weightFunctor (Nat.card Fq) (j - k)).obj ((W.spectralSequence.page i).X (-l, j))

end PureFiltration

/-- The weight filtrations of a shifted perverse sheaf `K`: the finite increasing filtrations `W` of
`K` by perverse sheaves, after one shift, whose graded pieces `W i / W (i - 1)` are pure of weight
`i`. The sheaves of link diagrams have them.

The number of a graded piece is its weight as a complex. If `K⟦d⟧` is perverse, the weight filtration
of this perverse sheaf is the same one, with `d` added to the numbers
(`FurtherNotions.WebsterWilliamson.exists_isTermwiseWeightFiltration`,
`FurtherNotions.WebsterWilliamson.IsTermwiseWeightFiltration.exists_weightFiltration`).

Page 13 of the source also has weight filtrations of complexes that are not shifted perverse sheaves.
They depend on a choice, links do not need them, and they are not treated here.

See more: webster-williamson-geometric-construction-colored p.11
See more: webster-williamson-geometric-construction-colored p.10
See more: webster-williamson-geometric-construction-colored p.15 -/
structure WeightFiltration (K : RationalComplex S F E) extends PureFiltration K where
  /-- The filtration consists of perverse sheaves, after one shift. -/
  isPerverse : toPureFiltration.IsPerverse

end WebsterWilliamson.Adic
