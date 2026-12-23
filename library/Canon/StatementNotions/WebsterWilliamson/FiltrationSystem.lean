import Canon.Lemmas.StatementNotions.WebsterWilliamson.HypercohomologyExact
import Canon.StatementNotions.WebsterWilliamson.BraidSystem
import Canon.StatementNotions.WebsterWilliamson.FiltrationSpectralSequence
import Canon.StatementNotions.WebsterWilliamson.WeightsSystem
import Canon.StatementNotions.WebsterWilliamson.WeilWeights

/-!
# Weight filtrations and the geometric invariant

A shifted perverse complex on the stack of a closed braid has a weight filtration. The spectral
sequence of the filtration for hypercohomology is the chromatographic spectral sequence of Webster
and Williamson. For the sheaf of the braid, its pages are the geometric invariants of the closure.

## Main definitions

* `WebsterWilliamson.Weil.WeightFiltration K`: the weight filtrations of `K`.
* `WebsterWilliamson.Weil.WeightFiltration.spectralSequence`: the chromatographic spectral sequence.
* `WebsterWilliamson.Weil.WeightFiltration.page`: the geometric invariants `KMᵢ`.
-/

open CategoryTheory Limits

noncomputable section

namespace WebsterWilliamson.Weil

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {Fq : Type} [Field Fq] [Fintype Fq] {F : Type}
  [Field F] [Algebra Fq F] [IsAlgClosure Fq F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : Fq)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The weight filtrations of a shifted perverse complex `K`: the finite increasing filtrations `W`
of `K` whose graded pieces `W i / W (i - 1)` are pure of weight `i`, and are perverse after the shift
that makes `K` perverse.

See more: webster-williamson-geometric-construction-colored p.11
See more: webster-williamson-geometric-construction-colored p.13
See more: webster-williamson-geometric-construction-colored p.20
Convention: the complex is shifted perverse, as for a closed braid, and the filtration is the weight filtration of the perverse sheaf, which is one of the weight filtrations of the complex; it is given by all quotients `W j / W i`, with functorial distinguished triangles, and `W ⊤` is `K` up to isomorphism. -/
def WeightFiltration (K : RationalComplex (braidStack w Fq) F E) : Type 1 :=
  {W : Triangulated.SpectralObject (RationalComplex (braidStack w Fq) F E) EInt //
    Nonempty (W.quotient (bot_le : ⊥ ≤ ⊤) ≅ K) ∧
    (∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
      ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤))) ∧
    (∃ d : ℤ, IsPerverse (K⟦d⟧) ∧ ∀ i, IsPerverse ((W.graded i)⟦d⟧)) ∧
    ∀ i, IsPure i (W.graded i)}

/-- The complexes `W j / W i` of a weight filtration `W`, with their distinguished triangles. -/
def WeightFiltration.toSpectralObject {K : RationalComplex (braidStack w Fq) F E}
    (W : WeightFiltration K) :
    Triangulated.SpectralObject (RationalComplex (braidStack w Fq) F E) EInt :=
  W.1

/-- The chromatographic spectral sequence of a complex with a weight filtration `W`: the spectral
sequence of the filtration for hypercohomology, with
`E₁ ^ (p, q) = H ^ (p + q) (W (-p) / W (-p - 1))`.

See more: webster-williamson-geometric-construction-colored p.13 -/
def WeightFiltration.spectralSequence {K : RationalComplex (braidStack w Fq) F E}
    (W : WeightFiltration K) :
    CohomologicalSpectralSequence (Rep.{1} (AlgebraicClosure ℚ_[ℓ]) (Multiplicative ℤ)) 1 :=
  letI := Functor.ShiftSequence.tautological (hypercohomology (braidStack w Fq) F E 0) ℤ
  (W.1.mapHomologicalFunctor (hypercohomology _ F E 0)).spectralSequence
    Abelian.SpectralObject.coreE₁

/-- The geometric invariant `KMᵢ` of the closure of a braid word, with all colours one: the page `i`
of the chromatographic spectral sequence of the sheaf `F_L`. The part with the indices `j`, `k` and
`l` is a subquotient of the part of weight `j - k` of `H ^ (j - l) (W l / W (l - 1))`.

See more: webster-williamson-geometric-construction-colored p.13
See more: webster-williamson-geometric-construction-colored p.14
See more: webster-williamson-geometric-construction-colored p.16 -/
def WeightFiltration.page {r : SquareRoot E Fq} (W : WeightFiltration (braidSheaf w F r))
    (i j k l : ℤ) (hi : 1 ≤ i := by lia) : ModuleCat.{1} (AlgebraicClosure ℚ_[ℓ]) :=
  (weightFunctor (Nat.card Fq) (j - k)).obj ((W.spectralSequence.page i).X (-l, j))

end WebsterWilliamson.Weil
