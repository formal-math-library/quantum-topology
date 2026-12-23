import Canon.Braid.ExponentSum
import Canon.Braid.LabelledClosure
import Canon.Homfly.Coloured
import Canon.Homfly.HalfPowerExpansion
import Canon.Soergel.HochschildHomology
import Canon.Soergel.RouquierEK
import Canon.Soergel.Singular.Hochschild
import Canon.StatementNotions.WebsterWilliamson.Adic.DiagramSheaf
import Canon.StatementNotions.WebsterWilliamson.Adic.WeightFiltration

/-!
# Coloured HOMFLY-PT homology of Webster and Williamson

The coloured triply graded homology of closable coloured braids is an invariant of the coloured
closure up to a shift, and its Euler characteristic is the coloured HOMFLY-PT invariant of
exterior powers up to normalisation.  With all colours one the geometric invariant is the triply
graded homology of Khovanov.
-/

namespace Soergel.Singular

open scoped Manifold

/-- **Invariance of coloured triply graded homology.**  Let two closable coloured braid words,
with positive colours, have as closures oriented links that are isotopic component by component,
corresponding components having the same colour.  Then the coloured homologies over a field of
characteristic zero agree after one shift of the three gradings.

Catalogue: qt-thm-w-websterwilliamson-coloured-geometric-homfly-pt-h
Convention: H(β) in the form WW give it on p.25, cohomology of HH*(F(β)) termwise, equal there to the geometric invariant; F(β) the tensor product of crossing bimodule complexes (p.22-25); any field of characteristic 0; degrees (homological, weight, Hochschild), cohomological = weight − Hochschild.
First proved or stated (we believe): Webster, Williamson (2009), A geometric construction of colored HOMFLYPT homology. -/
theorem exists_shift_colouredHomology_of_isotopicB (k : Type) [Field k] [CharZero k]
    {n n' m : ℕ} {μ : Fin n → ℕ} {μ' : Fin n' → ℕ} (hμ : ∀ s, 1 ≤ μ s) (hμ' : ∀ s, 1 ≤ μ' s)
    (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool))
    (h : endColours w μ = μ) (h' : endColours w' μ' = μ')
    (f : Fin m → Fin n) (f' : Fin m → Fin n')
    (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : Braid.IsLabelledClosure w f L) (hL' : Braid.IsLabelledClosure w' f' L')
    (hiso : L.IsotopicB L') (hcol : ∀ c, μ (f c) = μ' (f' c)) :
    ∃ a b c : ℤ, ∀ i j l : ℤ,
      Nonempty (colouredHomology k μ' w' h' i j l ≃ₗ[k]
        colouredHomology k μ w h (i + a) (j + b) (l + c)) :=
  sorry

/-- **The Euler characteristic of coloured triply graded homology is the coloured HOMFLY-PT
invariant.**  There is one substitution of signed monomials in `q ^ (1/2)` and `a` for `q` and
`t`, the same for all coloured links, with the following property.  Let a closable coloured braid
word with positive colours close to the link `L`, and let `P` be the unreduced coloured HOMFLY-PT
invariant of `L` with framing zero, the component of colour `r` coloured by the `r`-th exterior
power.  Then the homology over `ℚ` of the word has a graded Euler characteristic `χ`, a Laurent
series in `q` over the Laurent polynomials in `t`, and the substituted `χ` is a sign times a
monomial times the expansion of `P`.  In this normalisation of `P` the unknot of colour `r₀`, the
closure of the trivial braid on one strand, has the value
`∏ (a q ^ (1 - r) - a⁻¹ q ^ (r - 1)) / (q ^ r - q ^ (-r))` over `1 ≤ r ≤ r₀`.

Catalogue: qt-thm-w-euler-characteristic-of-websterwilliamson-colour
Convention: H in the form WW give it on p.25, cohomology of termwise HH of F(β), equal there to the geometric one (F(β) from crossing bimodule complexes, p.22-25); unshifted: the sign and monomial absorb the shift; i homological; P is `Homfly.IsColouredHomfly` at one-column diagrams, v = q^(1/2).
First proved or stated (we believe): Webster, Williamson (2009), A geometric construction of colored HOMFLYPT homology. -/
theorem exists_substitution_colouredEulerSeries_eq_colouredHomfly :
    (∃ qImage tImage : ℤˣ × ℤ × ℤ, ∀ (n m : ℕ) (μ : Fin n → ℕ),
      (∀ s, 1 ≤ μ s) → ∀ (w : List (Fin (n - 1) × Bool)) (h : endColours w μ = μ)
        (f : Fin m → Fin n) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
        Braid.IsLabelledClosure w f L →
          ∃ (W : (Fin m → YoungDiagram) → Homfly.AQField)
            (χ : LaurentSeries (LaurentPolynomial ℤ)) (S : LaurentSeries (RatFunc ℚ)),
            Homfly.IsColouredHomfly L W ∧ IsColouredEulerSeries ℚ μ w h χ ∧
              Homfly.IsMonomialSubstitution qImage tImage χ S ∧
              ∃ (ε : ℤˣ) (s t : ℤ),
                S = HahnSeries.single t (((ε : ℤ) : RatFunc ℚ) * RatFunc.X ^ s) *
                  Homfly.halfPowerExpansion
                    (W fun c => YoungDiagram.ofRowLens (List.replicate (μ (f c)) 1)
                      (List.pairwise_replicate_of_refl).sortedGE)) ∧
    ∀ (r₀ : ℕ) (U : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      1 ≤ r₀ → Braid.IsLabelledClosure (n := 1) [] id U →
        ∀ W : (Fin 1 → YoungDiagram) → Homfly.AQField, Homfly.IsColouredHomfly U W →
          W (fun _ => YoungDiagram.ofRowLens (List.replicate r₀ 1)
              (List.pairwise_replicate_of_refl).sortedGE) =
            ∏ r ∈ Finset.Icc 1 r₀,
              ((Homfly.AQField.a : Homfly.AQField) *
                    (Homfly.AQField.q : Homfly.AQField) ^ (1 - (r : ℤ)) -
                  (Homfly.AQField.a : Homfly.AQField)⁻¹ *
                    (Homfly.AQField.q : Homfly.AQField) ^ ((r : ℤ) - 1)) /
                ((Homfly.AQField.q : Homfly.AQField) ^ (r : ℤ) -
                  (Homfly.AQField.q : Homfly.AQField) ^ (-(r : ℤ))) :=
  sorry

open WebsterWilliamson in
/-- **The uncoloured geometric invariant is triply graded homology.**  Let `w` be a braid word on
`n` strands with the exponent sum `e`, and let `F_L` be the sheaf of Webster and Williamson for the
closed braid of `w`, with all labels one, over a finite field and with coefficients in the algebraic
closure of the `ℓ`-adic numbers, for a square root `r` of the number of elements of the finite field
in a finite extension `E` of the `ℓ`-adic numbers.
Then `F_L` has a weight filtration as a shifted perverse sheaf, and for every such filtration the
geometric invariant of Webster and Williamson, the second page of the chromatographic spectral
sequence, is Khovanov's triply graded homology: the cohomology of the complex of Hochschild
homologies of the terms of the Rouquier complex of `w`.  The part with the indices `j`, `k` and `l`
is that of Hochschild degree `-k`, polynomial degree `j + k - e` and cohomological degree `-l`.

Catalogue: qt-thm-w-websterwilliamson-the-uncoloured-geometric-invar
Convention: page 2 is the homology of the hypercohomology of the terms of the weight complex (p.14); the diagram form of WW (p.8, p.15), equal to the convolution over B (p.18); σ is j_* as on p.25, so naming j_! as σ replaces both words by mirrors; `j`, `k`, `l` are the indices of p.16.
First proved or stated (we believe): Webster, Williamson (2008), A geometric model for Hochschild homology of Soergel bimodules; completed in Webster, Williamson (2009), A geometric construction of colored HOMFLYPT homology. -/
theorem colouredHomology_one_equiv_tripleHomology {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (Fq F : Type) [Field Fq] [Fintype Fq] [Field F] [Algebra Fq F] [IsAlgClosure Fq F] (ℓ : ℕ)
    [Fact ℓ.Prime] [NeZero (ℓ : Fq)] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
    [FiniteDimensional ℚ_[ℓ] E] (r : SquareRoot E Fq) :
    Nonempty (Adic.WeightFiltration (Adic.diagramSheaf F (uncolouredClosure w) r)) ∧
      ∀ (W : Adic.WeightFiltration (Adic.diagramSheaf F (uncolouredClosure w) r)) (j k l : ℤ),
        Nonempty (W.page 2 j k l one_le_two ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
          tripleHomology (rouquierEK (AlgebraicClosure ℚ_[ℓ]) n w) (-k)
            (j + k - Multiplicative.toAdd
              (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))) (-l)) :=
  sorry

end Soergel.Singular
