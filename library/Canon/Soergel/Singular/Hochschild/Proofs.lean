import Canon.Lemmas.Soergel.Coloured.Stabilisation
import Canon.Lemmas.Soergel.Singular.Uncoloured
import Canon.Soergel.Singular.Hochschild.Statements

/-!
# Coloured HOMFLY-PT homology of Webster and Williamson: proofs

The invariance is reduced to the cable, as in the source: the complex of a coloured word is that of
its cable restricted to the invariants of the blocks.  With all colours one the word is its own
cable.
-/

noncomputable section

namespace Soergel.Singular

open scoped Manifold

/-- **Invariance of coloured triply graded homology.**

Route: the complex of a coloured word is that of its cable restricted to the invariants of the
blocks (the cabling lemma, with restriction of scalars for induction), which reduces the moves to
the cable: `Soergel.Singular.isCableModel` and `Soergel.Singular.hasCabledSeries`; the braid moves
for colours one are `Soergel.colouredSeries_eq_of_mk_eq`; the sliding of blocks and the passage to
invariants (the abelianisation lemma) are `Soergel.htpyEquiv_blockBimodule_tensor_cableBraid` and
`Soergel.rightFree_blockBimodule_cableBlock`; stabilisation is `Soergel.seriesRel_stabilisation`,
where a full twist of the strands of the cable is left and absorbed by the bimodule of their block
(`Soergel.HHH.nonempty_linearEquiv_word_append_of_isDescent`); termwise Hochschild homology is
compared by `Soergel.nonempty_termwiseHomology_equiv_tripleHomology`; Markov's theorem is
`Braid.lMarkovEquiv_of_isotopic_closedBraids`.

Departures: no sheaves or weights are used, all is algebra of bimodules; the induction that the
source leaves to the reader is carried out by splitting one strand off a crossing, where the
composite of the two smaller crossings retracts strictly onto the crossing
(`Soergel.Singular.isStrictRetract_hi`, `Soergel.Singular.Split.isStrictRetract_lo`) and
endomorphisms of an invertible complex linear over the block invariants are scalars
(`Soergel.exists_htpy_smul_id_of_blockLinear`); instead of taking invariants of the symmetric group
the cable series is divided by the Poincaré polynomial of the blocks, and since only dimensions are
compared, the source's uniqueness of equivariant structures is not needed; invariance comes through
labelled Markov equivalence rather than the Reidemeister moves of a diagram. -/
theorem exists_shift_colouredHomology_of_isotopicB_proved (k : Type) [Field k] [CharZero k]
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
  exists_shift_colouredHomology_of_hasCabledSeries (blockMoves k) (hasCabledSeries k μ hμ w h)
    (hasCabledSeries k μ' hμ' w' h') f f' L L' hL hL' hiso hcol

end Soergel.Singular
