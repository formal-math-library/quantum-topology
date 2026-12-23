import Canon.Soergel.Rouquier.Statements
import Canon.Lemmas.Soergel.TorusAssembly
import Canon.Lemmas.Soergel.Symmetrizer.FullTwist

/-!
# The triply graded homology of the full twist: proof

The theorem of Elias and Hogancamp on the triply graded homology of the full twist on `n`
strands, whose closure is the `(n, n)` torus link. The computation for one word of the full twist
is `Soergel.exists_word_fullTwist`; the passage to every word, the passage from the power series
to the rational function `f_{0ⁿ}`, the vanishing in odd homological degrees and the statements on
the torus braid and its closures are `Soergel.TorusAssembly.fullTwist`.
-/

namespace Soergel

open scoped Manifold

/-- **Elias–Hogancamp, Theorems 1.6 and 4.22.** Let `w` be any braid word representing the full
twist `Δ_n²` on `n` strands. The Rouquier complex of `w` over `ℚ`, in the normalisation of Elias
and Hogancamp, is homotopy equivalent to that of any other word of the full twist. Its triply
graded homology is finite-dimensional in every tridegree; its dimension in the tridegree
`Q^i A^j T^k` is the coefficient of that monomial in the expansion of the rational function
`f_{0ⁿ}(q, a, t)` with `q = Q²`, `a = Q⁻²A`, `t = T²Q⁻²` and `(1 - q)⁻¹ = ∑ q^k`; and it vanishes
in every odd homological degree. Moreover the full twist is the torus braid on `n` strands with
`n` twists, the braid whose closure is the `(n, n)` torus link; and this homology is the triply
graded homology with rational coefficients, defined up to a shift of the three gradings, of every
link that is a closure of this torus braid.

Route: The published proof is an induction over binary sequences from Proposition 4.21 (the rational
functions `f_v`), Proposition 4.12 (reduced complexes), Corollary 4.14 (Markov move next to a
symmetrizer), Proposition 4.20 (the convolution for `C_{v·0}`) and Proposition 2.14 (parity), with
the symmetrizers `K_n` of Proposition 2.18 and Lemma 2.19, taken from Hogancamp's projectors. Here
Proposition 2.18 and Lemma 2.19 are `Soergel.nonempty_kFamily` (existence, triangle, killing of the
`B_i`, absorption of crossings on both sides); Corollary 4.14 is
`Soergel.KFamily.isEvenFree_markov`; Proposition 4.20 is
`Soergel.KFamily.isCone_rouquierEH_word_tensor_block_succ` with the conjugations in the trace
`Soergel.KFamily.nonempty_linearEquiv_HHH_conj`, assembled in
`Soergel.KFamily.torusComplex_append_false`; Proposition 2.14 is
`Soergel.BimoduleComplex.IsCone.isEvenFree_target`; the induction is
`Soergel.KFamily.isEvenFree_torusComplex`, with the arithmetic of Proposition 4.21 on the level of
ranks in `EliasHogancamp.induction_of_rules`; the result for one word is
`Soergel.exists_word_fullTwist`, which gives the ranks as coefficients of the power series
`EliasHogancamp.series`. `Soergel.TorusAssembly.fullTwist` then adds the independence of the word
(`Soergel.TorusAssembly.finrank_HHH_rouquierEH_of_word`, from
`Soergel.homotopyEquivalent_rouquierEH_of_mk_eq`, Rouquier's theorem), the passage to the rational
function `f_{0ⁿ}` (`EliasHogancamp.expansionCoeff_family`), the vanishing in odd degrees
(`Soergel.TorusAssembly.qatCoeff_eq_zero_of_odd`: the series has no odd power of `T`),
`Braid.torusBraid_self` and the closures. Departures: (1) the symmetrizers are not cut out of
Hogancamp's infinite projectors: `K_{n+1}` is built as the cone of a chain map
`q² F(σ_0⁻¹ ⋯ σ_{n-1}⁻¹) ⊗ K_n[y] → F(σ_0 ⋯ σ_{n-1}) ⊗ K_n[y]` obtained by lifting the two-strand
map `Soergel.psiZero` through crossing changes
(`Soergel.exists_chainMap_contractible_soergel_tensor_mcone`, `Soergel.nonempty_kTower`), the
obstructions vanishing because `K_n` has no chain maps to itself of negative homological degree up
to homotopy (`Soergel.nullHom_self_of_isCone`), and the killing of `B_i` on the right is deduced
from that on the left (`Soergel.KTower.contractible_tensor_soergel`); (2) the reduced complexes and
Proposition 4.12 are not used: the complex of a sequence is `Soergel.KFamily.torusComplex`, built
with the symmetrizer itself, its ranks are the coefficients of `EliasHogancamp.unreducedFamily`
(`f_v / (1 - q)` when `v` has a one, `f_v` otherwise), and the strand next to a full twist is
treated by `Soergel.HHH.isEvenFree_extend`, the homology of a complex with one more variable; (3)
the symmetrizer sits on the first strands and the strands of the zeros are added variables, and the
braids are the block twists `Garside.blockTwistWord`, given by the recursion that the induction uses
(a one at the end conjugates by `σ_l ⋯ σ_{l+k-1}`, a zero at the end multiplies by the
Young–Jucys–Murphy braid of the new strand) in place of the shuffle twists of Definition 4.16; for a
zero sequence the braid is the full twist
(`Soergel.Symmetrizer.mk_word_blockTwistWord_replicate_false`); (4) Corollary 4.14 is not deduced
from Hogancamp's computation of the partial trace of `K_n` but from the triangle of `K_{l+1}` and
the second Markov move in its two vertices, with parity
(`Soergel.HHH.isFreeOfParity_markov_of_isCone`); (5) the computation is carried out over every
commutative ring with `0 ≠ 1`, the homology being shown free, so that no splitting over a field is
used. (6) Proposition 4.21 is used in two rings: the family `f_v` of the statement is the one
solution of the three rules among the rational functions (`EliasHogancamp.existsUnique_isFamily`,
from `EliasHogancamp.existsUnique_rules`), while the ranks are computed as coefficients of the
solution `EliasHogancamp.series` of the same rules among the power series in `q` over `ℤ[a, t]`;
`EliasHogancamp.expansionCoeff_family` shows, by induction along the order of the proof of
Proposition 4.21 (`EliasHogancamp.append_induction`), that the power series is the expansion of the
rational function. -/
theorem finrank_HHH_rouquierEH_fullTwist_proved (n : ℕ) (w : List (Fin (n - 1) × Bool))
    (hw : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.garside n ^ 2) :
    (∀ w' : List (Fin (n - 1) × Bool),
        Braid.BraidGroup.mk n (FreeGroup.mk w') = Braid.garside n ^ 2 →
        (rouquierEH ℚ n w).HomotopyEquivalent (rouquierEH ℚ n w')) ∧
      (∀ i j k : ℤ, Module.Finite ℚ (HHH (rouquierEH ℚ n w) i j k) ∧
        (Module.finrank ℚ (HHH (rouquierEH ℚ n w) i j k) : ℚ) =
          HogancampMellit.expansionCoeff (EliasHogancamp.family (List.replicate n false)) i j k) ∧
      (∀ i j k : ℤ, Odd k → Subsingleton (HHH (rouquierEH ℚ n w) i j k)) ∧
      Braid.garside n ^ 2 = Braid.torusBraid n n ∧
      ∀ (m : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
        Braid.IsClosure (Braid.torusBraid n n) L → IsLinkHomology ℚ L (HHH (rouquierEH ℚ n w)) := by
  obtain ⟨w₀, hw₀, h₀⟩ := exists_word_fullTwist ℚ n
  exact TorusAssembly.fullTwist n w₀ hw₀ h₀ w hw

end Soergel
