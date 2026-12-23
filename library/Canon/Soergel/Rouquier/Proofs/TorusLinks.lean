import Canon.Soergel.Rouquier.Statements
import Canon.Lemmas.Soergel.MarkovHM
import Canon.Lemmas.Soergel.Symmetrizer.BlockCrossing

/-!
# The triply graded homology of the torus links: proofs

The theorem of Hogancamp and Mellit on the triply graded homology of the braid `X_{m,n}`, whose
closure is the torus link `T(m, n)`, and of the torus braid `(σ_1 ⋯ σ_{m-1})ⁿ`. The computation
for one word of `X_{m,n}` is `Soergel.exists_word_blockCrossing`; the passage to every word, the
vanishing in odd homological degrees, the identity for `p(0ᵐ, 0ⁿ)` and the closures are
`Soergel.TorusAssembly.blockCrossing`; the passage to the torus braid is
`Soergel.TorusAssembly.torusBraid_of_blockCrossing`.
-/

namespace Soergel

open scoped Manifold

/-- Freeness, finiteness and the rank of an abelian group as a module over the integers do not
depend on the structure of module: if they hold for some structure, they hold for the canonical
one. -/
theorem free_finite_finrank_toIntModule {M : Type} [AddCommGroup M] {iM : Module ℤ M} {c : ℚ}
    (h : @Module.Free ℤ M _ _ iM ∧ @Module.Finite ℤ M _ _ iM ∧
      (@Module.finrank ℤ M _ _ iM : ℚ) = c) :
    @Module.Free ℤ M _ _ (AddCommGroup.toIntModule M) ∧
      @Module.Finite ℤ M _ _ (AddCommGroup.toIntModule M) ∧
      (@Module.finrank ℤ M _ _ (AddCommGroup.toIntModule M) : ℚ) = c := by
  obtain rfl : iM = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  exact h

/-- **The homology of the braid `X_{m,n}` over the integers, for one word**: the case `k = ℤ` of
`Soergel.exists_word_blockCrossing`, for the canonical structure of module over the integers on
the homology groups. -/
theorem exists_word_blockCrossing_int (m n : ℕ) :
    ∃ w₀ : List (Fin (m + n - 1) × Bool),
      Braid.BraidGroup.mk (m + n) (FreeGroup.mk w₀) = Braid.blockCrossing m n ∧
      ∀ i j k : ℤ, Module.Free ℤ (HHH (rouquierHM ℤ (m + n) w₀) i j k) ∧
        Module.Finite ℤ (HHH (rouquierHM ℤ (m + n) w₀) i j k) ∧
        (Module.finrank ℤ (HHH (rouquierHM ℤ (m + n) w₀) i j k) : ℚ) =
          HogancampMellit.expansionCoeff
            (HogancampMellit.poly (List.replicate m false) (List.replicate n false)) i j k := by
  obtain ⟨w₀, hw₀, h₀⟩ := exists_word_blockCrossing ℤ m n
  exact ⟨w₀, hw₀, fun i j k => free_finite_finrank_toIntModule (h₀ i j k)⟩

/-- **Hogancamp–Mellit, Theorem 1.2 and Corollary 1.4** (Theorem 1.6 for the pair `(0ᵐ, 0ⁿ)`).
Let `w` be any braid word representing the braid `X_{m,n}` on `m + n` strands, whose closure is
the torus link `T(m, n)`. The triply graded homology of its Rouquier complex over `ℤ`, in the
normalisation of Hogancamp and Mellit, is in every tridegree a free `ℤ`-module of finite rank; its
rank in the tridegree `Q^i A^j T^k` is the coefficient of that monomial in the expansion of
`p(0ᵐ, 0ⁿ)` with `q = Q²`, `a = AQ⁻²`, `t = T²Q⁻²` and `(1 - q)⁻¹ = ∑ q^k`; it vanishes in every
odd homological degree; for `m, n ≥ 1`, `p(0ᵐ, 0ⁿ) = (1 - q)⁻¹ p(10ᵐ⁻¹, 10ⁿ⁻¹)`, where `q` is the
image of the variable `X 0` in the field of rational functions; and this homology is the triply
graded homology with integer coefficients, defined up to a shift of the three gradings, of every
link that is a closure of the braid `X_{m,n}`.

Route: the published proof is Theorem 3.5, an induction over the pairs of binary sequences (in the
order of the proof of Lemma 3.4) on the complexes `C(v, w)` of §3.2.2, through Lemma 3.6 (from
(2.5b)), Lemmas 3.7 and 3.8 (a Markov move and the absorption (2.5a)), Lemma 3.9 (from (2.5c)), the
base case (from (2.4)) and Case 0 (tensoring with `K_1`), with the complexes `K_l` and their
properties (2.5a)–(2.5c) quoted from [Hog18] and the Markov moves (2.2), (2.3) from the literature;
Theorems 1.2 and 1.6 and Corollary 1.4 are the case of the pair `(0ᵐ, 0ⁿ)`.

Here the induction is `Soergel.KFamily.isEvenFree_hmPair`, with the arithmetic of Definition 3.3 on
the level of ranks in `HogancampMellit.induction_of_rules`. Its rules are
`Soergel.KFamily.isEvenFree_hmPair_nil_left` and `Soergel.KFamily.isEvenFree_hmPair_nil_right` (base
case), `Soergel.KFamily.isEvenFree_hmPair_append_true_append_true` (Lemma 3.6),
`Soergel.KFamily.sim_hmPair_append_false_append_true` (Lemma 3.7),
`Soergel.KFamily.sim_hmPair_append_true_append_false` (Lemma 3.8),
`Soergel.KFamily.isEvenFree_hmPair_append_false_append_false` (Lemma 3.9 with the parity argument of
Case 4) and `Soergel.KFamily.sim_hmPair_replicate_false` (Case 0). They are derived from the moves
`Soergel.KFamily.hmMoves` between the complexes `Soergel.KFamily.hmComplex`, which are the Markov
moves (2.2) and (2.3) next to a symmetrizer (`Soergel.KFamily.hmMoves_conj`,
`Soergel.KFamily.hmMoves_free`), (2.4) (`Soergel.KFamily.hmMoves_strand`), (2.5a)
(`Soergel.KFamily.hmMoves_absorb`), (2.5b) (`Soergel.KFamily.hmMoves_shift`) and (2.5c)
(`Soergel.KFamily.hmMoves_grow`), and from identities between the braids of the words
`Garside.hmWord` (`Soergel.Symmetrizer.hmWordIdentities`).

The result for one word of `X_{m,n}` is `Soergel.exists_word_blockCrossing`.
`Soergel.TorusAssembly.blockCrossing` then adds the independence of the word
(`Soergel.homotopyEquivalent_rouquierHM_of_mk_eq`, Rouquier's theorem), the vanishing in odd degrees
(`HogancampMellit.expansionCoeff_eq_zero_of_not_even`: the expansion has no odd power of `T`), the
identity (3.8) (`HogancampMellit.poly_replicate_succ`) and the closures
(`Soergel.TorusAssembly.isLinkHomology_HHH_rouquierHM`).

Departures:

1. The complexes `K_l` are not taken from [Hog18]: they are the symmetrizers of
   `Soergel.nonempty_kFamily`, constructed in this library for the theorem of Elias and Hogancamp as
   iterated cones; they are not reduced (the symmetrizer on one strand is the polynomial ring,
   `Soergel.KFamily.hmMoves_one`), so for a pair with `l ≥ 1` ones the ranks of `C(v, w)` are the
   coefficients of `p(v, w) / (1 - q)` (`HogancampMellit.unreduced`), Lemma 3.6 for `l = 0` becomes
   the rule of a new strand
   (`Soergel.KFamily.isEvenFree_hmPair_append_true_append_true_of_count_eq_zero`), and Case 0 needs
   no appeal to Proposition 4.12 of [EH19].
2. The properties (2.5b) and (2.5c) are proved on the level of homology, under the parity hypothesis
   that the induction supplies, and not as homotopy equivalences: (2.5b) from the triangle of
   `K_{l+1}` and the Markov move (2.3) in its two vertices
   (`Soergel.KFamily.isFreeOfParity_markov`), (2.5c) from the same triangle, in which `K_{l+1}` is
   the cone of a map from `q² K_l` to `K_l` with the next strand wrapped once around it
   (`Soergel.KFamily.isCone_rouquierEH_word_tensor_block_succ`,
   `Soergel.KFamily.isFreeOfParity_rouquierEH_word_wrap_tensor_block`); accordingly the induction
   proves that the homology of `HH(C(v, w))` is free of finite rank in every tridegree and zero in
   odd homological degrees, with the ranks of the statement (`Soergel.HHH.IsEvenFree`), and not that
   `HH(C(v, w))` is homotopy equivalent to a complex with zero differential.
3. The picture is the mirror image of that of the source: the symmetrizer sits on the first `l`
   strands, the other strands being added variables, and `C(v, w)` is `Soergel.KFamily.hmPair`, the
   Rouquier complex of the one word `Garside.hmWord v w` (the crossing of the two cables of the
   zeros, then the two shuffle braids) tensored with the symmetrizer; conjugation (2.2) is used only
   for braids without the crossing between the symmetrized and the remaining strands; the Markov
   move followed by the absorption of crossings in Lemmas 3.7 and 3.8 is
   `Soergel.KFamily.hmMoves_top` and `Soergel.KFamily.hmMoves_bot`; the word of the pair `(0ⁿ, 0ᵐ)`
   is a word of `X_{m,n}` (`Soergel.Symmetrizer.mk_word_hmWord_replicate_false`), and
   `p(0ⁿ, 0ᵐ) = p(0ᵐ, 0ⁿ)` (`HogancampMellit.poly_comm`).
4. The base case is read off from the Hochschild cohomology of the polynomial ring
   (`Soergel.HHH.finrank_regular_eq_expansionCoeff`) instead of repeated use of (2.4).
5. The computation is carried out over every commutative ring with `0 ≠ 1` and specialised to `ℤ`
   (`Soergel.exists_word_blockCrossing_int`). -/
theorem finrank_HHH_rouquierHM_blockCrossing_proved (m n : ℕ)
    (w : List (Fin (m + n - 1) × Bool))
    (hw : Braid.BraidGroup.mk (m + n) (FreeGroup.mk w) = Braid.blockCrossing m n) :
    (∀ i j k : ℤ, Module.Free ℤ (HHH (rouquierHM ℤ (m + n) w) i j k) ∧
        Module.Finite ℤ (HHH (rouquierHM ℤ (m + n) w) i j k) ∧
        (Module.finrank ℤ (HHH (rouquierHM ℤ (m + n) w) i j k) : ℚ) =
          HogancampMellit.expansionCoeff
            (HogancampMellit.poly (List.replicate m false) (List.replicate n false)) i j k) ∧
      (∀ i j k : ℤ, Odd k → Subsingleton (HHH (rouquierHM ℤ (m + n) w) i j k)) ∧
      (1 ≤ m → 1 ≤ n → HogancampMellit.poly (List.replicate m false) (List.replicate n false) =
        (1 - algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))
          (MvPolynomial.X 0))⁻¹ *
          HogancampMellit.poly (true :: List.replicate (m - 1) false)
            (true :: List.replicate (n - 1) false)) ∧
      ∀ (c : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) c),
        Braid.IsClosure (Braid.blockCrossing m n) L →
          IsLinkHomology ℤ L (HHH (rouquierHM ℤ (m + n) w)) := by
  obtain ⟨w₀, hw₀, h₀⟩ := exists_word_blockCrossing_int m n
  exact TorusAssembly.blockCrossing m n w₀ hw₀ h₀ w hw

/-- **Hogancamp–Mellit, Theorem 1.2, for the braid `(σ_1 ⋯ σ_{m-1})ⁿ`.** Let `m ≥ 1` and let `w`
be any braid word representing the torus braid on `m` strands with `n` twists. The triply graded
homology of its Rouquier complex over `ℤ`, in the normalisation of Hogancamp and Mellit and
without any further shift, is in every tridegree a free `ℤ`-module of finite rank, and its rank
in the tridegree `Q^i A^j T^k` is the coefficient of that monomial in the expansion of
`p(0ᵐ, 0ⁿ)` with `q = Q²`, `a = AQ⁻²`, `t = T²Q⁻²` and `(1 - q)⁻¹ = ∑ q^k`. Moreover, for
`n ≥ 1`, `p(0ᵐ, 0ⁿ) = (1 - q)⁻¹ p(10ᵐ⁻¹, 10ⁿ⁻¹)`, where `q` is the image of the variable `X 0`
in the field of rational functions.

Route: the source proves Theorem 1.2 through the braid `X_{m,n}` on `m + n` strands (Theorem 3.5 for
the pair `(0ᵐ, 0ⁿ)`); the torus link is also the closure of the torus braid `(σ_1 ⋯ σ_{m-1})ⁿ`
(§1.2.1), and the homologies of two braids with the same closure are related by the Markov moves
(2.2), (2.3) and the normalisation of §2.3.4.

Here the homology of one word of `X_{m,n}` over `ℤ` is `Soergel.exists_word_blockCrossing_int`, the
case `k = ℤ` of `Soergel.exists_word_blockCrossing`, whose route is described at the theorem on the
braid `X_{m,n}` above: the induction `Soergel.KFamily.isEvenFree_hmPair` of Hogancamp and Mellit
over the pairs of binary sequences, run with the symmetrizers of `Soergel.nonempty_kFamily` in place
of the complexes `K_l` of [Hog18].

The passage to the torus braid is `Soergel.TorusAssembly.torusBraid_of_blockCrossing`: the braid
`X_{m,n}` and the torus braid on `m` strands with `n` twists are Markov equivalent
(`Braid.markovEquiv_blockCrossing_torusBraid`), the homology in the normalisation of Hogancamp and
Mellit is unchanged by conjugation and by a positive stabilisation and is shifted by `Q⁻⁴AT` by a
negative one (`Soergel.HHH.exists_shift_rouquierHM_of_markovEquiv`), and the exponent sums `m n` and
`(m - 1) n` of the two braids exceed their numbers of strands by the same amount, so that no shift
remains (`Soergel.HHH.nonempty_linearEquiv_rouquierHM_blockCrossing_torusBraid`).
`Soergel.TorusAssembly.torusBraid` then adds the independence of the word
(`Soergel.homotopyEquivalent_rouquierHM_of_mk_eq`, Rouquier's theorem) and the identity (3.8)
(`HogancampMellit.poly_replicate_succ`). -/
theorem finrank_HHH_rouquierHM_torusBraid_proved (m n : ℕ) (hm : 1 ≤ m)
    (w : List (Fin (m - 1) × Bool))
    (hw : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.torusBraid m n) :
    (∀ i j k : ℤ, Module.Free ℤ (HHH (rouquierHM ℤ m w) i j k) ∧
        Module.Finite ℤ (HHH (rouquierHM ℤ m w) i j k) ∧
        (Module.finrank ℤ (HHH (rouquierHM ℤ m w) i j k) : ℚ) =
          HogancampMellit.expansionCoeff
            (HogancampMellit.poly (List.replicate m false) (List.replicate n false)) i j k) ∧
      (1 ≤ n → HogancampMellit.poly (List.replicate m false) (List.replicate n false) =
        (1 - algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))
          (MvPolynomial.X 0))⁻¹ *
          HogancampMellit.poly (true :: List.replicate (m - 1) false)
            (true :: List.replicate (n - 1) false)) := by
  obtain ⟨w₀, hw₀, h₀⟩ := exists_word_blockCrossing_int m n
  exact TorusAssembly.torusBraid m n hm w hw
    (TorusAssembly.torusBraid_of_blockCrossing hm n w₀ hw₀ _ h₀ w hw) w hw

end Soergel
