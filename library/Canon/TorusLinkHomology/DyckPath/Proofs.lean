import Canon.TorusLinkHomology.DyckPath.Statements
import Canon.Lemmas.Soergel.MellitAssembly
import Canon.Lemmas.Soergel.MarkovHM
import Canon.Lemmas.Soergel.Symmetrizer.BlockCrossing
import Canon.Lemmas.TorusLinkHomology.DyckFormula

/-!
# Mellit's formula for the homology of the torus knots: proof

The triply graded homology of the composite of `m` rotations on `n` strands, for coprime `m` and
`n`, as a sum over the `(m, n)`-Dyck paths. The homology of one word of the braid `X_{n,m}` is
given by the recursion of Hogancamp and Mellit (`Soergel.exists_word_blockCrossing`), Markov
moves carry it to the composite of rotations
(`Soergel.TorusAssembly.prod_reverse_pow_of_blockCrossing`), the recursion is solved as a sum
over Dyck paths (`RationalDyck.poly_replicate_eq_sum_dyckPaths`), and
`Soergel.TorusAssembly.rotationPow` passes to Mellit's normalisation of the homology.
-/

namespace Soergel

attribute [local instance 10] NormMulClass.toNoZeroDivisors

/-- **Mellit, Theorem 3.1.** Let `m` and `n` be coprime positive integers and let `w` be a word
that represents the braid `(σ_{n-1} ⋯ σ_1) ^ m` on `n` strands. Every graded piece of the triply
graded homology of the Rouquier complex of `w`, in Mellit's normalisation, has finite dimension,
and its dimension in degree `(i, j, k)` is the coefficient of `Q ^ i * A ^ j * T ^ k` in
`1 / (1 - q) * ∑ π, q ^ area π * t ^ (h₊ π - (m - 1) (n - 1) / 2) * ∏ v, (1 + a * t ^ (-k v))`,
the sum over the `(m, n)`-Dyck paths `π` and the product over the outer vertices `v` of `π`
other than the one farthest from the diagonal; moreover `k v` is also the number of horizontal
steps of `π` that the line through `v` parallel to the diagonal crosses.

Route: The published proof evaluates the homology by the transformation rules A), C), D), BE) of
its Section 2.2 for the colourings of a line, starting from the colouring of Section 2.3 for the
torus knot; it matches the Dyck paths with the sequences of choices in rule BE) and then compares
the exponents. What it cites is, in this library: that the Rouquier complex depends only on the
braid, `Soergel.homotopyEquivalent_rouquierHM_of_mk_eq`, and the behaviour of the homology under
Markov moves, `Soergel.HHH.exists_shift_rouquierHM_of_markovEquiv`; the complexes `K_l`,
`Soergel.nonempty_kFamily`, with the properties (i), `Soergel.KFamily.hmMoves_absorb`, and (ii),
`Soergel.KFamily.hmMoves_shift`; Lemma 1.1, `Soergel.KFamily.hmMoves_grow`; the rules A), C), D)
and BE), `Soergel.KFamily.isEvenFree_hmPair_append_true_append_true`,
`Soergel.KFamily.sim_hmPair_append_false_append_true`,
`Soergel.KFamily.sim_hmPair_append_true_append_false` and
`Soergel.KFamily.isEvenFree_hmPair_append_false_append_false`; the Dyck paths as the sequences of
choices, `RationalDyck.poly_replicate_eq_sum_dyckSets` with
`RationalDyck.image_levelSet_dyckPaths` and `RationalDyck.levelSet_injOn`; and the identity between
`h₊`, the numbers `k` and `(m - 1) (n - 1) / 2`, `RationalDyck.hPlus_add_sum_kLine`. Departures:
(1) the rules are not proved for the complexes of the colourings but for those of the pairs of
binary sequences of Hogancamp and Mellit (Torus link homology, Theorem 3.5), by the induction
`Soergel.KFamily.isEvenFree_hmPair`; so `Soergel.exists_word_blockCrossing` gives the ranks of the
homology of a word of the braid `X_{n,m}` on `n + m` strands as the coefficients of `p(0ⁿ, 0ᵐ)`,
which is `p(0ᵐ, 0ⁿ)` by `HogancampMellit.poly_comm`; (2) in place of Section 2.3,
`Soergel.TorusAssembly.prod_reverse_pow_of_blockCrossing` carries these ranks by Markov moves to
the composite of `m` rotations on `n` strands; (3) the source compares the sums of the numbers `k`
over the outer and over the inner vertices by counting signs, while here the powers of `t` cancel
step by step in `RationalDyck.prod_stepWeight_eq`; the result is
`RationalDyck.poly_replicate_eq_sum_dyckPaths`, which writes `p(0ᵐ, 0ⁿ)` as `(1 + a) / (1 - q)`
times the sum over the Dyck paths; (4) the homology so far is that with respect to all the
variables, as in Hogancamp and Mellit; Mellit's has one exterior direction less, and
`Soergel.TorusAssembly.rotationPow` passes to it, which takes off the factor `1 + a`
(`Soergel.BimoduleComplex.nonempty_linearEquiv_HHH_prod_mellitHHH`, which applies by
`Soergel.lact_eq_ract_rouquierHM`); (5) the clause on the horizontal steps, which the source states
without proof, is `RationalDyck.Path.kLine_eq_card_horizontal`. -/
theorem finrank_mellitHHH_rotation_pow_proved (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : Nat.Coprime m n) (w : List (Fin (n - 1) × Bool))
    (hw : Braid.BraidGroup.mk n (FreeGroup.mk w) =
      ((List.finRange (n - 1)).reverse.map Braid.BraidGroup.σ).prod ^ m)
    (i j k : ℤ) :
    (Module.Finite ℚ (mellitHHH (rouquierHM ℚ n w) i j k) ∧
      (Module.finrank ℚ (mellitHHH (rouquierHM ℚ n w) i j k) : ℚ) =
        HogancampMellit.expansionCoeff
          ((1 - algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))
                (MvPolynomial.X 0))⁻¹ *
            ∑ π ∈ RationalDyck.dyckPaths m n,
              algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))
                  (MvPolynomial.X 0) ^ RationalDyck.area m n π *
                algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))
                  (MvPolynomial.X 1) ^
                    ((RationalDyck.hPlus m n π : ℤ) - (((m - 1) * (n - 1) / 2 : ℕ) : ℤ)) *
                ∏ v ∈ RationalDyck.vStar m n π,
                  (1 + algebraMap (MvPolynomial (Fin 3) ℚ)
                        (FractionRing (MvPolynomial (Fin 3) ℚ)) (MvPolynomial.X 2) *
                      algebraMap (MvPolynomial (Fin 3) ℚ)
                        (FractionRing (MvPolynomial (Fin 3) ℚ)) (MvPolynomial.X 1) ^
                          (-(RationalDyck.kLine m n π v : ℤ))))
          i j k) ∧
      ∀ π ∈ RationalDyck.dyckPaths m n, ∀ v ∈ RationalDyck.vStar m n π,
        RationalDyck.kLine m n π v =
          ((Finset.range π.length).filter fun s =>
            π[s]? = some (1, 0) ∧
              (m : ℤ) * ((π.take (s + 1)).sum.2 : ℤ) - (n : ℤ) * ((π.take (s + 1)).sum.1 : ℤ) <
                  (m : ℤ) * (v.2 : ℤ) - (n : ℤ) * (v.1 : ℤ) ∧
                (m : ℤ) * (v.2 : ℤ) - (n : ℤ) * (v.1 : ℤ) <
                  (m : ℤ) * ((π.take s).sum.2 : ℤ) - (n : ℤ) * ((π.take s).sum.1 : ℤ)).card := by
  obtain ⟨w₀, hw₀, h₀⟩ := exists_word_blockCrossing ℚ n m
  refine TorusAssembly.rotationPow m n hm hn hmn _
    (RationalDyck.poly_replicate_eq_sum_dyckPaths hm hn hmn) w hw (fun i j k => ?_) w hw i j k
  have h := TorusAssembly.prod_reverse_pow_of_blockCrossing ℚ hn m w₀ hw₀ _
    (fun i j l => (h₀ i j l).2) w hw i j k
  refine ⟨h.1, h.2.trans ?_⟩
  rw [HogancampMellit.poly_comm]
  rw [HogancampMellit.count_true_replicate_false, HogancampMellit.count_true_replicate_false]

end Soergel
