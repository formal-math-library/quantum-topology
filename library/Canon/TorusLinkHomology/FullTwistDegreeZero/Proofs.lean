import Canon.TorusLinkHomology.FullTwistDegreeZero.Statements
import Canon.Lemmas.Soergel.TorusAssembly
import Canon.Lemmas.Soergel.Symmetrizer.FullTwist

/-!
# The Hochschild degree zero homology of the full twist: proof

The closed formula of Elias and Hogancamp for the part in Hochschild degree zero of the triply
graded homology of the full twist, from the computation of the whole homology for one word
(`Soergel.exists_word_fullTwist`) and the identity between the series `f_{0ⁿ}` at `a = 0` and the
series `∑_σ t ^ (a σ + b σ) * q ^ (c σ)` (`Soergel.TorusAssembly.zeroFullTwist`).
-/

namespace EliasHogancamp

/-- **Elias–Hogancamp, Theorem 1.9.** Let `w` be a braid word on `n` strands that represents the
full twist `Δ_n²`, and take its Rouquier complex over `ℚ[x_1, …, x_n]` in the normalisation of
Elias and Hogancamp. In Hochschild degree zero, every trigraded part of its triply graded homology
is finite-dimensional over `ℚ`, and the dimension of the part of internal degree `i` and
homological degree `k` is the coefficient of `Q ^ i * T ^ k` in the series
`∑_σ t ^ (a σ + b σ) * q ^ (c σ)` over all functions `σ : {1, …, n} → ℕ`, written in the variables
`q = Q²` and `t = T²Q⁻²`. Here `a σ = ∑_{m ≥ 0} C(|σ⁻¹(m)|, 2)`, `b σ` counts the pairs `l < l'`
with `σ l' = σ l + 1`, and `c σ = ∑ l, σ l`; the series is the power series in `q` whose
coefficient of `q ^ d` is the sum of `t ^ (a σ + b σ)` over the `σ` with `c σ = d`, and `t` is the
variable `X 1`.

Route: the published proof takes Theorem 1.6, by which the series of the homology of the full twist
is `f_{0ⁿ}`, and derives the closed formula in its Section 5.3: it iterates Lemma 5.9, the alternate
recursion of Proposition 5.5 at `a = 0` together with Proposition 5.6. Here Theorem 1.6 for one word
of the full twist is `Soergel.exists_word_fullTwist`, with the ranks as coefficients of the power
series `EliasHogancamp.series` that solves the rules of Proposition 4.21.
`Soergel.TorusAssembly.finrank_HHH_rouquierEH_of_word` carries it to every word (the route of the
proof of Theorems 1.6 and 4.22, in the proofs on the triply graded homology of Rouquier complexes,
lists that computation and its departures), and `Soergel.TorusAssembly.zeroFullTwist` restricts it
to Hochschild degree zero, with `EliasHogancamp.DegreeZeroFamily.qatCoeff_series_replicate_false`
for the coefficients in the gradings `Q`, `T`. Departure: the alternate recursion (Propositions 5.5
and 5.6, Lemma 5.9) is not used. The rules of Proposition 4.21 at `a = 0` are solved directly: for a
binary sequence `v` the sum of monomials over the lists of naturals that vanish exactly at the ones
of `v`, `EliasHogancamp.DegreeZero.zeroFamily`, obeys them, and they have one solution,
`EliasHogancamp.eq_of_rules`. So `EliasHogancamp.DegreeZero.coeff_replicate_false_of_recursion` and
`EliasHogancamp.DegreeZeroFamily.map_series_replicate_false` give
`f_{0ⁿ}(q, 0, t) = ∑_σ t ^ (a σ + b σ) * q ^ (c σ)`. The statistics of a function are compared with
those of its list of values in `EliasHogancamp.DegreeZeroFamily.finsum_choose_card_fiber_eq_listA`
and `EliasHogancamp.DegreeZeroFamily.card_pairs_succ_eq_listB`. -/
theorem finrank_HHH_zero_fullTwist_proved (n : ℕ) (w : List (Fin (n - 1) × Bool))
    (hw : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.garside n ^ 2) (i k : ℤ) :
    Module.Finite ℚ (Soergel.HHH (Soergel.rouquierEH ℚ n w) i 0 k) ∧
      (Module.finrank ℚ (Soergel.HHH (Soergel.rouquierEH ℚ n w) i 0 k) : ℤ) =
        qatCoeff
          (PowerSeries.mk fun d => ∑ σ ∈ Finset.Nat.antidiagonalTuple n d,
            MvPolynomial.X 1 ^
              ((∑ᶠ m : ℕ, (Finset.univ.filter fun l => σ l = m).card.choose 2) +
                (Finset.univ.filter fun p : Fin n × Fin n =>
                  p.1 < p.2 ∧ σ p.2 = σ p.1 + 1).card))
          i 0 k := by
  obtain ⟨w₀, hw₀, h₀⟩ := Soergel.exists_word_fullTwist ℚ n
  exact Soergel.TorusAssembly.zeroFullTwist n w₀ hw₀ h₀ w hw i k

end EliasHogancamp
