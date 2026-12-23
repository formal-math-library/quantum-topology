import Canon.Lemmas.Links2.EnvelopingAssociator.Brackets
import Canon.Published2.EnvelopingAssociator.Brackets

/-!
# Tests for the twists and exchanges of tensor powers with brackets

* The twist of a word: the words with two and three letters, and the twisted associator.
* The exchange of two factors: the values for two and three factors, the braid group, and the
  R-matrices that a twist makes of the exchanges.
-/

namespace Published2.EnvelopingAssociator.Brackets.Sanity

open UniversalEnvelopingAlgebra SemidirectProduct Braid StrandChord.BraidRep

open scoped TensorProduct

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

section Words

variable (F : (PowerSeries (⨂[k] _ : Fin 2, UniversalEnvelopingAlgebra k g))ˣ)

/-- The word with two letters has the series `F`. -/
theorem wordTwist_two : wordTwist F 2 0 (.of () * .of ()) = F := by
  have h : twoWords 2 0 1 1 = some := funext (by decide)
  change 1 * 1 * seriesPullU k g (twoWords 2 0 1 1) F = F
  rw [h, one_mul, one_mul]
  exact Units.ext (map_pull_some k g F.val)

/-- The word `(+ +) +` has the series `F₁₂ (Δ ⊗ id)(F)`. -/
theorem wordTwist_left_three :
    wordTwist F 3 0 (.of () * .of () * .of ()) =
      Units.map (PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom).toMonoidHom F *
        Units.map (PowerSeries.map (comulAt k g 0).toRingHom).toMonoidHom F := by
  have h1 : twoWords 3 0 1 1 = ![some 0, some 1, none] := funext (by decide)
  have h2 : twoWords 3 0 2 1 = ![some 0, some 0, some 1] := funext (by decide)
  rw [legs_castSuccEmb_two, comulAt_zero_two, ← h1, ← h2]
  change (1 * 1 * seriesPullU k g (twoWords 3 0 1 1) F) * 1 *
    seriesPullU k g (twoWords 3 0 2 1) F = _
  rw [one_mul, one_mul, mul_one]
  rfl

/-- The word `+ (+ +)` has the series `F₂₃ (id ⊗ Δ)(F)`. -/
theorem wordTwist_right_three :
    wordTwist F 3 0 (.of () * (.of () * .of ())) =
      Units.map (PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom).toMonoidHom F *
        Units.map (PowerSeries.map (comulAt k g 1).toRingHom).toMonoidHom F := by
  have h1 : twoWords 3 1 1 1 = ![none, some 0, some 1] := funext (by decide)
  have h2 : twoWords 3 0 1 2 = ![some 0, some 1, some 1] := funext (by decide)
  rw [legs_succEmb_two, comulAt_one_two, ← h1, ← h2]
  change 1 * (1 * 1 * seriesPullU k g (twoWords 3 1 1 1) F) *
    seriesPullU k g (twoWords 3 0 1 2) F = _
  rw [one_mul, one_mul, one_mul]
  rfl

/-- The twist by `F` carries `Φ` to the product of the series of `+ (+ +)`, of `Φ` and of the
inverse of the series of `(+ +) +`. -/
theorem twistedAssociator_eq (Φ : PowerSeries (⨂[k] _ : Fin 3, UniversalEnvelopingAlgebra k g)) :
    twistedAssociator k g F⁻¹ Φ = (wordTwist F 3 0 (.of () * (.of () * .of ()))).val * Φ *
      (wordTwist F 3 0 (.of () * .of () * .of ()))⁻¹.val := by
  rw [twistedAssociator_inv, wordTwist_left_three, wordTwist_right_three, mul_inv_rev, ← map_inv,
    ← map_inv, Units.val_mul, Units.val_mul, ← mul_assoc]
  rfl

/-- A letter at the right end of a word with all brackets on the left: the iterated twist. -/
theorem wordTwist_left_succ (n m : ℕ) : wordTwist F n 0 (leftWord (m + 1)) =
    wordTwist F n 0 (leftWord m) * seriesPullU k g (nest n (m + 1)) F :=
  wordTwist_leftWord_succ F n m

end Words

section Exchange

variable {R : (PowerSeries (⨂[k] _ : Fin 2, UniversalEnvelopingAlgebra k g))ˣ}
  {Φ : (PowerSeries (⨂[k] _ : Fin 3, UniversalEnvelopingAlgebra k g))ˣ}

/-- The exchange of the last two of three factors: `(Φ¹³²)⁻¹ R₂₃ Φ`. -/
theorem exchange_three : exchange R Φ 3 1 =
    (Units.map (PowerSeries.map (legs k g
      (Equiv.swap (1 : Fin 3) 2).toEmbedding).toRingHom).toMonoidHom Φ)⁻¹ *
        Units.map (PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom).toMonoidHom R * Φ := by
  have h : cab 3 1 = some := funext (by decide)
  have h1 : ∀ z, seriesPullU k g (some : Fin 3 → Option (Fin 3)) z = z := fun z =>
    Units.ext (map_pull_some k g z.val)
  rw [exchange, h, h1, legs_succEmb_two, legs_eq_pull k g (Equiv.swap (1 : Fin 3) 2).toEmbedding
    ![some 0, some 2, some 1] (by decide)]
  rfl

/-- The exchange of the first two factors is `R`. -/
theorem exchange_zero (h : IsQuasitriangularPair k g R Φ) (n : ℕ) :
    exchange R Φ n 0 = seriesPullU k g (pair n 0) R := by
  have h1 : seriesPullU k g ![some 1, some 2] Φ = 1 := by
    have h2 := h.map_counitAt_eq_one 0
    rw [counitAt_eq_pull, show (fun a : Fin 2 => some ((0 : Fin 3).succAbove a)) =
      ![some 1, some 2] from funext (by decide)] at h2
    exact Units.ext h2
  have h3 : seriesPullU k g ![some 2, some 1] Φ = 1 := by
    rw [← seriesPullU_seriesPullU k g ![some 1, some 2] ![some 1, some 0] (by decide), h1, map_one]
  have h4 : seriesPullU k g (some : Fin 2 → Option (Fin 2)) R = R :=
    Units.ext (map_pull_some k g R.val)
  rw [exchange, ← seriesPullU_seriesPullU k g ![some 1, some 2] (pair n 0) (fun a => by
    unfold pair cab; split_ifs <;> first | omega | rfl)]
  refine congrArg _ ?_
  rw [map_mul, map_mul, map_inv, h1, mul_one,
    seriesPullU_seriesPullU k g _ _ (c := ![some 2, some 1]) (by decide), h3, inv_one, one_mul,
    seriesPullU_seriesPullU k g _ _ (c := some) (by decide), h4]

/-- The exchanges of a quasitriangular pair are an action of the braid group: the generator `σ_i`
acts by the exchange, followed by the transposition of the factors `i` and `i + 1`. -/
theorem exists_braidGroup_hom (h : IsQuasitriangularPair k g R Φ) (n : ℕ) :
    ∃ ρ : BraidGroup n →* (PowerSeries (⨂[k] _ : Fin n, UniversalEnvelopingAlgebra k g))ˣ
      ⋊[seriesPermAut k g (Fin n)] Equiv.Perm (Fin n),
      ∀ i, ρ (BraidGroup.σ i) = inr (BraidGroup.adjSwap n i) * inl (exchange R Φ n i) :=
  ⟨BraidGroup.lift (generator R Φ n) (generator_comm h.invariant_rMatrix h.invariant)
    h.generator_braid, BraidGroup.lift_σ _ _ _⟩

/-- If the twist by `F` carries `Φ` to `1`, then the series of `F` for the word with all brackets on
the left turns the exchanges into the R-matrix `F₂₁ R F⁻¹` on the two factors. -/
theorem conj_exchange {F : (PowerSeries (⨂[k] _ : Fin 2, UniversalEnvelopingAlgebra k g))ˣ} {m : ℕ}
    (hF : seriesPullU k g (![some 1] : Fin 1 → Option (Fin 2)) F = 1)
    (hJ : twistedAssociator k g F⁻¹ Φ.val = 1)
    (hΦ : ∀ d, PowerSeries.coeff d Φ.val ∈ invariants k g 3)
    (hR : ∀ d, PowerSeries.coeff d R.val ∈ invariants k g 2)
    (hsymm : seriesPullU k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) R = R)
    (i : Fin (m + 1 - 1)) :
    (inl (wordTwist F (m + 1) 0 (leftWord m)) * (inr (BraidGroup.adjSwap (m + 1) i) *
        inl (exchange R Φ (m + 1) i)) * (inl (wordTwist F (m + 1) 0 (leftWord m)))⁻¹ :
      (PowerSeries (⨂[k] _ : Fin (m + 1), UniversalEnvelopingAlgebra k g))ˣ
        ⋊[seriesPermAut k g (Fin (m + 1))] Equiv.Perm (Fin (m + 1))) =
      inr (BraidGroup.adjSwap (m + 1) i) * inl (seriesPullU k g (pair (m + 1) i)
        (seriesPullU k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) F * R * F⁻¹)) :=
  conj_wordTwist_generator hF hJ hΦ hR hsymm i

end Exchange

end Published2.EnvelopingAssociator.Brackets.Sanity
