/-
Tests of the iterated twist.
-/
import Canon.Lie.LegPair
import Canon.Lemmas.Lie.Cabling.Pull
import Canon.Lemmas.Lie.LegPair
import Canon.Published3.LieAlgebra.IteratedTwist

/-!
# Tests for the iterated twist

* For a twist, `F^(1) = 1`, `F^(2) = F` and `F^(3) = F₁₂ (Δ ⊗ id)(F)`.
* If the twisted Hopf algebra is coassociative again, `F^(3)` is also `F₂₃ (id ⊗ Δ)(F)`.
* To first order the iterated twist is the sum of the `t_{ij}` with `i < j` (`coeff_iteratedTwist`).
* For an abelian Lie algebra the exponential series of a tensor is such a twist, and its iterated
  twist is the exponential series of this sum (`iteratedTwist_exp`).
-/

namespace Published3.IteratedTwistSanity

open UniversalEnvelopingAlgebra
open scoped TensorProduct

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]
  {F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}

/-- On one factor the iterated twist is `1`. -/
theorem iteratedTwist_one (h : PowerSeries.map (counitAt k g 0).toRingHom F.val = 1) :
    iteratedTwist F 1 = 1 := by
  have h1 : (Fin.snoc (fun _ : Fin 0 => some 0) (some 1) : Fin 1 → Option (Fin 2)) =
      fun a => some ((0 : Fin 2).succAbove a) := funext (by decide)
  rw [iteratedTwist, iteratedTwist, map_one, one_mul, h1]
  exact Units.ext h

/-- On two factors the iterated twist is the twist itself. -/
theorem iteratedTwist_two (h : PowerSeries.map (counitAt k g 0).toRingHom F.val = 1) :
    iteratedTwist F 2 = F := by
  have h1 : (Fin.snoc (fun _ : Fin 1 => some 0) (some 1) : Fin 2 → Option (Fin 2)) = some :=
    funext (by decide)
  rw [iteratedTwist, iteratedTwist_one h, map_one, one_mul, h1]
  exact Units.ext (map_pull_some k g F.val)

/-- On three factors the iterated twist is `F₁₂ (Δ ⊗ id)(F)`. -/
theorem iteratedTwist_three (h : PowerSeries.map (counitAt k g 0).toRingHom F.val = 1) :
    (iteratedTwist F 3).val = PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom F.val *
      PowerSeries.map (comulAt k g 0).toRingHom F.val := by
  have h1 : (Fin.snoc (fun _ : Fin 2 => some 0) (some 1) : Fin 3 → Option (Fin 2)) =
      ![some 0, some 0, some 1] := funext (by decide)
  have h2 : (Fin.snoc some none : Fin 3 → Option (Fin 2)) = ![some 0, some 1, none] :=
    funext (by decide)
  rw [iteratedTwist, iteratedTwist_two h, h1, h2, Units.val_mul, val_seriesPullU, val_seriesPullU,
    legs_castSuccEmb_two, comulAt_zero_two]

/-- If the twist keeps the trivial associator, the iterated twist on three factors is also
`F₂₃ (id ⊗ Δ)(F)`. -/
theorem iteratedTwist_three_eq (h : PowerSeries.map (counitAt k g 0).toRingHom F.val = 1)
    (hF : twistedAssociator k g F⁻¹ 1 = 1) :
    (iteratedTwist F 3).val = PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom F.val *
      PowerSeries.map (comulAt k g 1).toRingHom F.val := by
  have h1 : ∀ φ : (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →ₐ[k]
      ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g,
      PowerSeries.map φ.toRingHom (F⁻¹).val * PowerSeries.map φ.toRingHom F.val = 1 := by
    intro φ
    rw [← map_mul, Units.inv_mul, map_one]
  rw [twistedAssociator, inv_inv, mul_one] at hF
  rw [iteratedTwist_three h]
  calc _ = PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom F.val *
        PowerSeries.map (comulAt k g 1).toRingHom F.val *
        PowerSeries.map (comulAt k g 0).toRingHom (F⁻¹).val *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (F⁻¹).val *
        (PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom F.val *
          PowerSeries.map (comulAt k g 0).toRingHom F.val) := by rw [hF, one_mul]
    _ = _ := by
      rw [mul_assoc _ (PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (F⁻¹).val),
        ← mul_assoc (PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (F⁻¹).val), h1, one_mul,
        mul_assoc, h1, mul_one]

/-- The tensor powers of the enveloping algebra of an abelian Lie algebra are commutative. -/
theorem commute_of_isLieAbelian [IsLieAbelian g] {n : ℕ}
    (a b : ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) : Commute a b := by
  have key : ∀ b, (∀ i x, Commute (legAt k g (Fin n) i x) b) → ∀ a, Commute a b := fun b h a => by
    have h1 := mem_of_forall_legAt k g (Subalgebra.centralizer k {b}) (fun i x => by
      rw [Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      exact (h i x).eq.symm) a
    rw [Subalgebra.mem_centralizer_iff] at h1
    exact (h1 b rfl).symm
  refine key b (fun i x => (key _ (fun j y => ?_) b).symm) a
  rcases eq_or_ne j i with rfl | h
  · have h1 := legAt_lie k g (Fin n) j y x
    rw [trivial_lie_zero, map_zero] at h1
    exact sub_eq_zero.1 h1.symm
  · exact legAt_commute k g (Fin n) h y x

/-- The image of `t_{ij}` under the cabling map along `f` is the sum of all `t_{ab}` with `f a = i`
and `f b = j`. -/
theorem pull_legPair {m n : ℕ} (f : Fin n → Option (Fin m)) (i j : Fin m) (t : g ⊗[k] g) :
    pull k g f (legPair k g m i j t) =
      ∑ a with f a = some i, ∑ b with f b = some j, legPair k g n a b t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [legPair_tmul, map_mul, ← legAt_fin, ← legAt_fin, pull_legAt, pull_legAt, Finset.sum_mul_sum]
    simp only [legPair_tmul, legAt_fin]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, Finset.sum_add_distrib]

/-- The sum of `t` in the factors `i` and `j`, over all `i < j`, when a factor is added. -/
theorem pull_sum_legPair (n : ℕ) (t : g ⊗[k] g) :
    pull k g (Fin.snoc some none) (∑ j : Fin n, ∑ i ∈ Finset.Iio j, legPair k g n i j t) +
        pull k g (Fin.snoc (fun _ : Fin n => some 0) (some 1)) (legPair k g 2 0 1 t) =
      ∑ j, ∑ i ∈ Finset.Iio j, legPair k g (n + 1) i j t := by
  rw [Fin.sum_univ_castSucc, Fin.Iio_last_eq_map, Finset.sum_map, pull_legPair]
  congr 1
  · simp [← Fin.map_castSuccEmb_Iio, pull_legPair, Finset.sum_filter, Fin.sum_univ_castSucc]
  · simp [Finset.sum_filter, Fin.sum_univ_castSucc]

/-- **Value to first order.**  If `F = 1 + ℏ t + …` with `t` in `g ⊗ g`, then the coefficient of `ℏ`
in the iterated twist is the sum of `t` in the factors `i` and `j`, over all `i < j`. -/
theorem coeff_iteratedTwist {t : g ⊗[k] g} (h0 : PowerSeries.coeff 0 F.val = 1)
    (h1 : PowerSeries.coeff 1 F.val = legPair k g 2 0 1 t) (n : ℕ) :
    PowerSeries.coeff 0 (iteratedTwist F n).val = 1 ∧ PowerSeries.coeff 1 (iteratedTwist F n).val =
      ∑ j, ∑ i ∈ Finset.Iio j, legPair k g n i j t := by
  induction n with
  | zero => exact ⟨PowerSeries.coeff_zero_one, by simp [iteratedTwist, PowerSeries.coeff_one]⟩
  | succ n ih =>
    rw [iteratedTwist, Units.val_mul, val_seriesPullU, val_seriesPullU, ← pull_sum_legPair, ← ih.2,
      ← h1]
    have h2 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
    refine ⟨?_, ?_⟩
    · simp [PowerSeries.coeff_mul, PowerSeries.coeff_map, ih.1, h0,
        -PowerSeries.coeff_zero_eq_constantCoeff]
    · simp [PowerSeries.coeff_mul, PowerSeries.coeff_map, ih.1, h0, h2, add_comm,
        -PowerSeries.coeff_zero_eq_constantCoeff]

/-- **Example.**  For a tensor `t` over an abelian Lie algebra `g` the series `exp (ℏ t / 2)` is a
twist that keeps the trivial associator.  Its iterated twist is the exponential series of the sum of
`t` in the factors `i` and `j`, over all `i < j`. -/
theorem iteratedTwist_exp [Algebra ℚ k] [IsLieAbelian g] (t : g ⊗[k] g) :
    ∃ F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ,
      F.val = expHalf k g t ∧ PowerSeries.map (counitAt k g 0).toRingHom F.val = 1 ∧
      twistedAssociator k g F⁻¹ 1 = 1 ∧ ∀ n, (iteratedTwist F n).val =
        PowerSeries.halfExp k (∑ j, ∑ i ∈ Finset.Iio j, legPair k g n i j t) := by
  refine ⟨⟨_, _, expHalf_mul_neg k g t, expHalf_neg_mul k g t⟩, rfl, ?_, ?_, fun n => ?_⟩
  · change PowerSeries.map _ (expHalf k g t) = 1
    rw [expHalf_eq_halfExp, PowerSeries.map_halfExp, counitAt_eq_pull, pull_legPair,
      Finset.filter_false_of_mem fun a _ => by decide +revert, Finset.sum_empty,
      PowerSeries.halfExp_zero]
  · rw [twistedAssociator_inv, mul_one]
    change PowerSeries.map _ (expHalf k g t) * PowerSeries.map _ (expHalf k g t) *
      PowerSeries.map _ (expHalf k g (-t)) * PowerSeries.map _ (expHalf k g (-t)) = 1
    simp only [expHalf_eq_halfExp, PowerSeries.map_halfExp,
      ← PowerSeries.halfExp_add k (commute_of_isLieAbelian _ _), map_neg, legs_apply_legPair,
      comulAt_zero_apply_legPair, comulAt_one_apply_legPair]
    change PowerSeries.halfExp k (legPair k g 3 1 2 t +
      (legPair k g 3 0 1 t + legPair k g 3 0 2 t) +
      -(legPair k g 3 0 2 t + legPair k g 3 1 2 t) + -legPair k g 3 0 1 t) = 1
    rw [← PowerSeries.halfExp_zero k]
    congr 1
    abel
  · induction n with
    | zero => exact (PowerSeries.halfExp_zero k).symm
    | succ n ih =>
      rw [iteratedTwist, Units.val_mul, val_seriesPullU, val_seriesPullU, ih, ← pull_sum_legPair,
        PowerSeries.halfExp_add k (commute_of_isLieAbelian _ _)]
      exact congrArg₂ (· * ·) (PowerSeries.map_halfExp k _ _) (PowerSeries.map_halfExp k _ _)

end Published3.IteratedTwistSanity
