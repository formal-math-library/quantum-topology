/-
Tests for the values of horizontal chord diagrams on a Lie algebra.
-/
import Canon.Lie.InvariantTensor.Sanity
import Canon.Lie.LegPair.Sanity
import Canon.Published2.InvariantTensor.ChordValue

/-!
# Tests for the values of horizontal chord diagrams on a Lie algebra

* The value of a chord and of a diagram; the value is the only homomorphism with these values of
  the chords.
* For the Casimir tensor of a Killing form the value of a chord is the sum `∑ gᵢ ⊗ gᵢ'` over dual
  bases, in the two factors of the chord.
* For `𝔤𝔩₂` the chords `u₁₂` and `u₂₃` have values that do not commute, so these chords do not
  commute; for an abelian Lie algebra all values commute.
* A tensor that is not symmetric gives no values of the chords.
* Every value commutes with the diagonal copy of `g`.
* Series: the coefficients, the value of a diagram as a series, of `exp(u₁₂ / 2)`, and of
  `Φ(u₁₂, u₂₃)` for a series `Φ` in two variables.
-/

namespace Published2.InvariantTensor.ChordValueSanity

open ChordDiagram UniversalEnvelopingAlgebra
open scoped TensorProduct

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g] {t : g ⊗[k] g}

/-- The chord between the strands `i` and `j` has the value `t_ij`. -/
theorem chordValue_chord (ht : LieAlgebra.IsSymmInvariantTensor k t) {n : ℕ} {i j : Fin n}
    (h : i ≠ j) :
    chordValue ht n (HorizontalAlgebra.chord k i j h) = legPair k g n i j t :=
  HorizontalAlgebra.liftFamily_chord _ _ _ _ i j h

/-- The value of a diagram given by the list of its chords from top to bottom is the product, in
this order, of the values `t_ij` of its chords. -/
theorem chordValue_ofWord (ht : LieAlgebra.IsSymmInvariantTensor k t) {n : ℕ}
    (w : List {p : Fin n × Fin n // p.1 ≠ p.2}) :
    chordValue ht n (HorizontalAlgebra.ofWord k (w.map fun p => Chord.mk p.1.1 p.1.2 p.2)) =
      (w.map fun p => legPair k g n p.1.1 p.1.2 t).prod := by
  rw [HorizontalAlgebra.ofWord, map_list_prod, List.map_map, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun p _ => chordValue_chord ht p.2)

/-- A homomorphism that sends every chord `u_ij` to `t_ij` is the value. -/
theorem eq_chordValue (ht : LieAlgebra.IsSymmInvariantTensor k t) {n : ℕ}
    (f : HorizontalAlgebra k n →ₐ[k] ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)
    (hf : ∀ (i j : Fin n) (h : i ≠ j), f (HorizontalAlgebra.chord k i j h) = legPair k g n i j t) :
    f = chordValue ht n :=
  HorizontalAlgebra.algHom_ext fun c => by
    obtain ⟨i, j, h, rfl⟩ := c.exists_eq_mk
    exact (hf i j h).trans (chordValue_chord ht h).symm

/-- For the Casimir tensor of a nondegenerate Killing form the value of a chord is the sum, over
a basis, of the products of a basis vector in the first factor of the chord and the dual basis
vector in the second one. -/
theorem chordValue_chord_killing {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L]
    [LieAlgebra.IsKilling K L] {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι K L)
    {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    chordValue (LieAlgebra.isSymmInvariantTensor_sum_basis_tmul_killing_dualBasis e) n
        (HorizontalAlgebra.chord K i j h) =
      ∑ a, legι K L n i (e a) * legι K L n j ((killingForm K L).dualBasis
        (LieAlgebra.IsKilling.killingForm_nondegenerate K L) e a) := by
  rw [chordValue_chord, map_sum]
  exact Finset.sum_congr rfl fun a _ => legPair_tmul_eq_legι_mul_legι K L n i j _ _

/-- Every value of horizontal chord diagrams commutes with the diagonal copy of `g`. -/
theorem chordValue_mem_invariants (ht : LieAlgebra.IsSymmInvariantTensor k t) {n : ℕ}
    (x : HorizontalAlgebra k n) : chordValue ht n x ∈ invariants k g n := by
  induction x using HorizontalAlgebra.induction_on with
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | ι c =>
    obtain ⟨i, j, h, rfl⟩ := c.exists_eq_mk
    exact (chordValue_chord ht h).symm ▸ legPair_mem_invariants_of_lie_eq_zero k g n i j ht.2
  | add a b ha hb =>
    rw [map_add]
    exact Subalgebra.add_mem _ ha hb
  | mul a b ha hb =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ ha hb

/-- The coefficient of `ħ ^ d` in the value of a series is the value of its part of degree `d`. -/
theorem coeff_chordSeriesValue (ht : LieAlgebra.IsSymmInvariantTensor k t) {n : ℕ}
    (x : GradedCompletion (HorizontalAlgebra.gradedPart k n)) (d : ℕ) :
    PowerSeries.coeff d (chordSeriesValue ht n x) =
      chordValue ht n (GradedCompletion.component (HorizontalAlgebra.gradedPart k n) d x) :=
  rfl

/-- A diagram with `d` chords, as a series, has the value `ħ ^ d` times its value. -/
theorem chordSeriesValue_ofHomogeneous (ht : LieAlgebra.IsSymmInvariantTensor k t) {n : ℕ}
    (w : List (Chord n)) :
    chordSeriesValue ht n (GradedCompletion.ofHomogeneous (HorizontalAlgebra.gradedPart k n)
        w.length ⟨_, HorizontalAlgebra.ofWord_mem_gradedPart w⟩) =
      PowerSeries.monomial w.length (chordValue ht n (HorizontalAlgebra.ofWord k w)) := by
  ext d
  rw [coeff_chordSeriesValue, GradedCompletion.component_ofHomogeneous, PowerSeries.coeff_monomial]
  split_ifs <;> simp

/-- The series `exp(u₁₂ / 2)` has the value `exp(ħ t / 2)`. -/
theorem chordSeriesValue_exp [Algebra ℚ k] (ht : LieAlgebra.IsSymmInvariantTensor k t)
    (x : GradedCompletion (HorizontalAlgebra.gradedPart k 2))
    (hx : (x : PowerSeries (HorizontalAlgebra k 2)) = Associator.expSeries
      (algebraMap ℚ k 2⁻¹) (HorizontalAlgebra.chord k 0 1 (by decide))) :
    chordSeriesValue ht 2 x = expHalf k g t := by
  ext d
  have h : GradedCompletion.component (HorizontalAlgebra.gradedPart k 2) d x =
      PowerSeries.coeff d (x : PowerSeries (HorizontalAlgebra k 2)) := rfl
  rw [coeff_chordSeriesValue, h, hx, Associator.expSeries, expHalf, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, map_smul, map_pow, chordValue_chord, ← map_pow, ← map_mul, inv_pow,
    mul_comm _⁻¹, ← mul_inv]

/-- For a series `Φ` in two variables the series `Φ(u₁₂, u₂₃)` has the value `Φ(ħ t₁₂, ħ t₂₃)`. -/
theorem chordSeriesValue_eval (ht : LieAlgebra.IsSymmInvariantTensor k t)
    (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) :
    ∃ x : GradedCompletion (HorizontalAlgebra.gradedPart k 3),
      (x : PowerSeries (HorizontalAlgebra k 3)) = Associator.eval Φ
        (HorizontalAlgebra.chord k 0 1 (by decide)) (HorizontalAlgebra.chord k 1 2 (by decide)) ∧
      chordSeriesValue ht 3 x =
        Associator.eval Φ (legPair k g 3 0 1 t) (legPair k g 3 1 2 t) := by
  have h : ∀ d, ∀ y ∈ FreeAlgebra.gradedPart k (Fin 2) d,
      FreeAlgebra.lift k ![HorizontalAlgebra.chord k (0 : Fin 3) 1 (by decide),
        HorizontalAlgebra.chord k 1 2 (by decide)] y ∈ HorizontalAlgebra.gradedPart k 3 d := by
    intro d y hy
    have hy' := Submodule.mem_map_of_mem (f := (FreeAlgebra.lift k
      ![HorizontalAlgebra.chord k (0 : Fin 3) 1 (by decide),
        HorizontalAlgebra.chord k 1 2 (by decide)]).toLinearMap) hy
    rw [FreeAlgebra.gradedPart, Submodule.map_pow, Submodule.map_span] at hy'
    rw [HorizontalAlgebra.gradedPart_eq_pow]
    refine pow_le_pow_left' (Submodule.span_le.2 ?_) d hy'
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [AlgHom.toLinearMap_apply, FreeAlgebra.lift_ι_apply]
    fin_cases x <;> exact Submodule.subset_span ⟨_, rfl⟩
  refine ⟨⟨_, fun d => h d _ (Φ.2 d)⟩, rfl, ?_⟩
  ext d
  refine DFunLike.congr_fun (FreeAlgebra.hom_ext (f := (chordValue ht 3).comp
    (FreeAlgebra.lift k ![HorizontalAlgebra.chord k (0 : Fin 3) 1 (by decide),
      HorizontalAlgebra.chord k 1 2 (by decide)])) (g := FreeAlgebra.lift k
    ![legPair k g 3 0 1 t, legPair k g 3 1 2 t]) (funext fun x => ?_))
    (PowerSeries.coeff d (Φ : PowerSeries (FreeAlgebra k (Fin 2))))
  fin_cases x <;> simp [chordValue_chord]

section Examples

attribute [local instance] LieRing.ofAssociativeRing

/-- For the one-dimensional Lie algebra `ℚ x` with the tensor `x ⊗ x` the value of the chord `u₁₂`
is `x ⊗ x`: the character of the tensor square with the value `1` at both copies of `x` sends it to
`1`. -/
theorem tensorChar_chordValue_chord
    (ht : LieAlgebra.IsSymmInvariantTensor ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)))
    (hχ : ∀ _ : Fin 2, ∀ x y : ℚ, (LinearMap.id : ℚ →ₗ[ℚ] ℚ) ⁅x, y⁆ = 0) :
    tensorChar 2 (fun _ => (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) hχ
      (chordValue ht 2 (HorizontalAlgebra.chord ℚ 0 1 (by decide))) = 1 := by
  rw [chordValue_chord, tensorChar_legPair_tmul, LinearMap.id_apply, mul_one]

/-- For the Casimir tensor of `𝔤𝔩₂` the chords `u₁₂` and `u₂₃` have values that do not commute;
so the chords themselves do not commute. -/
theorem not_commute_chord_gl_two :
    ¬ Commute (chordValue (LieAlgebra.isSymmInvariantTensor_sum_single_tmul_single
          (K := ℚ) (n := Fin 2)) 3 (HorizontalAlgebra.chord ℚ 0 1 (by decide)))
        (chordValue (LieAlgebra.isSymmInvariantTensor_sum_single_tmul_single
          (K := ℚ) (n := Fin 2)) 3 (HorizontalAlgebra.chord ℚ 1 2 (by decide))) ∧
      ¬ Commute (HorizontalAlgebra.chord ℚ (0 : Fin 3) 1 (by decide))
        (HorizontalAlgebra.chord ℚ (1 : Fin 3) 2 (by decide)) := by
  have h : ¬ Commute (chordValue (LieAlgebra.isSymmInvariantTensor_sum_single_tmul_single
          (K := ℚ) (n := Fin 2)) 3 (HorizontalAlgebra.chord ℚ 0 1 (by decide)))
        (chordValue (LieAlgebra.isSymmInvariantTensor_sum_single_tmul_single
          (K := ℚ) (n := Fin 2)) 3 (HorizontalAlgebra.chord ℚ 1 2 (by decide))) := by
    rw [chordValue_chord, chordValue_chord]
    exact legPair_gl_two_not_commute
  exact ⟨h, fun hc => h (hc.map _)⟩

/-- No homomorphism sends every chord `u_ij` to `t_ij` for the tensor `t = e₁ ⊗ e₂` of the
abelian Lie algebra `ℚ × ℚ`, which is not symmetric. -/
theorem not_exists_of_not_symm :
    ¬ ∃ f : HorizontalAlgebra ℚ 2 →ₐ[ℚ] ⨂[ℚ] (_ : Fin 2), UniversalEnvelopingAlgebra ℚ (ℚ × ℚ),
      ∀ (i j : Fin 2) (h : i ≠ j), f (HorizontalAlgebra.chord ℚ i j h) =
        legPair ℚ (ℚ × ℚ) 2 i j (((1 : ℚ), (0 : ℚ)) ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ))) := by
  rintro ⟨f, hf⟩
  refine legPair_swap_ne ?_
  rw [← hf 1 0 (by decide), ← hf 0 1 (by decide), HorizontalAlgebra.chord_comm]

/-- The value of the series with the single term `u₁₂` is `ħ x ⊗ x` for the one-dimensional Lie
algebra `ℚ x` with the tensor `x ⊗ x`: the coefficient of `ħ` has the value `1` at the character
with the value `1` at both copies of `x`. -/
theorem tensorChar_coeff_one_chordSeriesValue
    (ht : LieAlgebra.IsSymmInvariantTensor ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)))
    (hχ : ∀ _ : Fin 2, ∀ x y : ℚ, (LinearMap.id : ℚ →ₗ[ℚ] ℚ) ⁅x, y⁆ = 0) :
    tensorChar 2 (fun _ => (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) hχ
      (PowerSeries.coeff 1 (chordSeriesValue ht 2
        (GradedCompletion.ofHomogeneous (HorizontalAlgebra.gradedPart ℚ 2) 1
          ⟨_, HorizontalAlgebra.chord_mem_gradedPart_one 0 1 (by decide)⟩))) = 1 := by
  rw [coeff_chordSeriesValue, GradedCompletion.component_ofHomogeneous_self,
    tensorChar_chordValue_chord]

end Examples

end Published2.InvariantTensor.ChordValueSanity
