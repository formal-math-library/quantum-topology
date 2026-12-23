/-
Tests for the action of horizontal chord diagrams on noncommutative formal series.
-/
import Canon.Published2.KashiwaraVergne.ChordAction

/-!
# Tests for the action of horizontal chord diagrams on formal series

* The value of the chord `u_ij`, on all series and on the variables; it is a derivation, it kills
  the sum of all variables, and its value on `x_i` is not zero.  The action is the only homomorphism
  with these values.
* The sum of all chords acts by the commutator with the sum of all variables.
* The chords `u₁₂` and `u₂₃` act by operators that do not commute.
* Series of diagrams: the part of degree `e` of the value, the agreement with `chordAction` on
  single diagrams, the value of `exp(c u_ij)`, which is the tangential automorphism of `c t^{i,j}`,
  and of `Φ(u₁₂, u₂₃)`, which is the operator `Φ^{1,2,3}` of Alekseev and Torossian.
-/

namespace Published2.KashiwaraVergne.ChordActionSanity

open ChordDiagram KV KV.Ass

variable {K : Type*} [Field K]

/-- The chord `u_ij` acts by the tangential derivation `t^{i,j}`. -/
theorem chordAction_chord {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    chordAction K n (HorizontalAlgebra.chord K i j h) = tupleDer (infBraid K n i j) :=
  HorizontalAlgebra.liftFamily_chord _ _ _ _ i j h

/-- The chord `u_ij` sends `x_i` to `[x_i, x_j]`, `x_j` to `[x_j, x_i]` and the other variables to
zero. -/
theorem chordAction_chord_gen {n : ℕ} {i j : Fin n} (h : i ≠ j) (k : Fin n) :
    chordAction K n (HorizontalAlgebra.chord K i j h) (gen k) =
      if k = i then gen i * gen j - gen j * gen i
      else if k = j then gen j * gen i - gen i * gen j else 0 := by
  rw [chordAction_chord, tupleDer_infBraid_gen]

/-- Every chord acts by a derivation. -/
theorem chordAction_chord_mul {n : ℕ} {i j : Fin n} (h : i ≠ j) (f g : Ass K (Fin n)) :
    chordAction K n (HorizontalAlgebra.chord K i j h) (f * g) =
      chordAction K n (HorizontalAlgebra.chord K i j h) f * g +
        f * chordAction K n (HorizontalAlgebra.chord K i j h) g := by
  rw [chordAction_chord, tupleDer_mul, add_comm]

/-- Every chord kills the sum of all variables. -/
theorem chordAction_chord_sum_gen {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    chordAction K n (HorizontalAlgebra.chord K i j h) (∑ k, gen k) = 0 := by
  rw [map_sum, Finset.sum_eq_add_of_mem i j (Finset.mem_univ i) (Finset.mem_univ j) h]
  · rw [chordAction_chord_gen, chordAction_chord_gen, if_pos rfl, if_neg h.symm, if_pos rfl,
      sub_add_sub_cancel, sub_self]
  · rintro k - ⟨hi, hj⟩
    rw [chordAction_chord_gen, if_neg hi, if_neg hj]

/-- In the value `[x₁, x₂]` of the chord `u₁₂` at `x₁` the word `x₁ x₂` has the coefficient `1`. -/
theorem coeff_chordAction_chord :
    coeff [0, 1] (chordAction ℚ 2 (HorizontalAlgebra.chord ℚ 0 1 (by decide)) (gen 0)) = 1 := by
  rw [chordAction_chord_gen, if_pos rfl, map_sub]
  simp [coeff_gen_mul, coeff_gen]

/-- A homomorphism that sends every chord `u_ij` to `t^{i,j}` is the action. -/
theorem eq_chordAction {n : ℕ} (f : HorizontalAlgebra K n →ₐ[K] Module.End K (Ass K (Fin n)))
    (hf : ∀ (i j : Fin n) (h : i ≠ j),
      f (HorizontalAlgebra.chord K i j h) = tupleDer (infBraid K n i j)) :
    f = chordAction K n :=
  HorizontalAlgebra.algHom_ext fun c => by
    obtain ⟨i, j, h, rfl⟩ := c.exists_eq_mk
    exact (hf i j h).trans (chordAction_chord h).symm

/-- The sum of all chords acts by the commutator with the sum of all variables: it sends `x_k` to
`[x_k, x₁ + ⋯ + x_n]`. -/
theorem chordAction_sum_chord_gen {n : ℕ} (k : Fin n) :
    chordAction K n (∑ i, ∑ j, if h : i < j then HorizontalAlgebra.chord K i j h.ne else 0)
      (gen k) = gen k * (∑ j, gen j) - (∑ j, gen j) * gen k := by
  have h : ∀ i j : Fin n,
      chordAction K n (if h : i < j then HorizontalAlgebra.chord K i j h.ne else 0) (gen k) =
        (if i = k then if k < j then gen k * gen j - gen j * gen k else 0 else 0) +
          if j = k then if i < k then gen k * gen i - gen i * gen k else 0 else 0 := by
    intro i j
    by_cases hij : i < j
    · rw [dif_pos hij, chordAction_chord_gen]
      by_cases hi : i = k
      · subst hi
        simp [hij, hij.ne']
      · by_cases hj : j = k
        · subst hj
          simp [hij, hi, hij.ne']
        · simp [hi, hj, Ne.symm hi, Ne.symm hj]
    · rw [dif_neg hij, map_zero, LinearMap.zero_apply]
      by_cases hi : i = k <;> by_cases hj : j = k <;> subst_vars <;> simp_all
  simp only [map_sum, LinearMap.sum_apply, h, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_mul]
  rw [← Finset.sum_sub_distrib, Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy j k with hj | rfl | hj
  · simp [hj, hj.not_gt]
  · simp
  · simp [hj, hj.not_gt]

/-- The chords `u₁₂` and `u₂₃` on three strands act by operators that do not commute: only one of
the two composites sends `x₁` to a series with the word `x₁ x₂ x₃`. -/
theorem not_commute_chordAction :
    ¬ Commute (chordAction ℚ 3 (HorizontalAlgebra.chord ℚ 0 1 (by decide)))
      (chordAction ℚ 3 (HorizontalAlgebra.chord ℚ 1 2 (by decide))) := by
  intro h
  have h₁ := congrArg (coeff [0, 1, 2]) (LinearMap.congr_fun h.eq (gen 0))
  simp [chordAction_chord_gen, Module.End.mul_apply, chordAction_chord_mul, sub_mul, mul_assoc,
    coeff_gen_mul, coeff_gen] at h₁

/-- The part of degree `e` of the value of a series `D₀ + D₁ + ⋯` of diagrams at `f` is the sum of
the parts of degree `e` of `D₀ f, …, D_e f`. -/
theorem component_chordSeriesAction {n : ℕ}
    (x : GradedCompletion (HorizontalAlgebra.gradedPart K n)) (f : Ass K (Fin n)) (e : ℕ) :
    GradedCompletion.component (FreeAlgebra.gradedPart K (Fin n)) e (chordSeriesAction n x f) =
      ∑ d ∈ Finset.range (e + 1), GradedCompletion.component (FreeAlgebra.gradedPart K (Fin n)) e
        (chordAction K n
          (GradedCompletion.component (HorizontalAlgebra.gradedPart K n) d x) f) :=
  component_sum _ e

/-- A combination of diagrams with `d` chords acts as a series in the way in which it acts by
itself. -/
theorem chordSeriesAction_ofHomogeneous {n d : ℕ} (x : HorizontalAlgebra.gradedPart K n d) :
    chordSeriesAction n (GradedCompletion.ofHomogeneous _ d x) = chordAction K n x := by
  refine LinearMap.ext fun f => GradedCompletion.ext fun e => ?_
  rw [component_chordSeriesAction]
  simp only [GradedCompletion.component_ofHomogeneous]
  by_cases hde : d ≤ e
  · rw [Finset.sum_eq_single d]
    · rw [if_pos rfl]
    · intro i _ hi
      rw [if_neg hi, map_zero, LinearMap.zero_apply, map_zero]
    · exact fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hde)) h
  · have h := raisesDegreeBy_chordAction x.2 0 f (mem_degreeGE_zero f)
    rw [zero_add, mem_degreeGE_iff] at h
    rw [h e (not_le.1 hde)]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [if_neg (by have := Finset.mem_range.1 hi; omega), map_zero, LinearMap.zero_apply, map_zero]

/-- In the value of the series with the single term `u₁₂` at `x₁` the word `x₁ x₂` has the
coefficient `1`. -/
theorem coeff_chordSeriesAction_chord :
    coeff [0, 1] (chordSeriesAction 2 (GradedCompletion.ofHomogeneous
      (HorizontalAlgebra.gradedPart ℚ 2) 1
      ⟨_, HorizontalAlgebra.chord_mem_gradedPart_one 0 1 (by decide)⟩) (gen 0)) = 1 := by
  rw [chordSeriesAction_ofHomogeneous]
  exact coeff_chordAction_chord

/-- The series `exp(c u_ij)` acts by the tangential automorphism of `c t^{i,j}`. -/
theorem chordSeriesAction_exp [Algebra ℚ K] {n : ℕ} {i j : Fin n} (h : i ≠ j) (c : K)
    (x : GradedCompletion (HorizontalAlgebra.gradedPart K n))
    (hx : (x : PowerSeries (HorizontalAlgebra K n)) =
      Associator.expSeries c (HorizontalAlgebra.chord K i j h)) :
    chordSeriesAction n x = tanExp (c • infBraid K n i j) := by
  rw [← opSum_expSeries_tupleDer, ← chordAction_chord h, ← map_expSeries, ← hx]
  rfl

/-- The series `Φ(u₁₂, u₂₃)` acts by the operator `Φ^{1,2,3}`. -/
theorem chordSeriesAction_eval (Φ : Ass K (Fin 2))
    (x : GradedCompletion (HorizontalAlgebra.gradedPart K 3))
    (hx : (x : PowerSeries (HorizontalAlgebra K 3)) = Associator.eval Φ
      (HorizontalAlgebra.chord K 0 1 (by decide)) (HorizontalAlgebra.chord K 1 2 (by decide))) :
    chordSeriesAction 3 x = assocAut Φ 0 1 2 := by
  rw [assocAut, ← opSum_eval _ (raisesDegree_tupleDer _) (raisesDegree_tupleDer _),
    ← chordAction_chord (by decide), ← chordAction_chord (by decide), ← map_eval, ← hx]
  rfl

end Published2.KashiwaraVergne.ChordActionSanity
