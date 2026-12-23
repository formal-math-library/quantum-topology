import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.BaseRows

/-!
# Finiteness of the pretzel skein module for negative parameters

A module that is spanned by the monomials in the two cores, and in which the meridian relations
beside every monomial and the band relations of a parameter `n ≤ -1` vanish, is finitely generated
over a local ring in which `A` has the residue `-1`. The band relations beside `1`, `z ^ 3 - c₃ * z`
and `z ^ 4 - c₄` reduce to three columns whose top coefficients have an invertible residue.

## Main results

* `Canon.PretzelTwoThree.finite_of_lattice_relations`
-/

noncomputable section

open Polynomial
open Canon.Polynomial

namespace Canon.PretzelTwoThree

variable {R : Type*} [CommRing R] {A : Rˣ} {x : R}

/-- The band relation reduced to the three columns. -/
def bandColumns (A : Rˣ) (x : R) (m : ℤ) : R[X][X] →ₗ[R] (Fin 3 → R[X]) :=
  ((reduceColumns (meridianRelation A x)).restrictScalars R).comp (bandRelation A x m)

theorem mulX_bandColumns (m : ℤ) (f : R[X][X]) :
    mulX R (bandColumns A x m f) =
      (A : R) • bandColumns A x (m - 1) f + (↑A⁻¹ : R) • bandColumns A x (m + 1) f := by
  have h := congrArg ((reduceColumns (meridianRelation A x)).restrictScalars R)
    (X_mul_bandRelation (A := A) (x := x) m f)
  rw [map_add, map_smul, map_smul] at h
  rw [bandColumns, bandColumns, bandColumns, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, ← h, ← smul_eq_C_mul, LinearMap.restrictScalars_apply,
    LinearMap.restrictScalars_apply, map_smul]
  rfl

theorem bandColumns_X_mul (m : ℤ) (f : R[X][X]) :
    bandColumns A x m (C X * f) =
      (A : R) • bandColumns A x (m + 1) f + (↑A⁻¹ : R) • bandColumns A x (m - 1) f := by
  rw [bandColumns, LinearMap.comp_apply, bandRelation_X_mul, map_add, map_smul, map_smul]
  rfl

private theorem reduce_scaled {N : ℕ} {m : ℤ} {f r : R[X][X]}
    (h : C (C (A : R)) ^ N * bandRelation A x m f = r) :
    (A : R) ^ N • bandColumns A x m f = reduceColumns (meridianRelation A x) r := by
  rw [← h, ← map_pow, ← map_pow, ← smul_eq_C_mul, map_smul]
  funext e
  simp only [bandColumns, LinearMap.comp_apply, LinearMap.restrictScalars_apply, Pi.smul_apply,
    smul_eq_C_mul, smul_eq_mul]

private theorem reduce_relation (p : R[X]) (b : ℕ) :
    reduceColumns (meridianRelation A x) (C p * meridianRelation A x b) = 0 := by
  rw [← smul_eq_C_mul, map_smul, isTriangular_meridianRelation.reduceColumns_eq_zero, smul_zero]

private theorem mem_of_scaled {s : Fin 3 → ℕ} {N d : ℕ} {v q : Fin 3 → R[X]}
    (h : (A : R) ^ N • v = q) (hq : q ∈ columnLevel s R d) : v ∈ columnLevel s R d := by
  have : v = (↑A⁻¹ : R) ^ N • q := by
    rw [← h, smul_smul, ← mul_pow, Units.inv_mul, one_pow, one_smul]
  exact this ▸ Submodule.smul_mem _ _ hq

private theorem coeff_of_scaled {F : Type*} [CommRing F] (π : R →+* F) (hA : π A = -1) {N : ℕ}
    {v q : Fin 3 → R[X]} (h : (A : R) ^ N • v = q) (e : Fin 3) (a : ℕ) :
    π ((v e).coeff a) = (-1) ^ N * π ((q e).coeff a) := by
  rw [← h, Pi.smul_apply, coeff_smul, smul_eq_mul, map_mul, map_pow, hA, ← mul_assoc, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_mul]

/-- The shifts of the columns of `1`, `z` and `z ^ 2`. -/
def columnShift : Fin 3 → ℕ := ![1, 0, 1]

private theorem mem_columnLevel_of_degree {d : ℕ} {q₀ q₁ q₂ : R[X]}
    (h₀ : q₀.natDegree ≤ d) (h₁ : q₁.natDegree ≤ d + 1) (h₂ : q₂.natDegree ≤ d) :
    ![q₀, q₁, q₂] ∈ columnLevel columnShift R (d + 1) := fun e a ha => by
  fin_cases e <;> simp [columnShift] at ha ⊢ <;>
    exact coeff_eq_zero_of_natDegree_lt (by omega)

private theorem row_mem {N d : ℕ} {m : ℤ} {f r : R[X][X]} {q₀ q₁ q₂ : R[X]}
    (h : C (C (A : R)) ^ N * bandRelation A x m f = r)
    (hr : reduceColumns (meridianRelation A x) r = ![q₀, q₁, q₂])
    (h₀ : q₀.natDegree ≤ d) (h₁ : q₁.natDegree ≤ d + 1) (h₂ : q₂.natDegree ≤ d) :
    bandColumns A x m f ∈ columnLevel columnShift R (d + 1) :=
  mem_of_scaled ((reduce_scaled h).trans hr) (mem_columnLevel_of_degree h₀ h₁ h₂)

/-- The arguments of the three rows. -/
def rowArgument (A : Rˣ) : Fin 3 → R[X][X] :=
  ![1, (A : R) ^ 8 • X ^ 3 - (2 * (A : R) ^ 8 - (A : R) ^ 4 - 1) • X,
    (A : R) ^ 12 • X ^ 4 - (2 * (A : R) ^ 12 - 3 * (A : R) ^ 8 + 1) • 1]

/-- The levels of the three rows at the parameters `-1` and `0`. -/
def rowLevel : Fin 3 → ℕ := ![5, 2, 3]

private theorem bandColumns_zero_negOne :
    bandColumns A x (-1) (rowArgument A 0) ∈ columnLevel columnShift R 5 := by
  refine row_mem bandRelation_row_zero_negOne (reduceColumns_ofColumns _) ?_ ?_ ?_
  all_goals compute_degree!

private theorem bandColumns_zero_zero :
    bandColumns A x 0 (rowArgument A 0) ∈ columnLevel columnShift R 5 := by
  refine row_mem bandRelation_row_zero_zero (reduceColumns_ofColumns _) ?_ ?_ ?_
  all_goals compute_degree!

private theorem bandColumns_three_negOne :
    bandColumns A x (-1) (rowArgument A 1) ∈ columnLevel columnShift R 2 := by
  refine row_mem bandRelation_row_three_negOne
    (by rw [map_add, map_add, map_add,
      reduce_relation, reduce_relation, reduce_relation, reduceColumns_ofColumns,
      add_zero, add_zero, add_zero]) ?_ ?_ ?_
  all_goals compute_degree!

private theorem bandColumns_three_zero :
    bandColumns A x 0 (rowArgument A 1) ∈ columnLevel columnShift R 2 := by
  refine row_mem bandRelation_row_three_zero
    (by rw [map_add, map_add, map_add,
      reduce_relation, reduce_relation, reduce_relation, reduceColumns_ofColumns,
      add_zero, add_zero, add_zero]) ?_ ?_ ?_
  all_goals compute_degree!

private theorem bandColumns_four_negOne :
    bandColumns A x (-1) (rowArgument A 2) ∈ columnLevel columnShift R 3 := by
  refine row_mem bandRelation_row_four_negOne
    (by rw [map_add, map_add, map_add, map_add,
      reduce_relation, reduce_relation, reduce_relation, reduce_relation, reduceColumns_ofColumns,
      add_zero, add_zero, add_zero, add_zero]) ?_ ?_ ?_
  all_goals compute_degree!

private theorem bandColumns_four_zero :
    bandColumns A x 0 (rowArgument A 2) ∈ columnLevel columnShift R 3 := by
  refine row_mem bandRelation_row_four_zero
    (by rw [map_add, map_add, map_add, map_add,
      reduce_relation, reduce_relation, reduce_relation, reduce_relation, reduceColumns_ofColumns,
      add_zero, add_zero, add_zero, add_zero]) ?_ ?_ ?_
  all_goals compute_degree!

theorem bandColumns_base (i : Fin 3) :
    bandColumns A x (-1) (rowArgument A i) ∈ columnLevel columnShift R (rowLevel i) ∧
      bandColumns A x (-1 + 1) (rowArgument A i) ∈ columnLevel columnShift R (rowLevel i) := by
  rw [show (-1 : ℤ) + 1 = 0 by norm_num]
  fin_cases i
  · exact ⟨bandColumns_zero_negOne, bandColumns_zero_zero⟩
  · exact ⟨bandColumns_three_negOne, bandColumns_three_zero⟩
  · exact ⟨bandColumns_four_negOne, bandColumns_four_zero⟩

private theorem top_zero {F : Type*} [CommRing F] (π : R →+* F) (hA : π A = -1) (e : Fin 3) :
    π ((bandColumns A x (-1) (rowArgument A 0) e).coeff (5 - columnShift e)) =
      ![-1, 0, 0] e := by
  refine (coeff_of_scaled π hA ((reduce_scaled (bandRelation_row_zero_negOne)).trans
    (reduceColumns_ofColumns _)) e _).trans ?_
  fin_cases e <;>
    norm_num [columnShift, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, -map_add, -map_sub,
      -map_mul, -map_pow, -map_neg]
  all_goals norm_num [hA, map_ofNat]

private theorem top_three {F : Type*} [CommRing F] (π : R →+* F) (hA : π A = -1) (e : Fin 3) :
    π ((bandColumns A x (-1) (rowArgument A 1) e).coeff (2 - columnShift e)) =
      ![π x ^ 3 - π x, -1, 0] e := by
  refine (coeff_of_scaled π hA ((reduce_scaled (bandRelation_row_three_negOne)).trans
    (by rw [map_add, map_add, map_add,
      reduce_relation, reduce_relation, reduce_relation, reduceColumns_ofColumns,
      add_zero, add_zero, add_zero])) e _).trans ?_
  fin_cases e <;>
    norm_num [columnShift, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, -map_add, -map_sub,
      -map_mul, -map_pow, -map_neg]
  all_goals norm_num [hA, map_ofNat]
  all_goals ring

private theorem top_four {F : Type*} [CommRing F] (π : R →+* F) (hA : π A = -1) (e : Fin 3) :
    π ((bandColumns A x (-1) (rowArgument A 2) e).coeff (3 - columnShift e)) =
      ![0, 0, -1] e := by
  refine (coeff_of_scaled π hA ((reduce_scaled (bandRelation_row_four_negOne)).trans
    (by rw [map_add, map_add, map_add, map_add,
      reduce_relation, reduce_relation, reduce_relation, reduce_relation, reduceColumns_ofColumns,
      add_zero, add_zero, add_zero, add_zero])) e _).trans ?_
  fin_cases e <;>
    norm_num [columnShift, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, -map_add, -map_sub,
      -map_mul, -map_pow, -map_neg]
  all_goals norm_num [hA, map_ofNat]

/-- The residues of the top coefficients of the three rows at the parameter `-1`. -/
theorem bandColumns_top {F : Type*} [CommRing F] (π : R →+* F) (hA : π A = -1) (i e : Fin 3) :
    π ((bandColumns A x (-1) (rowArgument A i) e).coeff (rowLevel i - columnShift e)) =
      !![-1, 0, 0; π x ^ 3 - π x, -1, 0; 0, 0, -1] i e := by
  fin_cases i
  · exact top_zero π hA e
  · exact top_three π hA e
  · exact top_four π hA e

/-- Over a local ring in which `A` has the residue `-1`, a module spanned by the monomials in
the two cores in which the meridian relations and the band relations of a parameter `n ≤ -1`
vanish is finitely generated. -/
theorem finite_of_lattice_relations [IsLocalRing R] {F : Type*} [Field F] [Algebra R F]
    (hF : Function.Surjective (algebraMap R F)) (hA : algebraMap R F A = -1)
    {M : Type*} [AddCommGroup M] [Module R M] (θ : R[X][X] →ₗ[R] M) (hθ : Function.Surjective θ)
    (hP : ∀ a b, θ (C (X ^ a) * meridianRelation A x b) = 0) {n : ℤ} (hn : n ≤ -1)
    (hR : ∀ f, θ (bandRelation A x n f) = 0) : Module.Finite R M := by
  let of : (Fin 3 → R[X]) →ₗ[R] R[X][X] :=
    { toFun := ofColumns
      map_add' := fun p q => by
        simp only [ofColumns, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c q => by
        simp only [ofColumns, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, ← smul_C,
          smul_mul_assoc] }
  have hred : ∀ g, θ (of (reduceColumns (meridianRelation A x) g)) = θ g :=
    map_reduceColumns isTriangular_meridianRelation θ hP
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -1 - k := ⟨(-1 - n).toNat, by omega⟩
  have hrel : ∀ f, θ.comp of (bandColumns A x (-1 - k) f) = 0 := fun f => by
    rw [bandColumns, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      hred, hR]
  have hY : ∀ m f, bandColumns A x m (LinearMap.mulLeft R (C X : R[X][X]) f) =
      (A : R) • bandColumns A x (m + 1) f + (↑A⁻¹ : R) • bandColumns A x (m - 1) f := fun m f => by
    rw [LinearMap.mulLeft_apply, bandColumns_X_mul]
  refine finite_of_twist_recursion hF (θ.comp of) (fun v => ?_) A hA
    (LinearMap.mulLeft R (C X : R[X][X])) (bandColumns A x) mulX_bandColumns hY
    (-1 - k) hrel (rowArgument A) columnShift (fun _ => -1) rowLevel
    (fun i => (bandColumns_base i).1)
    (fun i => columnLevel_mono (Nat.le_succ _) (bandColumns_base i).2) ?_
  · obtain ⟨g, rfl⟩ := hθ v
    exact ⟨reduceColumns (meridianRelation A x) g, by rw [LinearMap.comp_apply, hred]⟩
  · have hle : ∀ i e, columnShift e ≤ rowLevel i := by decide
    have hT : (Matrix.of fun i e =>
        if columnShift e ≤ rowLevel i + (-1 - (k : ℤ) - -1).natAbs then
        algebraMap R F ((bandColumns A x (-1 - k) (rowArgument A i) e).coeff
          (rowLevel i + (-1 - (k : ℤ) - -1).natAbs - columnShift e)) else 0) =
        (-1 : F) ^ k • (!![-1, 0, 0; algebraMap R F x ^ 3 - algebraMap R F x, -1, 0; 0, 0, -1] :
          Matrix (Fin 3) (Fin 3) F) := by
      ext i e
      rw [Matrix.of_apply, show (-1 - (k : ℤ) - -1).natAbs = k by omega,
        if_pos ((hle i e).trans (Nat.le_add_right _ _)),
        twistRecursion_top (algebraMap R F) A hA (bandColumns A x) mulX_bandColumns
          (bandColumns_base i).1 (bandColumns_base i).2 e (hle i e) k,
        bandColumns_top (algebraMap R F) hA i e]
      rfl
    rw [hT, Matrix.det_smul, Matrix.det_fin_three]
    simp

end Canon.PretzelTwoThree

end
