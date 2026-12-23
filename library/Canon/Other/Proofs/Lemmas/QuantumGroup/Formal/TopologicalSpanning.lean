import Canon.Other.Proofs.Lemmas.Algebra.CompletedSeparation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.MonomialLift

/-!
# Topological spanning by PBW monomials

A family in a module over `k[[ℏ]]` which spans modulo `ℏ` spans topologically. The kernel of the
classical limit is `ℏ U_ℏ`, so spanning in the classical limit gives topological spanning of
`U_ℏ`; for the PBW monomials of a longest word this is the existence half of their basis theorem.

## Main statements

* `Canon.FormalQuantumGroup.exists_convergent_combination_pbwMonomial`
-/

noncomputable section

open PowerSeries

namespace Canon

/-- If every element is a combination of a family with scalar coefficients up to a multiple of `ℏ`,
every element is an `ℏ`-adically convergent combination of the family. -/
theorem exists_convergent_combination_of_mod_X {k : Type*} [CommRing k] {M : Type*}
    [AddCommGroup M] [Module (PowerSeries k) M] {σ : Type*} {b : σ → M}
    (h : ∀ x : M, ∃ (a : σ →₀ k) (y : M),
      x = (a.sum fun s t ↦ (C t : PowerSeries k) • b s) + (X : PowerSeries k) • y) (x : M) :
    ∃ c : σ → PowerSeries k, ∀ N : ℕ, ∃ s : Finset σ,
      (∀ τ ∉ s, (X : PowerSeries k) ^ N ∣ c τ) ∧
        ∃ y : M, x - ∑ τ ∈ s, c τ • b τ = (X : PowerSeries k) ^ N • y := by
  classical
  choose a y hy using h
  set xs : ℕ → M := fun n ↦ y^[n] x with hxs
  set c : σ → PowerSeries k := fun τ ↦ PowerSeries.mk fun n ↦ a (xs n) τ with hc
  refine ⟨c, fun N ↦ ?_⟩
  set s : Finset σ := (Finset.range N).biUnion fun n ↦ (a (xs n)).support with hs
  have hsum : x = (∑ n ∈ Finset.range N, (X : PowerSeries k) ^ n •
      ∑ τ ∈ s, (C (a (xs n) τ) : PowerSeries k) • b τ) + (X : PowerSeries k) ^ N • xs N := by
    have hstep : ∀ n ∈ Finset.range N, (X : PowerSeries k) ^ n •
        ∑ τ ∈ s, (C (a (xs n) τ) : PowerSeries k) • b τ =
          (X : PowerSeries k) ^ n • xs n - (X : PowerSeries k) ^ (n + 1) • xs (n + 1) := by
      intro n hn
      have e := hy (xs n)
      rw [show y (xs n) = xs (n + 1) from (Function.iterate_succ_apply' y n x).symm,
        Finsupp.sum_of_support_subset _ (show (a (xs n)).support ⊆ s from
          Finset.subset_biUnion_of_mem (fun n ↦ (a (xs n)).support) hn) _
          (fun τ _ ↦ by rw [map_zero, zero_smul])] at e
      rw [pow_succ, mul_smul, ← smul_sub]
      congr 1
      exact eq_sub_of_add_eq e.symm
    rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub', pow_zero, one_smul]
    simp [hxs]
  have hsplit : ∀ τ, c τ = (∑ n ∈ Finset.range N, X ^ n * C (a (xs n) τ)) +
      X ^ N * PowerSeries.mk fun m ↦ a (xs (m + N)) τ := by
    intro τ
    ext m
    rw [map_add, map_sum, hc, coeff_mk, mul_comm (X ^ N), coeff_mul_X_pow']
    simp only [coeff_X_pow_mul', coeff_C, coeff_mk]
    rcases lt_or_ge m N with hm | hm
    · rw [if_neg (not_le.2 hm), add_zero, Finset.sum_eq_single m]
      · simp
      · intro n _ hne
        split_ifs with h1 h2 <;> first | rfl | omega
      · intro h; exact absurd (Finset.mem_range.2 hm) h
    · rw [if_pos hm, Finset.sum_eq_zero, zero_add, Nat.sub_add_cancel hm]
      intro n hn
      have := Finset.mem_range.1 hn
      split_ifs with h1 h2 <;> first | rfl | omega
  refine ⟨s, fun τ hτ ↦ ?_, xs N - ∑ τ ∈ s, (PowerSeries.mk fun m ↦ a (xs (m + N)) τ) • b τ, ?_⟩
  · rw [X_pow_dvd_iff]
    intro m hm
    simp only [hc, coeff_mk]
    by_contra hne
    exact hτ (Finset.mem_biUnion.2 ⟨m, Finset.mem_range.2 hm, Finsupp.mem_support_iff.2 hne⟩)
  · have hc' : ∑ τ ∈ s, c τ • b τ = (∑ n ∈ Finset.range N, (X : PowerSeries k) ^ n •
        ∑ τ ∈ s, (C (a (xs n) τ) : PowerSeries k) • b τ) + (X : PowerSeries k) ^ N •
        ∑ τ ∈ s, (PowerSeries.mk fun m ↦ a (xs (m + N)) τ) • b τ := by
      simp only [Finset.smul_sum]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [hsplit τ, add_smul, Finset.sum_smul]
      simp only [mul_smul]
    conv_lhs => rw [hsum, hc']
    rw [smul_sub]
    abel

namespace FormalQuantumGroup

section Kernel

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} (d : I → kˣ)

omit [Fintype I] [DecidableEq I] [CharZero k] in
/-- The kernel of the classical limit of `U_ℏ` consists of the multiples of `ℏ`. -/
theorem exists_eq_X_smul_of_classicalHom_eq_zero {x : FormalQuantumGroup D.a d}
    (h : classicalHom D.a d x = 0) : ∃ y, x = (X : PowerSeries k) • y := by
  obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) x
  change ∃ y, FormalQuantumGroup.mk D.a d u = (X : PowerSeries k) • y
  change classicalHom D.a d (FormalQuantumGroup.mk D.a d u) = 0 at h
  rw [classicalHom_mk] at h
  obtain ⟨r, hr, e⟩ :=
    HAdic.exists_mem_span_coeff_zero (mem_span_coeff_zero_of_classical_eq_zero D d h)
  set z : PowerSeries (Free I k) := PowerSeries.mk fun p ↦ coeff (p + 1) (u - r)
  have hz : u = r + scalarSeries (PowerSeries.X (R := k)) * z := by
    rw [← sub_eq_iff_eq_add', show scalarSeries (A := Free I k) (PowerSeries.X (R := k)) = X by
      rw [scalarSeries, map_X]]
    ext (_ | n)
    · rw [coeff_zero_X_mul, map_sub, e, coeff_zero_eq_constantCoeff_apply, sub_self]
    · rw [coeff_succ_X_mul, coeff_mk]
  have hr' : FormalQuantumGroup.mk D.a d r = 0 := by
    rw [← map_zero (FormalQuantumGroup.mk D.a d), mk_eq_mk_iff, sub_zero]
    exact (TwoSidedIdeal.span_le.2 fun w hw ↦ HAdic.subset_closedSpan _ hw) hr
  refine ⟨FormalQuantumGroup.mk D.a d z, ?_⟩
  rw [Algebra.smul_def]
  conv_lhs => rw [hz]
  rw [map_add, hr', zero_add, map_mul]
  rfl

omit [Fintype I] [DecidableEq I] [CharZero k] in
/-- A family which spans the classical limit spans `U_ℏ` topologically. -/
theorem exists_convergent_combination_of_classical {σ : Type*} {B : σ → FormalQuantumGroup D.a d}
    (h : Submodule.span k (Set.range fun s ↦ classicalHom D.a d (B s)) = ⊤)
    (x : FormalQuantumGroup D.a d) :
    ∃ c : σ → PowerSeries k, ∀ N : ℕ, ∃ s : Finset σ,
      (∀ τ ∉ s, (X : PowerSeries k) ^ N ∣ c τ) ∧
        ∃ y, x - ∑ τ ∈ s, c τ • B τ = (X : PowerSeries k) ^ N • y := by
  refine exists_convergent_combination_of_mod_X (fun x ↦ ?_) x
  obtain ⟨t, ht⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1
    (show classicalHom D.a d x ∈ Submodule.span k (Set.range fun s ↦ classicalHom D.a d (B s)) by
      rw [h]; trivial)
  obtain ⟨y, hy⟩ := exists_eq_X_smul_of_classicalHom_eq_zero d
    (x := x - t.sum fun s c ↦ (C c : PowerSeries k) • B s) (by
      rw [map_sub, ← ht, map_finsuppSum, sub_eq_zero]
      refine Finsupp.sum_congr fun s _ ↦ ?_
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, classicalHom_algebraMap, constantCoeff_C])
  exact ⟨t, y, by rw [← hy, add_sub_cancel]⟩

/-- Every element of `U_ℏ` is a convergent combination of the PBW monomials of a longest word. -/
theorem exists_convergent_combination_pbwMonomial (hD : D.IsFiniteType) (w : List I)
    (hw : ∀ i, D.wordProd w (Finsupp.single i 1) ≤ 0) (x : FormalQuantumGroup D.a d) :
    ∃ c : (Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ) → PowerSeries k, ∀ N : ℕ,
      ∃ s : Finset _, (∀ τ ∉ s, (X : PowerSeries k) ^ N ∣ c τ) ∧
        ∃ y, x - ∑ τ ∈ s, c τ • pbwMonomial D d w τ.1 τ.2.1 τ.2.2 =
          (X : PowerSeries k) ^ N • y :=
  exists_convergent_combination_of_classical d
    (span_classicalHom_pbwMonomial D d hD w hw) x

end Kernel

end FormalQuantumGroup

end Canon

end
