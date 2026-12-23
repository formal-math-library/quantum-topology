import Canon.Other.Proofs.Lemmas.Subfactor.TraceUniqueness
import Canon.Other.Proofs.Lemmas.Subfactor.BasicConstructionTrace

/-!
# Existence of finite bases

In a basic construction of a finite index subfactor the unit is a sum of finitely many projections
each equivalent to a subprojection of the Jones projection. Writing the partial isometries as
elements `m e` gives a finite Pimsner–Popa basis of `M` over `N`.

## Main results

* `Canon.Subfactor.exists_isPimsnerPopaBasis`
-/

open scoped ComplexOrder

universe u

namespace Canon

open FiniteVonNeumannAlgebra

variable {P : Type u} [CStarAlgebra P] [FiniteVonNeumannAlgebra P] [IIOneFactor P]

/-- A projection of trace at most `k` times that of a projection `e` is `∑ v v⋆` over a finite set
of elements `v` under it with `v e = v`. -/
theorem exists_sum_mul_star_eq_of_tr_le {e : P} (he : IsStarProjection e) :
    ∀ (k : ℕ) {r : P}, IsStarProjection r → (tr r).re ≤ k * (tr e).re →
      ∃ S : Finset P, (∀ v ∈ S, v * e = v ∧ r * v = v) ∧ ∑ v ∈ S, v * star v = r := by
  classical
  intro k
  induction k with
  | zero =>
    intro r hr hle
    refine ⟨∅, by simp, ?_⟩
    rw [Finset.sum_empty]
    refine (eq_zero_of_trace_star_mul_self_re_le_zero ?_).symm
    simpa [hr.isSelfAdjoint.star_eq, hr.isIdempotentElem.eq] using hle
  | succ k ih =>
    intro r hr hle
    rcases le_total (tr r).re (tr e).re with h | h
    · obtain ⟨w, hw, hwr, hew⟩ := exists_partialIsometry_of_tr_le hr he h
      refine ⟨{star w}, fun v hv => ?_, by rw [Finset.sum_singleton, star_star, hw]⟩
      rw [Finset.mem_singleton.1 hv]
      exact ⟨by simpa [he.isSelfAdjoint.star_eq] using congrArg star hew,
        by simpa [hr.isSelfAdjoint.star_eq] using congrArg star hwr⟩
    · obtain ⟨w, hw, hwe, hrw⟩ := exists_partialIsometry_of_tr_le he hr h
      have hproj : IsStarProjection (r - w * star w) := by
        have h1 : r * (w * star w) = w * star w := by rw [← mul_assoc, hrw]
        have h2 : w * star w * r = w * star w := by
          simpa [hr.isSelfAdjoint.star_eq] using congrArg star h1
        have h3 : w * star w * (w * star w) = w * star w := by
          rw [mul_assoc, ← mul_assoc (star w), hw, ← mul_assoc, hwe]
        exact ⟨by simp [IsIdempotentElem, mul_sub, sub_mul, h1, h2, h3, hr.isIdempotentElem.eq],
          hr.isSelfAdjoint.sub (IsSelfAdjoint.mul_star_self w)⟩
      obtain ⟨S, hS, hsum⟩ := ih hproj (by
        rw [map_sub, tr_mul_comm, hw, Complex.sub_re]
        push_cast at hle
        linarith)
      have hne : ∀ v ∈ S, r * v = v := fun v hv => by
        rw [← (hS v hv).2, ← mul_assoc, mul_sub, hr.isIdempotentElem.eq, ← mul_assoc r w, hrw]
      have hw0 : (r - w * star w) * w = 0 := by rw [sub_mul, hrw, mul_assoc, hw, hwe, sub_self]
      rcases eq_or_ne w 0 with rfl | hne0
      · exact ⟨S, fun v hv => ⟨(hS v hv).1, hne v hv⟩, by simpa using hsum⟩
      · have hnot : w ∉ S := fun hmem => hne0 ((hS w hmem).2.symm.trans hw0)
        refine ⟨insert w S, fun v hv => ?_, by rw [Finset.sum_insert hnot, hsum, add_sub_cancel]⟩
        rcases Finset.mem_insert.1 hv with rfl | hv
        · exact ⟨hwe, hrw⟩
        · exact ⟨(hS v hv).1, hne v hv⟩

namespace Subfactor

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]

/-- A subfactor of finite index has a finite Pimsner–Popa basis. -/
theorem exists_isPimsnerPopaBasis (N : Subfactor M) (hN : N.HasFiniteIndex) :
    ∃ B : Finset M, N.IsPimsnerPopaBasis B := by
  classical
  obtain ⟨F, -⟩ := N.exists_rightFrame hN
  have hP := F.isBasicConstruction
  have he : IsStarProjection F.proj := ⟨hP.proj_mul_self, hP.proj_star⟩
  have hτ : (tr F.proj).re = F.dim⁻¹ := by
    have h := F.tr_mul_proj 1
    rw [map_one, one_mul, tr_one, mul_one] at h
    rw [h, Complex.ofReal_re]
  obtain ⟨k, hk⟩ := exists_nat_ge F.dim
  obtain ⟨S, hS, hsum⟩ := exists_sum_mul_star_eq_of_tr_le he k (r := 1) (.one _) (by
    rw [hτ, tr_one, Complex.one_re, ← div_eq_mul_inv, le_div_iff₀ F.dim_pos, one_mul]
    exact hk)
  choose m hm using fun v : F.Carrier => hP.exists_mul_proj_eq_of_hasFiniteIndex hN v
  have hv : ∀ v ∈ S, F.incl (m v) * F.proj = v := fun v hv => (hm v).symm.trans (hS v hv).1
  have hinj : Set.InjOn m S := fun v h v' h' heq => by rw [← hv v h, ← hv v' h', heq]
  refine ⟨S.image m, ?_⟩
  have hsum' : ∑ v ∈ S, F.incl (m v) * F.proj * F.incl (star (m v)) = 1 := by
    conv_rhs => rw [← hsum]
    refine Finset.sum_congr rfl fun v h => ?_
    conv_rhs => rw [← hv v h, star_mul, hP.proj_star, ← map_star,
      ← mul_assoc (F.incl (m v) * F.proj), mul_assoc (F.incl (m v)) F.proj, hP.proj_mul_self]
  obtain ⟨φ, -, -, hι, hφe⟩ := id hP
  have h := congrArg φ hsum'
  simp only [map_sum, map_mul, map_one, hι, hφe] at h
  rw [IsPimsnerPopaBasis, Finset.sum_image hinj]
  exact h

end Subfactor

end Canon
