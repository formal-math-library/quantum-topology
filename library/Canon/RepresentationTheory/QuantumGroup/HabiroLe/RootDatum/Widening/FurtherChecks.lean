import Canon.RepresentationTheory.QuantumGroup.HabiroLe.RootDatum


namespace RootPairing.Base

open Submodule Set

variable {ι R M N : Type*} [Field R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base) [P.IsRootSystem]

theorem weightLattice_eq_span_range_fundamentalWeight :
    P.weightLattice = Submodule.span ℤ (Set.range b.fundamentalWeight) := by
  classical
  have hpair : ∀ i j : b.support,
      P.toLinearMap (b.fundamentalWeight i) (P.coroot j) = if i = j then 1 else 0 := by
    intro i j
    have h : P.toLinearMap (b.fundamentalWeight i) (P.coroot j) =
        b.toCoweightBasis.coord i (b.toCoweightBasis j) := by
      rw [Base.toCoweightBasis_apply]
      change P.toPerfPair (P.toPerfPair.symm _) _ = _
      rw [LinearEquiv.apply_symm_apply]
    rw [h, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  have hint : ∀ (i : b.support) (k : ι),
      P.coroot' k (b.fundamentalWeight i) ∈ LinearMap.range (Algebra.linearMap ℤ R) := by
    intro i k
    have hle : span ℤ (P.coroot '' b.support) ≤
        (LinearMap.range (Algebra.linearMap ℤ R)).comap
          ((P.toLinearMap (b.fundamentalWeight i)).restrictScalars ℤ) := by
      rw [span_le]
      rintro - ⟨j, hj, rfl⟩
      have h := hpair i ⟨j, hj⟩
      by_cases hij : i = ⟨j, hj⟩
      · refine ⟨1, ?_⟩
        rw [if_pos hij] at h
        simpa using h.symm
      · refine ⟨0, ?_⟩
        rw [if_neg hij] at h
        simpa using h.symm
    exact hle (b.coroot_mem_span_int k)
  apply le_antisymm
  · intro x hx
    simp only [weightLattice, mem_inf, mem_iInf, mem_comap, LinearMap.restrictScalars_apply,
      Submodule.restrictScalars_mem] at hx
    choose n hn using fun j : b.support => hx.2 j
    have hx' : x = ∑ j, n j • b.fundamentalWeight j := by
      apply (LinearMap.IsPerfPair.bijective_left P.toLinearMap).injective
      refine b.toCoweightBasis.ext fun j => ?_
      have h := hn j
      simp only [Algebra.linearMap_apply, coroot', LinearMap.flip_apply] at h
      rw [Base.toCoweightBasis_apply, ← h, map_sum, LinearMap.sum_apply,
        Finset.sum_eq_single j (fun i _ hij => by simp [hpair i j, hij]) (by simp)]
      simp [hpair]
    rw [hx']
    exact sum_mem fun j _ => zsmul_mem (subset_span (mem_range_self j)) _
  · rw [span_le]
    rintro - ⟨i, rfl⟩
    simp only [SetLike.mem_coe, weightLattice, mem_inf, mem_iInf, mem_comap,
      LinearMap.restrictScalars_apply, Submodule.restrictScalars_mem]
    exact ⟨by simp, fun k => hint i k⟩

end RootPairing.Base
