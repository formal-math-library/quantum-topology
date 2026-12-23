import Canon.Lemmas.Links3.SpinSystem.ConditionalExpectation
import Canon.Lemmas.Links3.SpinSystem.JonesProjection
import Canon.Published3.SpinSystem.TemperleyLieb
import Canon.TemperleyLieb.Presented

/-!
# Tests of the Temperley–Lieb algebras in the infinite tensor power

* the algebra of an interval of sites is the image of the presented Temperley–Lieb algebra with loop
  value `n`, and the algebra of all sites is the union of those of the initial intervals;
* the algebra of two sites is spanned by the identity and one projection, that of one site consists
  of the scalars;
* the elements are operators of the sites in the set; the projection on one of two levels of a site
  is not an element.
-/

namespace Published3.TensorPower

open LocalObservables

variable {n : ℕ}

/-- Value. The Jones projection of two neighbouring sites in the set is an element. -/
theorem jonesProjection_mem_temperleyLieb {S : Set ℕ} {k : ℕ} (h : k ∈ S) (h' : k + 1 ∈ S) :
    jonesProjection k ∈ temperleyLieb n S :=
  StarAlgebra.subset_adjoin ℂ _ ⟨k, h, h', rfl⟩

/-- Property. A larger set has the larger algebra. -/
theorem temperleyLieb_mono {S T : Set ℕ} (h : S ⊆ T) : temperleyLieb n S ≤ temperleyLieb n T :=
  StarAlgebra.adjoin_mono fun _ ⟨k, hk, hk', he⟩ => ⟨k, h hk, h hk', he⟩

/-- Property. The elements of the algebra of a finite set of sites are operators of these sites. -/
theorem temperleyLieb_le_supportedOn (S : Finset ℕ) : temperleyLieb n S ≤ supportedOn S := by
  refine StarAlgebra.adjoin_le ?_
  rintro _ ⟨k, hk, hk', rfl⟩
  have h : ({k, k + 1} : Finset ℕ) ⊆ S := by
    simpa [Finset.insert_subset_iff] using ⟨hk, hk'⟩
  obtain ⟨a, ha⟩ := jonesProjection_mem (n := n) k
  exact ⟨_, (of_inclusion h a).trans ha⟩

/-- Property. The infinite Temperley–Lieb algebra is the union of the algebras of the sites below
some `k`. -/
theorem mem_temperleyLieb_univ (a : TensorPower n) :
    a ∈ temperleyLieb n Set.univ ↔ ∃ k, a ∈ temperleyLieb n (Set.Iio k) := by
  refine ⟨fun h => ?_, fun ⟨k, h⟩ => temperleyLieb_mono (Set.subset_univ _) h⟩
  have hm {j k : ℕ} (h : j ≤ k) := temperleyLieb_mono (n := n) (Set.Iio_subset_Iio h)
  refine StarAlgebra.adjoin_induction ?_ (fun r => ⟨0, algebraMap_mem _ r⟩) ?_ ?_
    (fun _ _ ⟨k, h⟩ => ⟨k, star_mem h⟩) h
  · rintro _ ⟨k, -, -, rfl⟩
    exact ⟨k + 2, jonesProjection_mem_temperleyLieb (by simp) (by simp)⟩
  · rintro _ _ - - ⟨j, hj⟩ ⟨k, hk⟩
    exact ⟨max j k, add_mem (hm (le_max_left _ _) hj) (hm (le_max_right _ _) hk)⟩
  · rintro _ _ - - ⟨j, hj⟩ ⟨k, hk⟩
    exact ⟨max j k, mul_mem (hm (le_max_left _ _) hj) (hm (le_max_right _ _) hk)⟩

/-- Special case. The algebra of the sites below `k` is the image of the presented Temperley–Lieb
algebra with `k - 1` generators and loop value `n`: its generators go to the multiples `n e_i` of
the Jones projections. -/
theorem exists_presentedTL [NeZero n] (k : ℕ) :
    ∃ f : TemperleyLiebB.PresentedTL ℂ (n : ℂ) k →ₐ[ℂ] TensorPower n,
      (∀ i, f (TemperleyLiebB.PresentedTL.gen ℂ (n : ℂ) k i) = (n : ℂ) • jonesProjection i) ∧
        f.range = (temperleyLieb n (Set.Iio k)).toSubalgebra := by
  have hn : (n : ℂ) ≠ 0 := NeZero.ne _
  let g : Fin (k - 1) → TensorPower n := fun i => (n : ℂ) • jonesProjection i
  have hg : ∀ ⦃x y⦄, TemperleyLiebB.PresentedTL.Rel ℂ (n : ℂ) k x y →
      FreeAlgebra.lift ℂ g x = FreeAlgebra.lift ℂ g y := by
    rintro x y (⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, g, smul_mul_smul_comm]
      rcases hij with h | h
      · rw [(commute_jonesProjection h).eq]
      · rw [(commute_jonesProjection h).eq]
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, g, smul_mul_smul_comm]
      rcases hij with h | h
      · rw [← h, jonesProjection_mul_succ_mul, smul_smul]
        congr 1
        field_simp
      · rw [← h, jonesProjection_succ_mul_mul, smul_smul]
        congr 1
        field_simp
    · simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, g, smul_mul_smul_comm, smul_smul]
      rw [(isStarProjection_jonesProjection _).isIdempotentElem.eq]
  refine ⟨RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ g, hg⟩, fun i => ?_, ?_⟩
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (FreeAlgebra.lift_ι_apply g i)
  · have h : (RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ g, hg⟩).range =
        Algebra.adjoin ℂ (Set.range g) := by
      rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift]
      ext a
      refine ⟨fun ⟨x, hx⟩ => ?_, fun ⟨x, hx⟩ =>
        ⟨_, (RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ hg x).trans hx⟩⟩
      obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ _ x
      exact ⟨y, (RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ hg y).symm.trans hx⟩
    refine h.trans (le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_))
    · rintro _ ⟨i, rfl⟩
      exact SMulMemClass.smul_mem (s := temperleyLieb n (Set.Iio k)) _
        (jonesProjection_mem_temperleyLieb (by simp; omega) (by simp; omega))
    · have hi (i : ℕ) (hi : i + 1 < k) :
          jonesProjection i ∈ Algebra.adjoin ℂ (Set.range g) := by
        have := Subalgebra.smul_mem _ (Algebra.subset_adjoin (R := ℂ) ⟨⟨i, by omega⟩, rfl⟩ :
          g ⟨i, by omega⟩ ∈ Algebra.adjoin ℂ (Set.range g)) (n : ℂ)⁻¹
        rwa [smul_smul, inv_mul_cancel₀ hn, one_smul] at this
      rintro a (⟨i, -, h', rfl⟩ | ⟨i, -, h', ha⟩)
      · exact hi i h'
      · rw [← star_star a, ha, (isStarProjection_jonesProjection i).isSelfAdjoint.star_eq]
        exact hi i h'

/-- Value. The algebra of two neighbouring sites is spanned by the identity and the Jones
projection. -/
theorem mem_temperleyLieb_pair [NeZero n] (k : ℕ) (a : TensorPower n) :
    a ∈ temperleyLieb n {k, k + 1} ↔ ∃ c c' : ℂ, a = c • 1 + c' • jonesProjection k := by
  refine ⟨fun h => ?_, ?_⟩
  · have he := isStarProjection_jonesProjection (n := n) k
    refine StarAlgebra.adjoin_induction ?_ (fun r => ⟨r, 0, ?_⟩) ?_ ?_ ?_ h
    · rintro _ ⟨j, hj, hj', rfl⟩
      obtain rfl : j = k := by simp at hj hj'; omega
      exact ⟨0, 1, by simp⟩
    · rw [Algebra.algebraMap_eq_smul_one, zero_smul, add_zero]
    · rintro _ _ - - ⟨c, c', rfl⟩ ⟨t, t', rfl⟩
      exact ⟨c + t, c' + t', by module⟩
    · rintro _ _ - - ⟨c, c', rfl⟩ ⟨t, t', rfl⟩
      refine ⟨c * t, c * t' + c' * t + c' * t', ?_⟩
      simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, he.isIdempotentElem.eq]
      module
    · rintro _ - ⟨c, c', rfl⟩
      exact ⟨star c, star c', by simp [he.isSelfAdjoint.star_eq]⟩
  · rintro ⟨c, c', rfl⟩
    exact add_mem (SMulMemClass.smul_mem _ (one_mem _)) (SMulMemClass.smul_mem _
      (jonesProjection_mem_temperleyLieb (by simp) (by simp)))

/-- Value. The algebra of one site consists of the scalars. -/
theorem temperleyLieb_singleton (k : ℕ) : temperleyLieb n {k} = ⊥ := by
  refine eq_bot_iff.2 (StarAlgebra.adjoin_le ?_)
  rintro _ ⟨j, hj, hj', -⟩
  simp at hj hj'
  omega

/-- Non-example. The projection on the first of two levels of the site `0` is an operator of the
sites `0` and `1`, but not an element of their Temperley–Lieb algebra. -/
theorem matrixUnit_notMem_temperleyLieb :
    matrixUnit 0 0 0 ∉ temperleyLieb 2 {0, 1} := fun h => by
  obtain ⟨c, c', h⟩ := (mem_temperleyLieb_pair 0 _).1 h
  have h1 := condExp_of_mem (X := {0}) (a := matrixUnit 0 (0 : Fin 2) 0) ⟨_, rfl⟩
  rw [h, map_add, map_smul, map_smul, condExp_of_mem (one_mem _), jonesProjection,
    condExp_entangledProjection (by simp) (by simp), ← jonesProjection, ← h, smul_smul,
    ← add_smul] at h1
  have h2 := normalizedTrace_matrixUnit (0 : ℕ) (0 : Fin 2) 0
  have h3 := congrArg normalizedTrace (matrixUnit_mul (0 : ℕ) (0 : Fin 2) 0 0 0)
  have h4 : normalizedTrace (1 : TensorPower 2) = 1 := by
    rw [← map_one (of ∅)]
    exact SpinSystem.volumeTrace_one (X := ∅) (d := fun _ : ℕ => 2)
  rw [if_pos rfl, h2, ← h1, smul_mul_smul_comm, mul_one, map_smul, h4] at h3
  rw [← h1, map_smul, h4] at h2
  simp only [smul_eq_mul, mul_one, if_true] at h2 h3
  rw [h2] at h3
  norm_num at h3

end Published3.TensorPower
