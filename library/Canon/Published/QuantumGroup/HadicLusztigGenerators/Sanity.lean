/-
Tests for the generators of Lusztig's integral form inside the h-adic quantum group.
-/
import Canon.Published.QuantumGroup.HadicLusztigGenerators
import Canon.QuantumGroup.HadicComparison.Sanity

/-!
# Tests for the generators of Lusztig's integral form in `U_h(𝔤)`

At `t = 1` the subring that the generators span is the image of Lusztig's integral form of the
generic quantum group under the comparison homomorphism `q ↦ e^h`.  The counit of an element of that
subring has an integer as its constant coefficient, so `1 / 2` is not in it.
-/

namespace Published.QuantumGroup.HadicLusztigGeneratorsSanity

open _root_.QuantumGroup PowerSeries TensorProduct

variable {I : Type*}

section Ring

variable (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- Example. The generators `E_i` and `F_i` are among the generators of the integral form, as their
first divided powers. -/
theorem E_mem_and_F_mem (i : I) :
    UhB.E k C t i ∈ hadicLusztigGenerators k C t ∧
      UhB.F k C t i ∈ hadicLusztigGenerators k C t := by
  have h : ∀ x : UhB k C t, dividedPowerB (UhB.q k t ^ C.d i) x 1 = x := fun x => by
    simp [dividedPowerB]
  exact ⟨Or.inl (Or.inl (Or.inl ⟨i, 1, (h _).symm⟩)),
    Or.inl (Or.inl (Or.inr ⟨i, 1, (h _).symm⟩))⟩

/-- Property. The counit of an element of the subring that the generators span has an integer as its
constant coefficient. -/
theorem exists_constantCoeff_counit_eq {x : UhB k C t}
    (hx : x ∈ Subring.closure (hadicLusztigGenerators k C t)) :
    ∃ z : ℤ, constantCoeff (UhB.counit k C t x) = z := by
  have hd : ∀ (v : (k⟦X⟧)ˣ) (y : UhB k C t), UhB.counit k C t y = 0 → ∀ n : ℕ,
      ∃ z : ℤ, constantCoeff (UhB.counit k C t (dividedPowerB v y n)) = z := by
    intro v y hy n
    rw [dividedPowerB, map_smul, map_pow, hy]
    cases n with
    | zero => exact ⟨1, by simp⟩
    | succ n => exact ⟨0, by simp⟩
  have hv : ∀ m : ℤ, constantCoeff ((UhB.q k t ^ m : (k⟦X⟧)ˣ) : k⟦X⟧) = 1 := by
    intro m
    have h1 : Units.map (constantCoeff (R := k)).toMonoidHom (UhB.q k t) = 1 := by
      ext
      have h2 := UhB.q_coeff_zero k t
      rw [coeff_zero_eq_constantCoeff_apply] at h2
      exact h2
    have h2 := congrArg (fun u : kˣ => (u : k))
      (map_zpow (Units.map (constantCoeff (R := k)).toMonoidHom) (UhB.q k t) m)
    rw [h1, one_zpow] at h2
    exact h2
  have h : Subring.closure (hadicLusztigGenerators k C t) ≤
      (Int.castRingHom k).range.comap
        ((constantCoeff (R := k)).comp (UhB.counit k C t).toRingHom) := by
    rw [Subring.closure_le]
    rintro x (((⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨i, rfl | rfl⟩) | ⟨m, rfl⟩)
    · obtain ⟨z, hz⟩ := hd _ _ (UhB.counit_E k C t i) n
      exact ⟨z, hz.symm⟩
    · obtain ⟨z, hz⟩ := hd _ _ (UhB.counit_F k C t i) n
      exact ⟨z, hz.symm⟩
    · exact ⟨1, by simp [UhB.counit_K]⟩
    · exact ⟨1, by simp [UhB.counit_K_inv]⟩
    · exact ⟨1, by simp [hv]⟩
  obtain ⟨z, hz⟩ := h hx
  exact ⟨z, hz.symm⟩

/-- Counterexample. The constant `1 / 2` of the ground ring is not in the subring that the
generators span. -/
theorem half_notMem_closure [Nontrivial k] :
    algebraMap k⟦X⟧ (UhB k C t) (PowerSeries.C (algebraMap ℚ k (1 / 2))) ∉
      Subring.closure (hadicLusztigGenerators k C t) := by
  intro h
  obtain ⟨z, hz⟩ := exists_constantCoeff_counit_eq k C t h
  rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, constantCoeff_C,
    ← map_intCast (algebraMap ℚ k)] at hz
  have h2 : (1 / 2 : ℚ) = z := (algebraMap ℚ k).injective hz
  have h3 : (1 : ℤ) = 2 * z := by
    have : (1 : ℚ) = 2 * z := by linarith
    exact_mod_cast this
  omega

end Ring

section Field

variable (k : Type*) [Field k] [Algebra ℚ k] (C : CartanDatum I)

/-- The comparison homomorphism sends the power `q ^ m` of the variable to the power `v ^ m` of
`v = e^h`. -/
theorem fieldHom_zpow_tmul_one (m : ℤ) :
    Uq.IsHadicEmbedding.fieldHom k (((genericParameter ℚ ^ m : (RatFunc ℚ)ˣ) : RatFunc ℚ)) ⊗ₜ[k⟦X⟧]
        (1 : UhB k C 1) =
      Hadic.fracMk k (UhB k C 1)
        (algebraMap k⟦X⟧ (UhB k C 1) ((UhB.q k 1 ^ m : (k⟦X⟧)ˣ) : k⟦X⟧)) := by
  have h : Units.map (Uq.IsHadicEmbedding.fieldHom k : RatFunc ℚ →* FractionRing k⟦X⟧)
      (genericParameter ℚ ^ m) = UhB.qFrac k 1 ^ m := by
    rw [map_zpow, Uq.IsHadicEmbedding.map_fieldHom_genericParameter]
  have h' : UhB.qFrac k 1 ^ m =
      Units.map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)).toMonoidHom (UhB.q k 1 ^ m) := by
    rw [map_zpow]
    rfl
  rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]
  exact congrArg (fun u : (FractionRing k⟦X⟧)ˣ => (u : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] (1 : UhB k C 1))
    (h.trans h')

/-- The values at `e^h` of the Laurent polynomials with integer coefficients are in the subring that
the generators span. -/
theorem fieldHom_tmul_one_mem {a : RatFunc ℚ} (ha : a ∈ laurentSubalgebra ℤ ℚ) :
    Uq.IsHadicEmbedding.fieldHom k a ⊗ₜ[k⟦X⟧] (1 : UhB k C 1) ∈
      (Subring.closure (hadicLusztigGenerators k C 1)).map
        (Hadic.fracMk k (UhB k C 1)).toRingHom := by
  unfold laurentSubalgebra at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, x = ((genericParameter ℚ ^ m : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
      rcases hx with rfl | rfl
      · exact ⟨1, by rw [zpow_one]⟩
      · exact ⟨-1, by rw [zpow_neg_one]⟩
    exact ⟨_, Subring.subset_closure (Or.inr ⟨m, rfl⟩), (fieldHom_zpow_tmul_one k C m).symm⟩
  | algebraMap n =>
    rw [eq_intCast, map_intCast, ← Algebra.TensorProduct.intCast_def]
    exact intCast_mem _ n
  | add x y _ _ hx hy =>
    rw [map_add, TensorProduct.add_tmul]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    have := mul_mem hx hy
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul] at this
    rwa [map_mul]

/-- Link. At `t = 1` the subring that the generators span is the image of Lusztig's integral form of
the generic quantum group under the comparison homomorphism `q ↦ e^h`. -/
theorem map_toHadic_lusztigForm :
    (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)).toSubring.map (Uq.toHadic k C) =
      (Subring.closure (hadicLusztigGenerators k C 1)).map
        (Hadic.fracMk k (UhB k C 1)).toRingHom := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    change x ∈ Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) at hx
    unfold Uq.lusztigForm Uq.lusztigFormOver at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with (⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨μ, rfl⟩
      · exact ⟨_, Subring.subset_closure (Or.inl (Or.inl (Or.inl ⟨i, n, rfl⟩))),
          (Uq.toHadic_dividedPower_E k C i n).symm⟩
      · exact ⟨_, Subring.subset_closure (Or.inl (Or.inl (Or.inr ⟨i, n, rfl⟩))),
          (Uq.toHadic_dividedPower_F k C i n).symm⟩
      · induction μ using Finsupp.induction_linear with
        | zero => rw [Uq.K_zero, map_one]; exact one_mem _
        | add μ ν hμ hν => rw [← Uq.K_mul_K, map_mul]; exact mul_mem hμ hν
        | single i z =>
          refine ⟨_, ?_, (Uq.toHadic_K_single_int k C i z).symm⟩
          have h1 : (UhB.K k C 1 i : UhB k C 1) ∈
              Subring.closure (hadicLusztigGenerators k C 1) :=
            Subring.subset_closure (Or.inl (Or.inr ⟨i, Or.inl rfl⟩))
          have h2 : (((UhB.K k C 1 i)⁻¹ : (UhB k C 1)ˣ) : UhB k C 1) ∈
              Subring.closure (hadicLusztigGenerators k C 1) :=
            Subring.subset_closure (Or.inl (Or.inr ⟨i, Or.inr rfl⟩))
          cases z with
          | ofNat n =>
            rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
            exact pow_mem h1 n
          | negSucc n =>
            rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
            exact pow_mem h2 (n + 1)
    | algebraMap a =>
      have h := fieldHom_tmul_one_mem k C a.2
      rw [← Uq.toHadic_algebraMap] at h
      exact h
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  · rw [Subring.map_le_iff_le_comap, Subring.closure_le]
    rintro x (((⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨i, rfl | rfl⟩) | ⟨m, rfl⟩)
    · exact ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩)),
        Uq.toHadic_dividedPower_E k C i n⟩
    · exact ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩)),
        Uq.toHadic_dividedPower_F k C i n⟩
    · exact ⟨_, Algebra.subset_adjoin (Or.inr ⟨Finsupp.single i 1, rfl⟩),
        Uq.toHadic_K_single k C i⟩
    · refine ⟨_, Algebra.subset_adjoin (Or.inr ⟨Finsupp.single i (-1), rfl⟩),
        (Uq.toHadic_K_single_int k C i (-1)).trans ?_⟩
      rw [zpow_neg_one]
      rfl
    · have hm : ((genericParameter ℚ ^ m : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈ laurentSubalgebra ℤ ℚ := by
        have h1 : ((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈ laurentSubalgebra ℤ ℚ :=
          Algebra.subset_adjoin (Or.inl rfl)
        have h2 : (((genericParameter ℚ)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈ laurentSubalgebra ℤ ℚ :=
          Algebra.subset_adjoin (Or.inr rfl)
        cases m with
        | ofNat n =>
          rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
          exact pow_mem h1 n
        | negSucc n =>
          rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
          exact pow_mem h2 (n + 1)
      exact ⟨_, (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)).algebraMap_mem ⟨_, hm⟩,
        (Uq.toHadic_algebraMap k C _).trans (fieldHom_zpow_tmul_one k C m)⟩

end Field

end Published.QuantumGroup.HadicLusztigGeneratorsSanity
