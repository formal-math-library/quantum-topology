import Canon.Published3.QuantumGroup.ToRestricted
import Canon.QuantumGroup.SmallQuantumGroup
import Canon.Lemmas.QuantumGroup.QNumberRootOfUnity
import Canon.Lemmas.QuantumGroup.RestrictedCartanPower
import Canon.Lemmas.QuantumGroup.RestrictedSmall
import Canon.Lemmas.QuantumGroup.RestrictedWeyl
import Canon.Lemmas.QuantumGroup.SerreLadder

/-!
# Tests for the homomorphism to the restricted quantum group

* The homomorphism is determined by its values on the generators, and its image is the small quantum
  group.
* At a root of unity of odd order `p > 1` it kills the powers `E_i ^ p` and `F_i ^ p`, which are not
  zero, and takes `K_i ^ (2 p)` to `1`. In type `A₁` the divided power `E^(p)` is not in its image.
* At a parameter for which no quantum factorial vanishes it is surjective.
-/

namespace Published3.ToRestrictedSanity

open QuantumGroup

section General

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (k : Type*) [Field k] (ζ : kˣ) (hζ : ∀ i, ζ ^ C.d i ≠ (ζ ^ C.d i)⁻¹)

/-- It is the only homomorphism that takes every generator to the element with the same name. -/
theorem eq_toRestrictedUq_iff (f : Uq k ζ R →ₐ[k] RestrictedUq R k ζ) :
    f = toRestrictedUq R k ζ hζ ↔ (∀ i, f (Uq.E k ζ R i) = RestrictedUq.E R k ζ i 1) ∧
      (∀ i, f (Uq.F k ζ R i) = RestrictedUq.F R k ζ i 1) ∧
      ∀ μ, f (Uq.K k ζ R μ) = RestrictedUq.K R k ζ μ := by
  have hE := RestrictedUq.ofUq_E R k ζ fun i h => hζ i (Units.ext (sub_eq_zero.1 h))
  have hF := RestrictedUq.ofUq_F R k ζ fun i h => hζ i (Units.ext (sub_eq_zero.1 h))
  have hK := RestrictedUq.ofUq_K R k ζ fun i h => hζ i (Units.ext (sub_eq_zero.1 h))
  refine ⟨?_, fun h => Uq.hom_ext (fun i => (h.1 i).trans (hE i).symm)
    (fun i => (h.2.1 i).trans (hF i).symm) fun μ => (h.2.2 μ).trans (hK μ).symm⟩
  rintro rfl
  exact ⟨hE, hF, hK⟩

theorem toRestrictedUq_E (i : I) :
    toRestrictedUq R k ζ hζ (Uq.E k ζ R i) = RestrictedUq.E R k ζ i 1 :=
  ((eq_toRestrictedUq_iff R k ζ hζ _).1 rfl).1 i

theorem toRestrictedUq_F (i : I) :
    toRestrictedUq R k ζ hζ (Uq.F k ζ R i) = RestrictedUq.F R k ζ i 1 :=
  ((eq_toRestrictedUq_iff R k ζ hζ _).1 rfl).2.1 i

theorem toRestrictedUq_K (μ : Λ) :
    toRestrictedUq R k ζ hζ (Uq.K k ζ R μ) = RestrictedUq.K R k ζ μ :=
  ((eq_toRestrictedUq_iff R k ζ hζ _).1 rfl).2.2 μ

/-- It takes the powers of `E_i` to the multiples `[n]! E_i^(n)` of the divided powers. -/
theorem toRestrictedUq_E_pow (i : I) (n : ℕ) : toRestrictedUq R k ζ hζ (Uq.E k ζ R i ^ n) =
    qFactorial (ζ ^ C.d i) n • RestrictedUq.E R k ζ i n := by
  rw [map_pow, toRestrictedUq_E, RestrictedUq.E_one_pow]

/-- At a root of unity of odd order `p > 1` it kills the `p`-th powers of the generators `E_i` and
`F_i`, and takes `K_i ^ (2 p)` to `1`. -/
theorem toRestrictedUq_pow (i : I) {p : ℕ} (hp : 1 < p) (hodd : Odd p)
    (h : IsPrimitiveRoot (ζ ^ C.d i) p) :
    toRestrictedUq R k ζ hζ (Uq.E k ζ R i ^ p) = 0 ∧
      toRestrictedUq R k ζ hζ (Uq.F k ζ R i ^ p) = 0 ∧
      toRestrictedUq R k ζ hζ (Uq.K k ζ R (R.root i) ^ (2 * p)) = 1 := by
  have h0 := qFactorial_eq_zero_of_pow_eq_one _ p (by omega) h.pow_eq_one
    (sq_ne_one_of_isPrimitiveRoot _ hp hodd h)
  rw [map_pow, map_pow, map_pow, toRestrictedUq_E, toRestrictedUq_F, toRestrictedUq_K]
  exact ⟨RestrictedUq.E_one_pow_eq_zero R k ζ i p h0, RestrictedUq.F_one_pow_eq_zero R k ζ i p h0,
    RestrictedUq.K_root_pow_eq_one R k ζ i hodd h⟩

/-- At such a root of unity it is not injective. -/
theorem not_injective (i : I) {p : ℕ} (hp : 1 < p) (hodd : Odd p)
    (h : IsPrimitiveRoot (ζ ^ C.d i) p) : ¬ Function.Injective (toRestrictedUq R k ζ hζ) :=
  fun hi => Uq.pow_E_ne_zero R i p
    (hi ((toRestrictedUq_pow R k ζ hζ i hp hodd h).1.trans (map_zero _).symm))

/-- At a parameter for which no quantum factorial vanishes it is surjective. -/
theorem surjective (h : ∀ i n, qFactorial (ζ ^ C.d i) n ≠ 0) :
    Function.Surjective (toRestrictedUq R k ζ hζ) := by
  rw [← AlgHom.range_eq_top, eq_top_iff, ← RestrictedUq.adjoin_generators R k ζ,
    Algebra.adjoin_le_iff]
  rintro _ ((⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩)
  · refine (AlgHom.mem_range _).2 ⟨(qFactorial (ζ ^ C.d i) n)⁻¹ • Uq.E k ζ R i ^ n, ?_⟩
    rw [map_smul, toRestrictedUq_E_pow, inv_smul_smul₀ (h i n)]
  · refine (AlgHom.mem_range _).2 ⟨(qFactorial (ζ ^ C.d i) n)⁻¹ • Uq.F k ζ R i ^ n, ?_⟩
    rw [map_smul, map_pow, toRestrictedUq_F, RestrictedUq.F_one_pow, inv_smul_smul₀ (h i n)]
  · exact (AlgHom.mem_range _).2 ⟨_, toRestrictedUq_K R k ζ hζ μ⟩

end General

section RootLattice

variable {I : Type*} (C : CartanDatum I) (k : Type*) [Field k] (ζ : kˣ)
  (hζ : ∀ i, ζ ^ C.d i ≠ (ζ ^ C.d i)⁻¹)

/-- Over the root lattice its image is the small quantum group. -/
theorem range_toRestrictedUq :
    (toRestrictedUq (RootDatum.rootLattice C) k ζ hζ).range = C.smallQuantumGroup k ζ := by
  refine (RestrictedUq.range_ofUq _ k ζ _).trans (le_antisymm (Algebra.adjoin_le ?_)
    (Algebra.adjoin_le ?_))
  · rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
    · exact RestrictedUq.K_mem_of_single_mem C k ζ (C.smallQuantumGroup k ζ)
        (fun i => Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))
        (fun i => Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)) μ
  · rintro x (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)

end RootLattice

/-- In type `A₁`, at a root of unity of odd order `p > 1`, the divided power `E^(p)` is not in the
image. -/
theorem typeA_one_not_mem_range {k : Type*} [Field k] (ζ : kˣ)
    (hζ : ∀ i, ζ ^ (CartanDatum.typeA 1).d i ≠ (ζ ^ (CartanDatum.typeA 1).d i)⁻¹) {p : ℕ}
    (hp : 1 < p) (hodd : Odd p) (h : IsPrimitiveRoot (ζ : k) p) :
    RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ 0 p ∉
      (toRestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ hζ).range := by
  rw [toRestrictedUq, RestrictedUq.range_ofUq]
  exact RestrictedUq.E_not_mem_adjoin_typeA_one k ζ hp hodd h

/-- In type `A₁` at the parameter `2` it pulls back the two-dimensional Weyl module to the standard
representation. -/
theorem typeA_one_standard : ∀ h,
    let f := (RestrictedUq.weylRep ℚ (.mk0 2 two_ne_zero) 1).comp
      (toRestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ (.mk0 2 two_ne_zero) h)
    f (Uq.E ℚ _ _ 0) = !![0, 1; 0, 0] ∧ f (Uq.F ℚ _ _ 0) = !![0, 0; 1, 0] ∧
      f (Uq.K ℚ _ _ (Finsupp.single 0 1)) = !![2, 0; 0, 1 / 2] := by
  intro h f
  refine ⟨?_, ?_, ?_⟩
  · refine (congrArg _ (toRestrictedUq_E _ ℚ _ h 0)).trans
      ((RestrictedUq.weylRep_E ℚ _ 1 1).trans ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Sl2Weyl.EDiv_apply]
  · refine (congrArg _ (toRestrictedUq_F _ ℚ _ h 0)).trans
      ((RestrictedUq.weylRep_F ℚ _ 1 1).trans ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Sl2Weyl.FDiv_apply]
  · refine (congrArg _ (toRestrictedUq_K _ ℚ _ h _)).trans
      ((RestrictedUq.weylRep_K_root ℚ _ 1).trans ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Sl2Weyl.K]

end Published3.ToRestrictedSanity
