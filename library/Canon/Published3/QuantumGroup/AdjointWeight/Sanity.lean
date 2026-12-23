/-
Tests of the weights of the elements of a quantum group.
-/
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Canon.Published3.QuantumGroup.AdjointWeight
import Canon.QuantumGroup.Grading
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.Lemmas.QuantumGroup.KBinomial
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.QuantumGroup.ReductiveRankOne
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples

/-!
# The weights of the elements of a quantum group, tested

The divided powers `E_i^(n)` and `F_i^(n)` have the weights `n α_i` and `-n α_i`, the `K μ` have
weight zero, and weights add up in products.  At a parameter that is not a root of unity, the
weight spaces are the parts of the grading of the quantum group by the root lattice.
-/

namespace Published3.AdjointWeightSanity

open _root_.QuantumGroup

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)

section Ring

variable (B : Type*) [CommRing B] (ζ : Bˣ)

/-- An element `x` has weight `wt` exactly when `K μ x K μ⁻¹ = ζ ^ (wt μ) x` for all `μ`. -/
theorem mem_iff_conj {wt : Λ →+ ℤ} {x : RestrictedUq R B ζ} :
    x ∈ adjointWeightSpace R B ζ wt ↔ ∀ μ, RestrictedUq.K R B ζ μ * x *
      RestrictedUq.K R B ζ (-μ) = ((ζ ^ wt μ : Bˣ) : B) • x := by
  refine forall_congr' fun μ => ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, smul_mul_assoc, mul_assoc, RestrictedUq.K_mul_K, add_neg_cancel, RestrictedUq.K_zero,
      mul_one]
  · rw [← smul_mul_assoc, ← h, mul_assoc _ (RestrictedUq.K R B ζ (-μ)), RestrictedUq.K_mul_K,
      neg_add_cancel, RestrictedUq.K_zero, mul_one]

/-- The divided power `E_i^(n)` has weight `n α_i`. -/
theorem E_mem (i : I) (n : ℕ) :
    RestrictedUq.E R B ζ i n ∈ adjointWeightSpace R B ζ (n • R.pairing i) := fun μ => by
  rw [RestrictedUq.K_mul_E, AddMonoidHom.nsmul_apply, nsmul_eq_mul, mul_comm, zpow_mul,
    zpow_natCast, Units.val_pow_eq_pow_val]

/-- The divided power `F_i^(n)` has weight `-n α_i`. -/
theorem F_mem (i : I) (n : ℕ) :
    RestrictedUq.F R B ζ i n ∈ adjointWeightSpace R B ζ (-(n • R.pairing i)) := fun μ => by
  rw [RestrictedUq.K_mul_F, AddMonoidHom.neg_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul,
    ← mul_neg, mul_comm, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]

/-- The elements `K ν` have weight zero. -/
theorem K_mem (ν : Λ) : RestrictedUq.K R B ζ ν ∈ adjointWeightSpace R B ζ 0 := fun μ => by
  rw [AddMonoidHom.zero_apply, zpow_zero, Units.val_one, one_smul, RestrictedUq.K_mul_K,
    RestrictedUq.K_mul_K, add_comm]

variable {R B ζ} in
/-- The weight of a product is the sum of the weights. -/
theorem mul_mem {wt wt' : Λ →+ ℤ} {x y : RestrictedUq R B ζ}
    (hx : x ∈ adjointWeightSpace R B ζ wt) (hy : y ∈ adjointWeightSpace R B ζ wt') :
    x * y ∈ adjointWeightSpace R B ζ (wt + wt') := fun μ => by
  rw [← mul_assoc, hx μ, smul_mul_assoc, mul_assoc, hy μ, mul_smul_comm, smul_smul,
    ← Units.val_mul, ← zpow_add, ← AddMonoidHom.add_apply, ← mul_assoc]

end Ring

section Field

variable (k : Type*) [Field k] (q : kˣ)

/-- In a family of independent subspaces, subspaces that together span are the whole ones. -/
theorem eq_of_le_of_iSupIndep {V ι : Type*} [AddCommGroup V] [Module k V] {A W : ι → Submodule k V}
    (hle : ∀ i, W i ≤ A i) (hA : iSupIndep A) (hW : ⨆ i, W i = ⊤) (i : ι) : A i = W i := by
  refine le_antisymm (fun x hx => ?_) (hle i)
  have h1 : x ∈ W i ⊔ ⨆ (j) (_ : j ≠ i), A j := by
    have h2 : (⊤ : Submodule k V) ≤ W i ⊔ ⨆ (j) (_ : j ≠ i), A j := by
      rw [← hW]
      refine iSup_le fun j => ?_
      by_cases hj : j = i
      · exact hj ▸ le_sup_left
      · exact (hle j).trans ((le_iSup₂ (f := fun j (_ : j ≠ i) => A j) j hj).trans le_sup_right)
    exact h2 trivial
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp h1
  have h3 : z = 0 := by
    refine (Submodule.disjoint_def.mp (hA i)) z ?_ hz
    simpa using (A i).sub_mem hx (hle i hy)
  rwa [h3, add_zero]

/-- Let `g μ` be invertible elements of an algebra that commute with each other, and `q` not a root
of unity.  If each `g μ` acts on the subspace `A i` by conjugation as `q ^ (wt i μ)`, for different
weights `wt i`, then smaller subspaces that together span the algebra are equal to the `A i`. -/
theorem eq_of_conj {U ι : Type*} [Ring U] [Algebra k U] {q : kˣ}
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {g : Λ → U} (h0 : g 0 = 1)
    (hg : ∀ μ ν, g μ * g ν = g (μ + ν)) {wt : ι → Λ →+ ℤ} (hwt : Function.Injective wt)
    {A W : ι → Submodule k U} (hA : ∀ i, ∀ x ∈ A i, ∀ μ, g μ * x = ((q ^ wt i μ : kˣ) : k) •
      (x * g μ)) (hle : ∀ i, W i ≤ A i) (hW : ∀ x, x ∈ ⨆ i, W i) (i : ι) : A i = W i := by
  let f : Λ → Module.End k U := fun μ => LinearMap.mulLeftRight k (g μ, g (-μ))
  have hf : ∀ μ x, f μ x = g μ * x * g (-μ) := fun μ x => by simp [f, mul_assoc]
  have hcomm : ∀ μ ν, Commute (f μ) (f ν) := fun μ ν => LinearMap.ext fun x => by
    simp only [Module.End.mul_apply, hf, mul_assoc, hg]
    simp only [← mul_assoc, hg, add_comm]
  have h1 := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f fun μ ν c =>
    Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm ν μ) c
  have h2 : Function.Injective fun (i : ι) (μ : Λ) => ((q ^ wt i μ : kˣ) : k) := by
    refine fun i j h => hwt (AddMonoidHom.ext fun μ => ?_)
    refine injective_zpow_iff_not_isOfFinOrder.mpr (fun h3 => ?_) (Units.ext (congrFun h μ))
    obtain ⟨n, hn, hn1⟩ := isOfFinOrder_iff_pow_eq_one.mp h3
    exact hq n hn.ne' hn1
  refine eq_of_le_of_iSupIndep k hle ((h1.comp h2).mono fun i x hx => ?_)
    (eq_top_iff.mpr fun x _ => hW x) i
  refine (Submodule.mem_iInf _).mpr fun μ => Module.End.mem_maxGenEigenspace _ _ _ |>.mpr ⟨1, ?_⟩
  rw [pow_one, LinearMap.sub_apply, hf, hA i x hx, smul_mul_assoc, mul_assoc, hg, add_neg_cancel,
    h0, mul_one, LinearMap.smul_apply, Module.End.one_apply, sub_self]

/-- The image of a product of generators has the weight that belongs to its degree. -/
theorem ofUq_prod_mem (hqi : ∀ i, ((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k) ≠ 0)
    {wt : Λ →+ Λ →+ ℤ} (hwt : ∀ i, wt (R.root i) = R.pairing i) (l : List (I ⊕ I ⊕ Λ)) :
    RestrictedUq.ofUq R k q hqi (l.map (Uq.generator k q R)).prod ∈
      adjointWeightSpace R k q (wt (l.map (Uq.symbolDegree R)).sum) := by
  induction l with
  | nil =>
    have h := K_mem R k q 0
    rw [RestrictedUq.K_zero] at h
    simpa only [List.map_nil, List.prod_nil, List.sum_nil, map_one, map_zero] using h
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, map_add]
    refine mul_mem ?_ ih
    rcases a with i | i | ν
    · have h := E_mem R k q i 1
      rw [one_smul] at h
      simpa [Uq.generator, Uq.symbolDegree, hwt] using h
    · have h := F_mem R k q i 1
      rw [one_smul] at h
      simpa [Uq.generator, Uq.symbolDegree, hwt] using h
    · simpa [Uq.generator, Uq.symbolDegree] using K_mem R k q ν

/-- At a parameter that is not a root of unity the quantum group maps onto its form with divided
powers. -/
theorem ofUq_surjective (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hqi : ∀ i, ((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k) ≠ 0) :
    Function.Surjective (RestrictedUq.ofUq R k q hqi) := by
  have hd : ∀ i, ∀ n : ℕ, n ≠ 0 → (q ^ C.d i) ^ n ≠ 1 := fun i n hn => by
    rw [← pow_mul]
    exact hq _ (mul_ne_zero (C.d_pos i).ne' hn)
  rw [← AlgHom.range_eq_top, eq_top_iff, ← RestrictedUq.adjoin_generators R k q,
    Algebra.adjoin_le_iff]
  rintro _ ((⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩)
  · have h := (RestrictedUq.ofUq R k q hqi).range.smul_mem
      ((RestrictedUq.ofUq R k q hqi).range.pow_mem ⟨_, RestrictedUq.ofUq_E R k q hqi i⟩ n)
      (qFactorial (q ^ C.d i) n)⁻¹
    rwa [RestrictedUq.E_one_pow, inv_smul_smul₀ (KBinomial.qFactorial_ne_zero (hd i) n)] at h
  · have h := (RestrictedUq.ofUq R k q hqi).range.smul_mem
      ((RestrictedUq.ofUq R k q hqi).range.pow_mem ⟨_, RestrictedUq.ofUq_F R k q hqi i⟩ n)
      (qFactorial (q ^ C.d i) n)⁻¹
    rwa [RestrictedUq.F_one_pow, inv_smul_smul₀ (KBinomial.qFactorial_ne_zero (hd i) n)] at h
  · exact ⟨_, RestrictedUq.ofUq_K R k q hqi μ⟩

/-- At a parameter that is not a root of unity the weight spaces are the parts of the grading of
the quantum group `U_q(𝔤)`: if the elements of the lattice are read as weights, with the `i`-th root
giving `α_i` and different elements giving different weights, then the elements of weight `μ` are
the images of the homogeneous elements of degree `μ`. -/
theorem adjointWeightSpace_eq_map (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hqi : ∀ i, ((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k) ≠ 0)
    {wt : Λ →+ Λ →+ ℤ} (hwt : ∀ i, wt (R.root i) = R.pairing i) (hinj : Function.Injective wt)
    (μ : Λ) : adjointWeightSpace R k q (wt μ) =
      (Uq.gradedPart k q R μ).map (RestrictedUq.ofUq R k q hqi).toLinearMap := by
  refine eq_of_conj k hq (RestrictedUq.K_zero R k q) (RestrictedUq.K_mul_K R k q) hinj
    (A := fun μ => adjointWeightSpace R k q (wt μ))
    (W := fun μ => Submodule.map (RestrictedUq.ofUq R k q hqi).toLinearMap (Uq.gradedPart k q R μ))
    (fun μ x hx => hx) (fun μ => ?_) (fun x => ?_) μ
  · rw [Submodule.map_le_iff_le_comap, Uq.gradedPart, Submodule.span_le]
    rintro _ ⟨l, rfl, rfl⟩
    exact ofUq_prod_mem R k q hqi hwt l
  · rw [← Submodule.map_iSup, Uq.iSup_gradedPart_eq_top]
    obtain ⟨y, rfl⟩ := ofUq_surjective R k q hq hqi x
    exact ⟨y, trivial, rfl⟩

/-- In type `A₁`, at a parameter that is not a root of unity, the elements of weight `n α` are the
images of the homogeneous elements of degree `n α`. -/
theorem adjointWeightSpace_sl2 (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hqi : ∀ i, ((q ^ (CartanDatum.typeA 1).d i : kˣ) : k) -
      (((q ^ (CartanDatum.typeA 1).d i)⁻¹ : kˣ) : k) ≠ 0) (n : ℤ) :
    adjointWeightSpace (RootDatum.rootLattice (CartanDatum.typeA 1)) k q
        (n • (RootDatum.rootLattice (CartanDatum.typeA 1)).pairing 0) =
      (Uq.gradedPart k q (RootDatum.rootLattice (CartanDatum.typeA 1)) (Finsupp.single 0 n)).map
        (RestrictedUq.ofUq _ k q hqi).toLinearMap := by
  set R := RootDatum.rootLattice (CartanDatum.typeA 1)
  have h := adjointWeightSpace_eq_map R k q hq hqi
    (wt := Finsupp.liftAddHom fun i => zmultiplesHom _ (R.pairing i))
    (fun i => by simp [R, RootDatum.rootLattice]) (fun μ ν h => ?_) (Finsupp.single 0 n)
  · simpa using h
  · have h2 : ∀ μ : Fin 1 →₀ ℤ, (Finsupp.liftAddHom (fun i => zmultiplesHom _ (R.pairing i)) μ)
        (Finsupp.single 0 1) = μ 0 * 2 := fun μ => by
      obtain ⟨m, rfl⟩ : ∃ m, μ = Finsupp.single 0 m := ⟨μ 0, Finsupp.ext fun i => by
        rw [Subsingleton.elim i 0, Finsupp.single_eq_same]⟩
      have h3 : R.pairing 0 (R.root 0) = 2 := Uq.pairing_root_self 0
      have h4 : R.root 0 = Finsupp.single 0 1 := rfl
      rw [← h4, Finsupp.liftAddHom_apply_single]
      simp [h3]
    have h1 := DFunLike.congr_fun h (Finsupp.single 0 1)
    rw [h2, h2] at h1
    refine Finsupp.ext fun i => ?_
    rw [Subsingleton.elim i 0]
    omega

/-- Over `ℚ` at `q = 2` the element `E` of the quantum group of `SL₂` does not have weight zero. -/
theorem E_notMem_zero : RestrictedUq.E ReductiveDatum.sl2.latticeDatum ℚ (Units.mk0 2 two_ne_zero)
    0 1 ∉ adjointWeightSpace ReductiveDatum.sl2.latticeDatum ℚ (Units.mk0 2 two_ne_zero) 0 := by
  intro h
  have h1 := ReductiveDatum.sl2.restrictedUq_eq_of_K_mul_E_eq_smul (Units.mk0 (2 : ℚ) two_ne_zero)
    1 rfl 0 (AddMonoidHom.id ℤ) _ (h (AddMonoidHom.id ℤ))
  norm_num [ReductiveDatum.sl2] at h1

end Field

end Published3.AdjointWeightSanity
