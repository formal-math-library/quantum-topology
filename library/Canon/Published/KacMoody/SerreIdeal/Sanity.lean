import Canon.Published.KacMoody.SerreIdeal
import Canon.Lemmas.KacMoody.Enveloping
import Mathlib.Algebra.Lie.SerreConstruction
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NoncommRing

/-!
# Tests for the Serre ideal

The homomorphisms from the free algebra that vanish on the ideal are the families that satisfy the
Serre relations.  Over the rational numbers the quotient by the ideal is the positive part of the
enveloping algebra of the Kac–Moody algebra.  The ideal is written out for the entries `0` and `-1`,
and in type `A₂` it does not contain the commutator of the generators.
-/

namespace Published.KacMoody.SerreIdealSanity

open FreeAlgebra (ι)

variable {I k : Type*} [CommRing k] (A : Matrix I I ℤ)

/-- The iterated commutator under a homomorphism of algebras. -/
theorem map_ad_iterate {B C : Type*} [Ring B] [Ring C] (f : B →+* C) (x y : B) (n : ℕ) :
    f ((⁅x, ·⁆)^[n] y) = (⁅f x, ·⁆)^[n] (f y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, Ring.lie_def,
      Ring.lie_def, map_sub, map_mul, map_mul]

/-- The Serre elements belong to the ideal. -/
theorem serre_mem {i j : I} (h : i ≠ j) :
    (⁅ι k i, ·⁆)^[(-A i j).toNat + 1] (ι k j) ∈ serreIdeal k A :=
  TwoSidedIdeal.subset_span ⟨i, j, h, rfl⟩

/-- The universal property: a family of elements of an algebra satisfies the Serre relations
exactly when the homomorphism from the free algebra that it defines vanishes on the ideal. -/
theorem lift_eq_zero_iff {B : Type*} [Ring B] [Algebra k B] (x : I → B) :
    (∀ p ∈ serreIdeal k A, FreeAlgebra.lift k x p = 0) ↔
      ∀ i j, i ≠ j → (⁅x i, ·⁆)^[(-A i j).toNat + 1] (x j) = 0 := by
  have key : ∀ i j, FreeAlgebra.lift k x ((⁅ι k i, ·⁆)^[(-A i j).toNat + 1] (ι k j)) =
      (⁅x i, ·⁆)^[(-A i j).toNat + 1] (x j) := fun i j => by
    have := map_ad_iterate (FreeAlgebra.lift k x : FreeAlgebra k I →+* B) (ι k i) (ι k j)
      ((-A i j).toNat + 1)
    simpa using this
  constructor
  · intro h i j hij
    rw [← key]
    exact h _ (serre_mem A hij)
  · intro h
    have h1 : serreIdeal k A ≤ TwoSidedIdeal.ker (FreeAlgebra.lift k x) := by
      refine TwoSidedIdeal.span_le.mpr ?_
      rintro _ ⟨i, j, hij, rfl⟩
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, key, h i j hij]
    exact fun p hp => (TwoSidedIdeal.mem_ker _).mp (h1 hp)

/-- Over the rational numbers the iterated commutator is, up to a scalar, the alternating sum of
divided powers in the Serre relation of a quantum group at `v = 1`. -/
theorem ad_iterate_eq {B : Type*} [Ring B] [Algebra ℚ B] (x y : B) (n : ℕ) :
    (⁅x, ·⁆)^[n] y = ((-1) ^ n * n.factorial : ℚ) • _root_.KacMoody.serreSum x y n := by
  have h : ∀ z, (⁅x, ·⁆)^[n] z =
      ((LinearMap.mulLeft ℚ x + (-1 : ℚ) • LinearMap.mulRight ℚ x) ^ n) z := by
    induction n with
    | zero => exact fun z => rfl
    | succ n ih =>
      intro z
      rw [Function.iterate_succ_apply', pow_succ', Module.End.mul_apply, ih]
      simp [Ring.lie_def, sub_eq_add_neg]
  rw [h, ((LinearMap.commute_mulLeft_right x x).smul_right (-1 : ℚ)).add_pow',
    _root_.KacMoody.serreSum, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  subst hp
  have hc : (((p.1 + p.2).choose p.1 : ℕ) : ℚ) =
      ((p.1 + p.2).factorial : ℚ) * ((p.1.factorial : ℚ)⁻¹ * (p.2.factorial : ℚ)⁻¹) := by
    rw [Nat.cast_add_choose, div_eq_mul_inv, mul_inv]
  have hs : (-1 : ℚ) ^ (p.1 + p.2) * (-1) ^ p.1 = (-1) ^ p.2 := by
    rw [pow_add, mul_right_comm, ← mul_pow]
    norm_num
  simp only [_root_.KacMoody.dividedPowerB, smul_pow, LinearMap.pow_mulLeft,
    LinearMap.pow_mulRight, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc]
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, hc, ← hs]
  congr 1
  ring

/-- The quotient of the free algebra by the Serre ideal is the positive part of the enveloping
algebra of the Kac–Moody algebra: over the rational numbers the ideal is the kernel of the map from
the free algebra onto `KacMoody.EnvelopingPos`. -/
theorem mem_serreIdeal_iff (p : FreeAlgebra ℚ I) :
    p ∈ serreIdeal ℚ A ↔ _root_.KacMoody.EnvelopingPos.mk A p = 0 := by
  have hmk : FreeAlgebra.lift ℚ (_root_.KacMoody.EnvelopingPos.e A) =
      _root_.KacMoody.EnvelopingPos.mk A := by
    ext i
    simp
  constructor
  · intro hp
    rw [← hmk]
    refine (lift_eq_zero_iff A _).mpr (fun i j hij => ?_) p hp
    rw [ad_iterate_eq, _root_.KacMoody.EnvelopingPos.serre A hij, smul_zero]
  · intro hp
    let f : FreeAlgebra ℚ I →ₐ[ℚ] (serreIdeal ℚ A).ringCon.Quotient :=
      (serreIdeal ℚ A).ringCon.mkₐ ℚ
    have hf : ∀ q, f q = 0 ↔ q ∈ serreIdeal ℚ A := fun q => by
      rw [← map_zero f, TwoSidedIdeal.mem_iff]
      exact RingCon.eq _
    have hx : ∀ i j, i ≠ j → _root_.KacMoody.serreSum (f (ι ℚ i)) (f (ι ℚ j))
        ((-A i j).toNat + 1) = 0 := by
      intro i j hij
      have h := (hf _).mpr (serre_mem (k := ℚ) A hij)
      have h1 := map_ad_iterate f.toRingHom (ι ℚ i) (ι ℚ j) ((-A i j).toNat + 1)
      rw [ad_iterate_eq (f.toRingHom _)] at h1
      have h2 := h1.symm.trans h
      rwa [smul_eq_zero_iff_right] at h2
      positivity
    have hlift : (_root_.KacMoody.EnvelopingPos.lift _ hx).comp
        (_root_.KacMoody.EnvelopingPos.mk A) = f := by
      ext i
      simp
    rw [← hf, ← hlift, AlgHom.comp_apply, hp, map_zero]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The ideal vanishes in the universal enveloping algebra of the Lie algebra that Mathlib attaches
to the matrix, under the map that sends `x i` to the Chevalley generator `E i`. -/
theorem lift_enveloping_eq_zero [DecidableEq I] (p : FreeAlgebra k I) (hp : p ∈ serreIdeal k A) :
    FreeAlgebra.lift k (fun i => UniversalEnvelopingAlgebra.ι k
      (LieSubmodule.Quotient.mk (N := CartanMatrix.Relations.toIdeal k A)
        (FreeLieAlgebra.of k (.E i)) : Matrix.ToLieAlgebra k A)) p = 0 := by
  refine (lift_eq_zero_iff A _).mpr (fun i j hij => ?_) p hp
  let m : FreeLieAlgebra k (CartanMatrix.Generators I) → Matrix.ToLieAlgebra k A := fun z =>
    LieSubmodule.Quotient.mk (N := CartanMatrix.Relations.toIdeal k A) z
  let u : FreeLieAlgebra k (CartanMatrix.Generators I) →
      UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k A) := fun z =>
    UniversalEnvelopingAlgebra.ι k (m z)
  have hu : ∀ y z, u ⁅y, z⁆ = ⁅u y, u z⁆ := fun y z =>
    LieHom.map_lie (UniversalEnvelopingAlgebra.ι k) (m y) (m z)
  have key : ∀ (y z) (n : ℕ), u ((LieAlgebra.ad k _ y ^ n) z) = (⁅u y, ·⁆)^[n] (u z) := by
    intro y z n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply, hu, ih,
        Function.iterate_succ_apply']
  let E : I → FreeLieAlgebra k (CartanMatrix.Generators I) := fun i => FreeLieAlgebra.of k (.E i)
  have h := key (E i) ⁅E i, E j⁆ (-A i j).toNat
  rw [hu] at h
  refine h.symm.trans ?_
  have h0 : (LieAlgebra.ad k _ (E i) ^ (-A i j).toNat) ⁅E i, E j⁆ ∈
      CartanMatrix.Relations.toIdeal k A :=
    LieSubmodule.subset_lieSpan (Or.inl (Or.inr ⟨(i, j), rfl⟩))
  have h1 : m ((LieAlgebra.ad k _ (E i) ^ (-A i j).toNat) ⁅E i, E j⁆) = 0 :=
    (LieSubmodule.Quotient.mk_eq_zero _).mpr h0
  exact (congrArg (UniversalEnvelopingAlgebra.ι k) h1).trans (map_zero _)

/-- The generators do not belong to the ideal. -/
theorem ι_not_mem [Nontrivial k] (i : I) : ι k i ∉ serreIdeal k A := by
  intro h
  have h1 := (lift_eq_zero_iff (k := k) A (fun _ => (1 : k))).mpr (fun i j _ => by
    rw [Function.iterate_succ_apply', Ring.lie_def, one_mul, mul_one, sub_self]) _ h
  rw [FreeAlgebra.lift_ι_apply] at h1
  exact one_ne_zero h1

/-- For an entry `A i j = 0` the commutator of `x i` and `x j` belongs to the ideal. -/
theorem commutator_mem {i j : I} (hij : i ≠ j) (h : A i j = 0) :
    ι k i * ι k j - ι k j * ι k i ∈ serreIdeal k A := by
  have h1 := serre_mem (k := k) A hij
  rwa [h] at h1

/-- For an entry `A i j = -1` the element `x i² x j - 2 x i x j x i + x j x i²` belongs to the
ideal. -/
theorem cubic_mem {i j : I} (hij : i ≠ j) (h : A i j = -1) :
    ι k i ^ 2 * ι k j - 2 * (ι k i * ι k j * ι k i) + ι k j * ι k i ^ 2 ∈ serreIdeal k A := by
  have h1 := serre_mem (k := k) A hij
  rw [h] at h1
  convert h1 using 1
  change _ = ⁅ι k i, ⁅ι k i, ι k j⁆⁆
  simp only [Ring.lie_def]
  noncomm_ring

/-- In type `A₂` the two generators do not commute modulo the ideal: they act by the matrix units
`E₁₂` and `E₂₃`, which satisfy the Serre relations. -/
theorem A2_commutator_not_mem [Nontrivial k] :
    ι k 0 * ι k 1 - ι k 1 * ι k 0 ∉ serreIdeal k !![2, -1; -1, 2] := by
  intro h
  have h1 := (lift_eq_zero_iff (k := k) !![2, -1; -1, 2]
    ![(Matrix.single 0 1 1 : Matrix (Fin 3) (Fin 3) k), Matrix.single 1 2 1]).mpr (fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change ⁅(Matrix.single 0 1 1 : Matrix (Fin 3) (Fin 3) k), ⁅_, Matrix.single 1 2 1⁆⁆ = 0
        simp [Ring.lie_def]
      · change ⁅(Matrix.single 1 2 1 : Matrix (Fin 3) (Fin 3) k), ⁅_, Matrix.single 0 1 1⁆⁆ = 0
        simp [Ring.lie_def]
      · exact absurd rfl hij) _ h
  have h2 := congrFun (congrFun h1 0) 2
  simp at h2

end Published.KacMoody.SerreIdealSanity
