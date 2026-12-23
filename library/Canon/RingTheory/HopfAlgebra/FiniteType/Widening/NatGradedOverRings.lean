/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/LinearAlgebra/CliffordAlgebra/Grading.lean
  Copyright (c) 2021 Eric Wieser. Authors: Eric Wieser
-/
import Canon.RingTheory.HopfAlgebra.FiniteType
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra

open DirectSum TensorProduct

namespace HopfAlgebraFiniteTypeWidening.NatGraded

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The polynomial-degree grading `Sⁿ(M) = (range ι)ⁿ` of the symmetric algebra `S(M)`.

Catalogue: qt-def-hopf-algebra-2. -/
abbrev symGrading : ℕ → Submodule R (SymmetricAlgebra R M) :=
  fun n ↦ LinearMap.range (SymmetricAlgebra.ι R M) ^ n

/-- The generators `ι m`, placed in degree `1` of the direct sum of the components.

Catalogue: qt-def-hopf-algebra-2. -/
noncomputable def gradedι : M →ₗ[R] ⨁ i : ℕ, symGrading R M i :=
  DirectSum.lof R ℕ (fun i ↦ symGrading R M i) 1 ∘ₗ
    (SymmetricAlgebra.ι R M).codRestrict _ fun m ↦ by
      simpa only [pow_one] using LinearMap.mem_range_self _ m

/-- The value of `gradedι` at a generator.

Catalogue: qt-def-hopf-algebra-2. -/
theorem gradedι_apply (m : M) :
    gradedι R M m = DirectSum.of (fun i : ℕ ↦ symGrading R M i) 1
      ⟨SymmetricAlgebra.ι R M m, by simpa only [pow_one] using LinearMap.mem_range_self _ m⟩ :=
  rfl

/-- The symmetric algebra is a graded algebra for the polynomial-degree grading.

Catalogue: qt-def-hopf-algebra-2. -/
noncomputable instance gradedAlgebra : GradedAlgebra (symGrading R M) :=
  GradedAlgebra.ofAlgHom _ (SymmetricAlgebra.lift (gradedι R M))
    (by
      ext m
      change DirectSum.coeAlgHom _ (SymmetricAlgebra.lift (gradedι R M)
        (SymmetricAlgebra.ι R M m)) = SymmetricAlgebra.ι R M m
      rw [SymmetricAlgebra.lift_ι_apply, gradedι_apply, DirectSum.coeAlgHom_of])
    fun i x ↦ by
    obtain ⟨x, hx⟩ := x
    dsimp only [Subtype.coe_mk, DirectSum.lof_eq_of]
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      rw [AlgHom.commutes, DirectSum.algebraMap_apply]; rfl
    | add x y i hx hy ihx ihy =>
      rw [map_add, ihx, ihy, ← map_add]
      rfl
    | mem_mul m hm i x hx ih =>
      obtain ⟨_, rfl⟩ := hm
      rw [map_mul, ih, SymmetricAlgebra.lift_ι_apply, gradedι_apply, DirectSum.of_mul_of]
      exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (add_comm _ _) rfl)

/-- The spans `∑_{p+q=n} Sᵖ ⊗ S^q` multiply as the degrees add.

Catalogue: qt-def-hopf-algebra-2. -/
theorem tensorAntidiagonal_mul_le (m n : ℕ) :
    Submodule.tensorAntidiagonal (symGrading R M) m *
        Submodule.tensorAntidiagonal (symGrading R M) n ≤
      Submodule.tensorAntidiagonal (symGrading R M) (m + n) := by
  simp only [Submodule.tensorAntidiagonal, Submodule.iSup_mul, Submodule.mul_iSup]
  refine iSup₂_le fun pq hpq ↦ iSup₂_le fun pq' hpq' ↦ ?_
  rw [Submodule.map₂_eq_span_image2, Submodule.map₂_eq_span_image2, Submodule.span_mul_span,
    Submodule.span_le]
  rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, _, ⟨c, hc, d, hd, rfl⟩, rfl⟩
  refine Submodule.mem_iSup_of_mem (pq'.1 + pq.1, pq'.2 + pq.2)
    (Submodule.mem_iSup_of_mem (by simp only; omega) ?_)
  simp only [TensorProduct.mk_apply, Algebra.TensorProduct.tmul_mul_tmul]
  exact Submodule.apply_mem_map₂ _ (SetLike.GradedMul.mul_mem ha hc)
    (SetLike.GradedMul.mul_mem hb hd)

/-- A pure tensor of homogeneous elements lies in the span of its total degree.

Catalogue: qt-def-hopf-algebra-2. -/
theorem mem_tensorAntidiagonal {a b : SymmetricAlgebra R M} {p q n : ℕ}
    (ha : a ∈ symGrading R M p) (hb : b ∈ symGrading R M q) (h : p + q = n) :
    a ⊗ₜ[R] b ∈ Submodule.tensorAntidiagonal (symGrading R M) n :=
  Submodule.mem_iSup_of_mem (p, q)
    (Submodule.mem_iSup_of_mem h (Submodule.apply_mem_map₂ (TensorProduct.mk R _ _) ha hb))

/-- The coproduct sends `Sⁿ` into `∑_{p+q=n} Sᵖ ⊗ S^q`.

Catalogue: qt-def-hopf-algebra-2. -/
theorem comul_mem_symGrading (n : ℕ) (a : SymmetricAlgebra R M) (ha : a ∈ symGrading R M n) :
    Coalgebra.comul (R := R) a ∈ Submodule.tensorAntidiagonal (symGrading R M) n := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [Bialgebra.comul_algebraMap, Algebra.TensorProduct.algebraMap_apply]
    exact mem_tensorAntidiagonal R M (SetLike.algebraMap_mem_graded _ r)
      (SetLike.GradedOne.one_mem) rfl
  | add x y i hx hy ihx ihy =>
    rw [map_add]; exact add_mem ihx ihy
  | mem_mul m hm i x hx ih =>
    obtain ⟨v, rfl⟩ := hm
    rw [Bialgebra.comul_mul, Nat.succ_eq_one_add]
    refine tensorAntidiagonal_mul_le R M 1 i (Submodule.mul_mem_mul ?_ ih)
    have hv : SymmetricAlgebra.ι R M v ∈ symGrading R M 1 := by
      simpa only [pow_one] using LinearMap.mem_range_self _ v
    rw [SymmetricAlgebra.comul_ι]
    exact add_mem (mem_tensorAntidiagonal R M hv SetLike.GradedOne.one_mem rfl)
      (mem_tensorAntidiagonal R M SetLike.GradedOne.one_mem hv rfl)

/-- The counit vanishes on `Sᵏ` for `k ≠ 0`.

Catalogue: qt-def-hopf-algebra-2. -/
theorem counit_eq_zero_symGrading (k : ℕ) (hk : k ≠ 0) (a : SymmetricAlgebra R M)
    (ha : a ∈ symGrading R M k) : Coalgebra.counit (R := R) a = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  simp only [symGrading, pow_succ'] at ha
  refine Submodule.mul_induction_on ha (fun m hm x _ ↦ ?_) (fun x y hx hy ↦ ?_)
  · obtain ⟨v, rfl⟩ := hm
    rw [Bialgebra.counit_mul, SymmetricAlgebra.counit_ι, zero_mul]
  · rw [map_add, hx, hy, add_zero]

/-- The symmetric algebra `S(M)` over a commutative semiring `R`, with primitive generators and
graded by polynomial degree, is an `ℕ`-graded bialgebra, `NatGradedBialgebra (symGrading R M)`.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §A.2.7,
unnumbered Definition (pdf p. 480).
Catalogue: qt-def-hopf-algebra-2. -/
noncomputable instance natGradedBialgebra : NatGradedBialgebra (symGrading R M) :=
  { gradedAlgebra R M with
    comul_mem := comul_mem_symGrading R M
    counit_eq_zero := counit_eq_zero_symGrading R M }

/-- Over the ring `ℤ`, which is not a field: `ℤ[x] = S(ℤ)`, graded by degree, is a Hopf algebra in
the source's sense (`NatGradedBialgebra`), and the source's assumption fails, `¬ IsField ℤ`.
The instance is not degenerate: the generator `x = ι 1` is a nonzero element of degree `1`.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §A.2.7,
unnumbered Definition (pdf p. 480).
Catalogue: qt-def-hopf-algebra-2. -/
theorem natGradedBialgebra_int_not_isField :
    Nonempty (NatGradedBialgebra (symGrading ℤ ℤ)) ∧
      SymmetricAlgebra.ι ℤ ℤ 1 ∈ symGrading ℤ ℤ 1 ∧ SymmetricAlgebra.ι ℤ ℤ 1 ≠ 0 ∧
      ¬ IsField ℤ := by
  refine ⟨⟨inferInstance⟩, by simpa only [pow_one] using LinearMap.mem_range_self _ 1,
    fun h ↦ ?_, Int.not_isField⟩
  have hι := SymmetricAlgebra.equivMvPolynomial_ι_apply (Module.Basis.singleton Unit ℤ) ()
  rw [Module.Basis.singleton_apply, h, map_zero] at hι
  exact MvPolynomial.X_ne_zero () hι.symm

/-- Over the field `ZMod 2`, which is not of characteristic zero: `𝔽₂[x] = S(𝔽₂)`, graded by
degree, is a Hopf algebra in the source's sense (`NatGradedBialgebra`), and the source's
assumption fails, `¬ CharZero (ZMod 2)`.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §A.2.7,
unnumbered Definition (pdf p. 480).
Catalogue: qt-def-hopf-algebra-2. -/
theorem natGradedBialgebra_zmod_two_not_charZero :
    Nonempty (NatGradedBialgebra (symGrading (ZMod 2) (ZMod 2))) ∧ ¬ CharZero (ZMod 2) := by
  refine ⟨⟨inferInstance⟩, fun h ↦ ?_⟩
  have h2 : ((2 : ℕ) : ZMod 2) = ((0 : ℕ) : ZMod 2) := rfl
  exact absurd (Nat.cast_injective (R := ZMod 2) h2) (by decide)

/-- An instance inside the source's regime: over `ℚ`, a field of characteristic zero, `ℚ[x] = S(ℚ)`
graded
by degree is a Hopf algebra in the source's sense.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §A.2.7,
unnumbered Definition (pdf p. 480).
Catalogue: qt-def-hopf-algebra-2. -/
theorem natGradedBialgebra_rat :
    Nonempty (NatGradedBialgebra (symGrading ℚ ℚ)) ∧ IsField ℚ ∧ CharZero ℚ :=
  ⟨⟨inferInstance⟩, Field.toIsField ℚ, inferInstance⟩

end HopfAlgebraFiniteTypeWidening.NatGraded
