/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/LinearAlgebra/CliffordAlgebra/Grading.lean
  Copyright (c) 2021 Eric Wieser. Authors: Eric Wieser
-/
import Canon.RingTheory.HopfAlgebra.FiniteType
import Mathlib.Data.Rat.Defs
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Noetherian.Basic

open DirectSum TensorProduct

namespace HopfAlgebraFiniteTypeWidening.GradedDual

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

abbrev symGrading : ℕ → Submodule R (SymmetricAlgebra R M) :=
  fun n ↦ LinearMap.range (SymmetricAlgebra.ι R M) ^ n

noncomputable def gradedι : M →ₗ[R] ⨁ i : ℕ, symGrading R M i :=
  DirectSum.lof R ℕ (fun i ↦ symGrading R M i) 1 ∘ₗ
    (SymmetricAlgebra.ι R M).codRestrict _ fun m ↦ by
      simpa only [pow_one] using LinearMap.mem_range_self _ m

theorem gradedι_apply (m : M) :
    gradedι R M m = DirectSum.of (fun i : ℕ ↦ symGrading R M i) 1
      ⟨SymmetricAlgebra.ι R M m, by simpa only [pow_one] using LinearMap.mem_range_self _ m⟩ :=
  rfl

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

theorem mem_tensorAntidiagonal {a b : SymmetricAlgebra R M} {p q n : ℕ}
    (ha : a ∈ symGrading R M p) (hb : b ∈ symGrading R M q) (h : p + q = n) :
    a ⊗ₜ[R] b ∈ Submodule.tensorAntidiagonal (symGrading R M) n :=
  Submodule.mem_iSup_of_mem (p, q)
    (Submodule.mem_iSup_of_mem h (Submodule.apply_mem_map₂ (TensorProduct.mk R _ _) ha hb))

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

theorem counit_eq_zero_symGrading (k : ℕ) (hk : k ≠ 0) (a : SymmetricAlgebra R M)
    (ha : a ∈ symGrading R M k) : Coalgebra.counit (R := R) a = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  simp only [symGrading, pow_succ'] at ha
  refine Submodule.mul_induction_on ha (fun m hm x _ ↦ ?_) (fun x y hx hy ↦ ?_)
  · obtain ⟨v, rfl⟩ := hm
    rw [Bialgebra.counit_mul, SymmetricAlgebra.counit_ι, zero_mul]
  · rw [map_add, hx, hy, add_zero]

noncomputable instance natGradedBialgebra : NatGradedBialgebra (symGrading R M) :=
  { gradedAlgebra R M with
    comul_mem := comul_mem_symGrading R M
    counit_eq_zero := counit_eq_zero_symGrading R M }

theorem counit_mem_gradedDual_symGrading_nat :
    (Coalgebra.counit : Module.Dual ℚ (SymmetricAlgebra ℚ (ℕ →₀ ℚ))) ∈
        DirectSum.dualComponent (symGrading ℚ (ℕ →₀ ℚ)) 0 ∧
      (Coalgebra.counit : Module.Dual ℚ (SymmetricAlgebra ℚ (ℕ →₀ ℚ))) ∈
        DirectSum.gradedDual (symGrading ℚ (ℕ →₀ ℚ)) ∧
      WithConv.toConv (Coalgebra.counit : Module.Dual ℚ (SymmetricAlgebra ℚ (ℕ →₀ ℚ))) ∈
        DirectSum.gradedDualSubalgebra (symGrading ℚ (ℕ →₀ ℚ)) ∧
      (Coalgebra.counit : Module.Dual ℚ (SymmetricAlgebra ℚ (ℕ →₀ ℚ))) ≠ 0 := by
  have h0 : (Coalgebra.counit : Module.Dual ℚ (SymmetricAlgebra ℚ (ℕ →₀ ℚ))) ∈
      DirectSum.dualComponent (symGrading ℚ (ℕ →₀ ℚ)) 0 := by
    simp only [DirectSum.dualComponent, Submodule.mem_iInf, Submodule.mem_dualAnnihilator]
    intro j hj a ha
    exact GradedCoalgebra.counit_eq_zero j hj a ha
  have hW : (Coalgebra.counit : Module.Dual ℚ (SymmetricAlgebra ℚ (ℕ →₀ ℚ))) ∈
      DirectSum.gradedDual (symGrading ℚ (ℕ →₀ ℚ)) :=
    Submodule.mem_iSup_of_mem 0 h0
  refine ⟨h0, hW, hW, fun h ↦ ?_⟩
  have h1 := LinearMap.congr_fun h 1
  rw [Bialgebra.counit_one, LinearMap.zero_apply] at h1
  exact one_ne_zero h1

theorem not_isFiniteType_symGrading_nat :
    ¬ NatGradedBialgebra.IsFiniteType (symGrading ℚ (ℕ →₀ ℚ)) := by
  intro h
  have h1 := h.finite 1
  let b : Module.Basis ℕ ℚ (ℕ →₀ ℚ) := Finsupp.basisSingleOne
  let v : ℕ → symGrading ℚ (ℕ →₀ ℚ) 1 := fun i ↦
    ⟨SymmetricAlgebra.ι ℚ (ℕ →₀ ℚ) (b i), by
      simpa only [pow_one] using LinearMap.mem_range_self _ (b i)⟩
  have hv : LinearIndependent ℚ v := by
    refine LinearIndependent.of_comp
      ((SymmetricAlgebra.equivMvPolynomial b).toLinearMap ∘ₗ
        (symGrading ℚ (ℕ →₀ ℚ) 1).subtype) ?_
    have hX : (⇑((SymmetricAlgebra.equivMvPolynomial b).toLinearMap ∘ₗ
        (symGrading ℚ (ℕ →₀ ℚ) 1).subtype) ∘ v) = MvPolynomial.X := by
      funext i
      exact SymmetricAlgebra.equivMvPolynomial_ι_apply b i
    rw [hX]
    exact MvPolynomial.linearIndependent_X ℕ ℚ
  have : IsNoetherian ℚ (symGrading ℚ (ℕ →₀ ℚ) 1) := IsNoetherian.iff_fg.mpr h1
  exact not_finite_iff_infinite.mpr inferInstance hv.finite_of_isNoetherian

theorem isFiniteType_symGrading_rat :
    NatGradedBialgebra.IsFiniteType (symGrading ℚ ℚ) ∧
      (Coalgebra.counit : Module.Dual ℚ (SymmetricAlgebra ℚ ℚ)) ∈
        DirectSum.dualComponent (symGrading ℚ ℚ) 0 := by
  have hfg : (LinearMap.range (SymmetricAlgebra.ι ℚ ℚ)).FG := by
    rw [LinearMap.range_eq_map]; exact Module.Finite.fg_top.map _
  refine ⟨⟨fun n ↦ Module.Finite.iff_fg.mpr (hfg.pow n)⟩, ?_⟩
  simp only [DirectSum.dualComponent, Submodule.mem_iInf, Submodule.mem_dualAnnihilator]
  intro j hj a ha
  exact GradedCoalgebra.counit_eq_zero j hj a ha

end HopfAlgebraFiniteTypeWidening.GradedDual
