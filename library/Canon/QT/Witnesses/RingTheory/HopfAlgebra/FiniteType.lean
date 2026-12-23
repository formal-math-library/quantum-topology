/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/LinearAlgebra/CliffordAlgebra/Grading.lean
  Copyright (c) 2021 Eric Wieser. Authors: Eric Wieser
-/
import Canon.RingTheory.HopfAlgebra.FiniteType
import Mathlib.LinearAlgebra.TensorAlgebra.Grading
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
import Mathlib.RingTheory.Finiteness.Subalgebra

open TensorProduct DirectSum

namespace QT.Witnesses.RingTheory.HopfAlgebra.FiniteType

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V]

abbrev symGrading : ℕ → Submodule K (SymmetricAlgebra K V) :=
  fun n ↦ LinearMap.range (SymmetricAlgebra.ι K V) ^ n

noncomputable def gradedι : V →ₗ[K] ⨁ i : ℕ, symGrading K V i :=
  DirectSum.lof K ℕ (fun i ↦ symGrading K V i) 1 ∘ₗ
    (SymmetricAlgebra.ι K V).codRestrict _ fun m ↦ by
      simpa only [pow_one] using LinearMap.mem_range_self _ m

theorem gradedι_apply (m : V) :
    gradedι K V m = DirectSum.of (fun i : ℕ ↦ symGrading K V i) 1
      ⟨SymmetricAlgebra.ι K V m, by simpa only [pow_one] using LinearMap.mem_range_self _ m⟩ :=
  rfl

noncomputable instance gradedAlgebra : GradedAlgebra (symGrading K V) :=
  GradedAlgebra.ofAlgHom _ (SymmetricAlgebra.lift (gradedι K V))
    (by
      ext m
      change DirectSum.coeAlgHom _ (SymmetricAlgebra.lift (gradedι K V)
        (SymmetricAlgebra.ι K V m)) = SymmetricAlgebra.ι K V m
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
    Submodule.tensorAntidiagonal (symGrading K V) m *
        Submodule.tensorAntidiagonal (symGrading K V) n ≤
      Submodule.tensorAntidiagonal (symGrading K V) (m + n) := by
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

theorem mem_tensorAntidiagonal {a b : SymmetricAlgebra K V} {p q n : ℕ}
    (ha : a ∈ symGrading K V p) (hb : b ∈ symGrading K V q) (h : p + q = n) :
    a ⊗ₜ[K] b ∈ Submodule.tensorAntidiagonal (symGrading K V) n :=
  Submodule.mem_iSup_of_mem (p, q)
    (Submodule.mem_iSup_of_mem h (Submodule.apply_mem_map₂ (TensorProduct.mk K _ _) ha hb))

theorem comul_mem_symGrading (n : ℕ) (a : SymmetricAlgebra K V) (ha : a ∈ symGrading K V n) :
    Coalgebra.comul (R := K) a ∈ Submodule.tensorAntidiagonal (symGrading K V) n := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [Bialgebra.comul_algebraMap, Algebra.TensorProduct.algebraMap_apply]
    exact mem_tensorAntidiagonal K V (SetLike.algebraMap_mem_graded _ r)
      (SetLike.GradedOne.one_mem) rfl
  | add x y i hx hy ihx ihy =>
    rw [map_add]; exact add_mem ihx ihy
  | mem_mul m hm i x hx ih =>
    obtain ⟨v, rfl⟩ := hm
    rw [Bialgebra.comul_mul, Nat.succ_eq_one_add]
    refine tensorAntidiagonal_mul_le K V 1 i (Submodule.mul_mem_mul ?_ ih)
    have hv : SymmetricAlgebra.ι K V v ∈ symGrading K V 1 := by
      simpa only [pow_one] using LinearMap.mem_range_self _ v
    rw [SymmetricAlgebra.comul_ι]
    exact add_mem (mem_tensorAntidiagonal K V hv SetLike.GradedOne.one_mem rfl)
      (mem_tensorAntidiagonal K V SetLike.GradedOne.one_mem hv rfl)

theorem counit_eq_zero_symGrading (k : ℕ) (hk : k ≠ 0) (a : SymmetricAlgebra K V)
    (ha : a ∈ symGrading K V k) : Coalgebra.counit (R := K) a = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  simp only [symGrading, pow_succ'] at ha
  refine Submodule.mul_induction_on ha (fun m hm x _ ↦ ?_) (fun x y hx hy ↦ ?_)
  · obtain ⟨v, rfl⟩ := hm
    rw [Bialgebra.counit_mul, SymmetricAlgebra.counit_ι, zero_mul]
  · rw [map_add, hx, hy, add_zero]

noncomputable instance natGradedBialgebra : NatGradedBialgebra (symGrading K V) :=
  { gradedAlgebra K V with
    comul_mem := comul_mem_symGrading K V
    counit_eq_zero := counit_eq_zero_symGrading K V }

theorem isFiniteType_symGrading [Module.Finite K V] :
    NatGradedBialgebra.IsFiniteType (symGrading K V) := by
  have hfg : (LinearMap.range (SymmetricAlgebra.ι K V)).FG := by
    rw [LinearMap.range_eq_map]; exact Module.Finite.fg_top.map _
  exact ⟨fun n ↦ Module.Finite.iff_fg.mpr (hfg.pow n)⟩

theorem finTypeQx :
    NatGradedBialgebra.IsFiniteType (symGrading ℚ ℚ) :=
  isFiniteType_symGrading ℚ ℚ

end QT.Witnesses.RingTheory.HopfAlgebra.FiniteType
