/-
A nowhere vanishing function that carries the signs of a lifted cusp group.
-/
import Canon.Lemmas.Hyperbolic.CuspBound
import Canon.Lemmas.Hyperbolic.LiftedHolonomy
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.CuspSystem
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.GaugeExistence.Companion
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The scalar of a cusp

A lift to `SL(2, ℂ)` of the translations of a cusp multiplies the vector of the cusp by signs.
The translations form a lattice of the plane, so a linear function of the plane exponentiates to
a nowhere vanishing function that changes by these signs.

## Main results

* `VolumeConjecture.Expansion.exists_cuspScalar`
-/

noncomputable section

open Matrix Set Filter Topology Metric
open scoped MatrixGroups ContDiff Real

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace SpineCalculus.InfinitesimalRigidity

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- The vector of a cusp in the coordinate `H`. -/
def cuspColumn (H : SL(2, ℂ)) : Fin 2 → ℂ := ![H 0 0, H 1 0]

/-- The vector of a cusp is not zero. -/
theorem cuspColumn_ne_zero (H : SL(2, ℂ)) : cuspColumn H ≠ 0 := fun h => by
  have h0 : H 0 0 = 0 := congrFun h 0
  have h1 : H 1 0 = 0 := congrFun h 1
  have := H.det_coe
  rw [det_fin_two, h0, h1] at this
  simp at this

/-- A lift of a translation of the cusp multiplies its vector by a sign. -/
theorem exists_sign_mulVec_cuspColumn {A H : SL(2, ℂ)} {l : ℂ}
    (hA : moebius A = cuspTranslation H l) :
    ∃ k : ℕ, (A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ cuspColumn H = (-1 : ℂ) ^ k • cuspColumn H := by
  have h : moebius A = moebius (H * translationMatrix l * H⁻¹) := by
    rw [hA, map_mul, map_mul, map_inv, moebius_translationMatrix]
    rfl
  obtain ⟨e00, -, e10, -⟩ := conj_translationMatrix_apply H l
  have e01 := (conj_translationMatrix_apply H l).2.1
  have e11 := (conj_translationMatrix_apply H l).2.2.2
  set B : SL(2, ℂ) := H * translationMatrix l * H⁻¹
  have hB : (B : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ cuspColumn H = cuspColumn H := by
    funext i
    fin_cases i <;> simp [cuspColumn, mulVec, dotProduct, Fin.sum_univ_two, e00, e01, e10, e11] <;>
      ring
  rcases eq_or_eq_neg_of_moebius_eq h with rfl | rfl
  · exact ⟨0, by rw [hB, pow_zero, one_smul]⟩
  · refine ⟨1, ?_⟩
    rw [SpecialLinearGroup.coe_neg, neg_mulVec, hB, pow_one, neg_one_smul]

/-- The translations of a cusp, as an additive group of complex numbers. -/
def translationLattice (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (H : SL(2, ℂ)) :
    AddSubgroup ℂ where
  carrier := {l | cuspTranslation H l ∈ Γ}
  add_mem' := fun {a b} ha hb => by
    show cuspTranslation H (a + b) ∈ Γ
    rw [cuspTranslation_add]
    exact Γ.mul_mem ha hb
  zero_mem' := by
    show cuspTranslation H 0 ∈ Γ
    convert Γ.one_mem using 1
    refine IsometryEquiv.ext fun p => ?_
    obtain ⟨q, rfl⟩ := (moebius H).surjective p
    rw [cuspTranslation_apply]
    exact congrArg (moebius H) (UpperHalfSpace.ext (by simp) (by simp))
  neg_mem' := fun {a} ha => by
    show cuspTranslation H (-a) ∈ Γ
    have h0 : cuspTranslation H (-a) = (cuspTranslation H a)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← cuspTranslation_add, neg_add_cancel]
      refine IsometryEquiv.ext fun p => ?_
      obtain ⟨q, rfl⟩ := (moebius H).surjective p
      rw [cuspTranslation_apply]
      exact congrArg (moebius H) (UpperHalfSpace.ext (by simp) (by simp))
    rw [h0]
    exact Γ.inv_mem ha

/-- Only finitely many translations of a cusp are short. -/
theorem finite_translationLattice (hpd : ∀ (c : UpperHalfSpace) (r : ℝ),
      {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
        g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    (H : SL(2, ℂ)) : {l : ℂ | l ∈ translationLattice Γ H ∧ ‖l‖ ≤ 1}.Finite := by
  have hinj : Function.Injective (cuspTranslation H) := fun u v h =>
    translation_injective (mul_left_cancel (mul_right_cancel h))
  refine ((hpd (moebius H basePoint) (3 / 2)).preimage hinj.injOn).subset ?_
  rintro l ⟨hl, hle⟩
  refine ⟨hl, cuspTranslation H l (moebius H basePoint),
    ⟨moebius H basePoint, mem_closedBall_self (by norm_num), rfl⟩, ?_⟩
  rw [mem_closedBall, cuspTranslation_apply, (moebius H).dist_eq, dist_comm,
    ← moebius_translationMatrix]
  refine (dist_basePoint_smul_le (translationMatrix l)).trans ?_
  simp [translationMatrix, Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg l]

/-- **The scalar of a cusp**: a smooth nowhere vanishing function of the plane that changes by
the signs by which the lifted translations act on the vector of the cusp. -/
theorem exists_cuspScalar (hpd : ∀ (c : UpperHalfSpace) (r : ℝ),
      {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
        g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    (L : Γ →* SL(2, ℂ)) (hL : ∀ γ, moebius (L γ) = γ) (H : SL(2, ℂ))
    (hco : ∃ D : Set ℂ, IsCompact D ∧ ∀ z, ∃ l, cuspTranslation H l ∈ Γ ∧ z + l ∈ D) :
    ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧ (∀ z, f z ≠ 0) ∧ ∀ (γ : Γ) (l z : ℂ),
      (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) = cuspTranslation H l →
        f z • ((L γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ cuspColumn H) = f (z + l) • cuspColumn H := by
  let Λ := (translationLattice Γ H).toIntSubmodule
  have hmem : ∀ l, l ∈ Λ ↔ cuspTranslation H l ∈ Γ := fun l => Iff.rfl
  have hdisc : DiscreteTopology Λ := by
    have hU : IsOpen (((fun x : Λ => (x : ℂ)) ⁻¹'
        (ball 0 1 \ ({l : ℂ | l ∈ translationLattice Γ H ∧ ‖l‖ ≤ 1} \ {0})))) :=
      (isOpen_ball.sdiff ((finite_translationLattice hpd H).subset sdiff_subset).isClosed).preimage
        continuous_subtype_val
    refine discreteTopology_iff_isOpen_singleton_zero.2 ?_
    convert hU
    ext x
    simp only [mem_singleton_iff, mem_preimage, Set.mem_sdiff, mem_ball_zero_iff]
    constructor
    · rintro rfl
      simp
    · rintro ⟨h1, h2⟩
      by_contra hx
      exact h2 ⟨⟨x.2, h1.le⟩, fun h0 => hx (Subtype.ext h0)⟩
  have hspan : Submodule.span ℝ (Λ : Set ℂ) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    obtain ⟨D, hD, hmove⟩ := hco
    obtain ⟨z₀, hz₀⟩ : ∃ z, φ z ≠ 0 := by
      by_contra h
      exact hφ (LinearMap.ext fun z => by simpa using not_exists.1 h z)
    obtain ⟨C, hC⟩ := (hD.image φ.continuous_of_finiteDimensional).isBounded.exists_norm_le
    obtain ⟨l, hl, hlD⟩ := hmove (((C + 1) / φ z₀) • z₀)
    have hl0 : φ l = 0 := LinearMap.mem_ker.1 (hle (Submodule.subset_span ((hmem l).2 hl)))
    have h1 := hC _ (mem_image_of_mem φ hlD)
    rw [map_add, hl0, add_zero, map_smul, smul_eq_mul, div_mul_cancel₀ _ hz₀,
      Real.norm_eq_abs] at h1
    linarith [le_abs_self (C + 1)]
  have : IsZLattice ℝ Λ := ⟨hspan⟩
  have : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
  have : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
  let b := Module.Free.chooseBasis ℤ Λ
  let b' := b.ofZLatticeBasis ℝ Λ
  choose k hk using fun l : Λ => exists_sign_mulVec_cuspColumn (hL ⟨_, (hmem l).1 l.2⟩)
  let φ : ℂ →ₗ[ℝ] ℝ := b'.constr ℝ fun i => (k (b i) : ℝ)
  let f : ℂ → ℂ := fun z => Complex.exp (Complex.I * π * φ z)
  have hf_add : ∀ z w, f (z + w) = f z * f w := fun z w => by
    simp only [f, map_add, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hb : ∀ i, f (b i : ℂ) = (-1 : ℂ) ^ k (b i) := fun i => by
    have : φ (b i : ℂ) = k (b i) := by
      rw [← Module.Basis.ofZLatticeBasis_apply ℝ Λ b i]
      exact b'.constr_basis ℝ _ i
    simp only [f, this, Complex.ofReal_natCast]
    rw [show Complex.I * π * (k (b i) : ℂ) = (k (b i) : ℕ) * (π * Complex.I) by ring,
      Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have key : ∀ x : Λ, (L ⟨_, (hmem x).1 x.2⟩ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ cuspColumn H =
      f x • cuspColumn H := by
    intro x
    have hx : x ∈ AddSubgroup.closure (Set.range b) := by
      rw [← Submodule.span_int_eq_addSubgroupClosure, b.span_eq]
      trivial
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [hb, hk]
    | zero =>
      have h1 : (⟨_, (hmem ((0 : Λ) : ℂ)).1 (0 : Λ).2⟩ : Γ) = 1 := by
        refine Subtype.ext (IsometryEquiv.ext fun p => ?_)
        obtain ⟨q, rfl⟩ := (moebius H).surjective p
        show cuspTranslation H 0 (moebius H q) = moebius H q
        rw [cuspTranslation_apply]
        exact congrArg (moebius H) (UpperHalfSpace.ext (by simp) (by simp))
      rw [h1, map_one]
      exact (one_mulVec _).trans (by simp [f])
    | add y z _ _ hy hz =>
      have h1 : (⟨_, (hmem ((y + z : Λ) : ℂ)).1 (y + z).2⟩ : Γ) =
          ⟨_, (hmem y).1 y.2⟩ * ⟨_, (hmem z).1 z.2⟩ :=
        Subtype.ext (cuspTranslation_add H _ _)
      rw [h1, map_mul, coe_mul_mulVec, hz, mulVec_smul, hy,
        smul_smul, mul_comm, Submodule.coe_add, hf_add]
    | neg y _ hy =>
      have h1 : ((-y : Λ) : ℂ) + (y : ℂ) = 0 := by simp
      have h2 : (⟨_, (hmem ((-y : Λ) : ℂ)).1 (-y).2⟩ : Γ) * ⟨_, (hmem y).1 y.2⟩ = 1 := by
        refine Subtype.ext (IsometryEquiv.ext fun p => ?_)
        obtain ⟨q, rfl⟩ := (moebius H).surjective p
        show (cuspTranslation H ((-y : Λ) : ℂ) * cuspTranslation H (y : ℂ)) (moebius H q) =
          moebius H q
        rw [← cuspTranslation_add, h1, cuspTranslation_apply]
        exact congrArg (moebius H) (UpperHalfSpace.ext (by simp) (by simp))
      have h3 := congrArg (fun γ : Γ => (L γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ cuspColumn H) h2
      simp only [map_mul, coe_mul_mulVec, hy, mulVec_smul] at h3
      have h4 : f ((-y : Λ) : ℂ) = (f y)⁻¹ := by
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← hf_add, h1]
        simp [f]
      rw [h4, eq_inv_smul_iff₀ (Complex.exp_ne_zero _)]
      exact h3.trans (by rw [map_one]; exact one_mulVec _)
  refine ⟨f, ?_, fun z => Complex.exp_ne_zero _, fun γ l z hγ => ?_⟩
  · exact Complex.contDiff_exp.comp ((contDiff_const.mul contDiff_const).mul
      (Complex.ofRealCLM.contDiff.comp φ.toContinuousLinearMap.contDiff))
  · have hl : l ∈ Λ := (hmem l).2 (hγ ▸ γ.2)
    obtain rfl : γ = ⟨_, (hmem l).1 hl⟩ := Subtype.ext hγ
    rw [key ⟨l, hl⟩, smul_smul, ← hf_add]

end VolumeConjecture.Expansion
