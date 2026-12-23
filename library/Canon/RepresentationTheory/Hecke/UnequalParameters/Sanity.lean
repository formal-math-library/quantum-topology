import Canon.RepresentationTheory.Hecke.UnequalParameters
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.SimpleModule.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open Polynomial

namespace SymplecticSpaceOfRank.Sanity

universe u

variable {K : Type*} [Field K] {n : ℕ}

/-- Membership in `Sp(U)`. -/
theorem mem_symplecticGroup_iff (U : SymplecticSpaceOfRank.{u} K n) (g : U ≃ₗ[K] U) :
    g ∈ U.symplecticGroup ↔ ∀ x y, U.form (g x) (g y) = U.form x y := Iff.rfl

/-- For a representation on which the group acts trivially, subrepresentations are
subspaces. -/
def subrepresentationOrderIso {G E : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ G E) (h : ∀ g, ρ g = 1) : Subrepresentation ρ ≃o Submodule ℂ E where
  toFun σ := σ.toSubmodule
  invFun p := ⟨p, fun g ⦃v⦄ hv ↦ by simpa [h g] using hv⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- A trivial representation is irreducible iff it is a line. -/
theorem isIrreducible_iff_of_trivial {G E : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ G E) (h : ∀ g, ρ g = 1) :
    ρ.IsIrreducible ↔ Module.finrank ℂ E = 1 := by
  show IsSimpleOrder (Subrepresentation ρ) ↔ _
  rw [(subrepresentationOrderIso ρ h).isSimpleOrder_iff, ← isSimpleModule_iff,
    isSimpleModule_iff_finrank_eq_one]

/-- A rank-zero symplectic space is the zero space. -/
theorem subsingleton_of_rank_eq_zero (U : SymplecticSpaceOfRank.{u} K n) (hn : n = 0) :
    Subsingleton U :=
  Module.finrank_zero_iff.mp (by rw [U.finrank_eq, hn])

/-- In rank zero, `Sp(U)` is trivial. -/
theorem eq_one_of_rank_eq_zero (U : SymplecticSpaceOfRank.{u} K n) (hn : n = 0)
    (g : U.symplecticGroup) : g = 1 := by
  have := subsingleton_of_rank_eq_zero U hn
  exact Subtype.ext (LinearEquiv.ext fun _ ↦ Subsingleton.elim _ _)

/-- Degenerate case `k = 0`: for every `D_0` and every (zero) symplectic space `U`, the space
`D_0(U)` is one-dimensional (the trivial representation of `Sp(0) = 1`). Catches a definition
without irreducibility, or imposing unipotent cuspidality at one space only.
Catalogue: rt-con-functorial-unipotent-cuspidal-module-symplectic-groups. -/
theorem finrank_obj_of_rank_zero [Finite K] (D : FunctorialUnipotentCuspidalModule.{u} K 0)
    (U : SymplecticSpaceOfRank.{u} K (0 ^ 2 + 0)) : Module.finrank ℂ (D.toFunctor.obj U) = 1 := by
  have h : ∀ g, D.toFunctor.rep U g = 1 := fun g ↦ by
    rw [eq_one_of_rank_eq_zero U (by norm_num) g, map_one]
  exact (isIrreducible_iff_of_trivial _ h).mp (D.isUnipotentCuspidal U).1

/-- Values of a module functor are finite-dimensional: a value of dimension `0` is the zero
space. Catches a functor to arbitrary (infinite-dimensional) complex spaces.
Catalogue: rt-con-functorial-unipotent-cuspidal-module-symplectic-groups. -/
theorem subsingleton_obj_of_finrank_eq_zero (F : ModuleFunctor.{u} K n)
    (U : SymplecticSpaceOfRank.{u} K n) (h : Module.finrank ℂ (F.obj U) = 0) :
    Subsingleton (F.obj U) :=
  Module.finrank_zero_iff.mp h

/-- The constant functor `U ↦ ℂ`, `e ↦ id`. -/
def constFunctor (K : Type*) [Field K] (n : ℕ) : ModuleFunctor.{0} K n where
  obj _ := ℂ
  map _ := LinearEquiv.refl ℂ ℂ
  map_refl _ := rfl
  map_trans _ _ := by ext; rfl

/-- Test, degenerate case `k = 0`: `U ↦ ℂ` is a functorial unipotent cuspidal module in rank
zero. Catches a parabolic predicate that holds for the zero subspace, making the trivial line of
`Sp(0) = 1` non-cuspidal.
Catalogue: rt-con-functorial-unipotent-cuspidal-module-symplectic-groups. -/
theorem nonempty_of_rank_zero [Finite K] :
    Nonempty (FunctorialUnipotentCuspidalModule.{0} K 0) := by
  refine ⟨⟨constFunctor K _, fun U ↦ ⟨?_, ?_, ?_⟩⟩⟩
  · exact (isIrreducible_iff_of_trivial _ fun _ ↦ rfl).mpr (Module.finrank_self ℂ)
  · intro s _
    refine ⟨1, fun t _ _ ↦ ?_⟩
    show LinearMap.trace ℂ ℂ LinearMap.id = _
    simp [LinearMap.trace_id]
  · rintro s _ ⟨W, hW, -⟩
    have := subsingleton_of_rank_eq_zero U (by norm_num)
    exact (hW ((Submodule.eq_bot_iff W).mpr fun _ _ ↦ Subsingleton.elim _ _)).elim

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The form `ω(x, y) = x₀ y₁ - x₁ y₀` on `𝔽₅²`. -/
def planeForm : LinearMap.BilinForm (ZMod 5) (Fin 2 → ZMod 5) :=
  LinearMap.mk₂ (ZMod 5) (fun x y ↦ x 0 * y 1 - x 1 * y 0)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

@[simp]
theorem planeForm_apply (x y : Fin 2 → ZMod 5) : planeForm x y = x 0 * y 1 - x 1 * y 0 := rfl

/-- The standard symplectic plane over `𝔽₅` (rank `1`). -/
abbrev plane : SymplecticSpaceOfRank.{0} (ZMod 5) 1 where
  carrier := Fin 2 → ZMod 5
  form := planeForm
  isAlt := by intro x; simp only [planeForm_apply]; ring
  nondegenerate := by
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have h0 := hx ![0, 1]
      have h1 := hx ![1, 0]
      simp at h0 h1
      ext i; fin_cases i <;> simp [h0, h1]
    · have h0 := hy ![0, 1]
      have h1 := hy ![1, 0]
      simp at h0 h1
      ext i; fin_cases i <;> simp [h0, h1]
  finrank_eq := by simp

theorem three_mul_two : (3 : ZMod 5) * 2 = 1 := by decide

theorem two_mul_three : (2 : ZMod 5) * 3 = 1 := by decide

/-- The element `diag(2, 3)` of `Sp_2(𝔽₅)`. -/
def sDiag : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5) where
  toFun x := ![2 * x 0, 3 * x 1]
  invFun x := ![3 * x 0, 2 * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c x := by ext i; fin_cases i <;> (simp; try ring)
  left_inv x := by ext i; fin_cases i <;> simp [← mul_assoc, three_mul_two, two_mul_three]
  right_inv x := by ext i; fin_cases i <;> simp [← mul_assoc, three_mul_two, two_mul_three]

@[simp]
theorem sDiag_apply (x : Fin 2 → ZMod 5) : sDiag x = ![2 * x 0, 3 * x 1] := rfl

/-- `diag(2, 3)` (with `2 · 3 = 1` in `𝔽₅`) preserves `ω`. Catches an `Sp(U)` cut out
by a wrong condition such as `ω(g x, g y) = -ω(x, y)` or `det g = 1` only.
Catalogue: rt-con-functorial-unipotent-cuspidal-module-symplectic-groups. -/
theorem sDiag_mem : (sDiag : plane ≃ₗ[ZMod 5] plane) ∈ plane.symplecticGroup := by
  rw [mem_symplecticGroup_iff]
  intro x y
  have h6 : (6 : ZMod 5) = 1 := by decide
  simp only [plane, planeForm_apply, sDiag_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (x 0 * y 1 - x 1 * y 0) * h6

theorem toMatrix_sDiag :
    LinearMap.toMatrix (Pi.basisFun (ZMod 5) (Fin 2)) (Pi.basisFun (ZMod 5) (Fin 2))
      (sDiag : (Fin 2 → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)) = Matrix.diagonal ![2, 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Characterisation (regular semisimple): `diag(2, 3)` has the distinct eigenvalues `2, 3`, so it
is regular semisimple. Catches a definition requiring more than distinct eigenvalues (e.g. an
irreducible characteristic polynomial, i.e. an anisotropic torus).
Catalogue: rt-con-functorial-unipotent-cuspidal-module-symplectic-groups. -/
theorem isRegularSemisimple_sDiag : plane.IsRegularSemisimple sDiag := by
  show (LinearMap.charpoly (sDiag : (Fin 2 → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5))).Separable
  rw [← LinearMap.charpoly_toMatrix _ (Pi.basisFun (ZMod 5) (Fin 2)), toMatrix_sDiag,
    Matrix.charpoly_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact separable_X_sub_C.mul separable_X_sub_C
    (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (by decide)))

/-- Characterisation: `diag(2, 3)` stabilises the isotropic line `𝔽₅ e₀`, so lies in the Borel
subgroup. Catches a parabolic predicate asking for a Lagrangian complement or nondegenerate `W`.
Catalogue: rt-con-functorial-unipotent-cuspidal-module-symplectic-groups. -/
theorem isInProperParabolic_sDiag : plane.IsInProperParabolic sDiag := by
  refine ⟨Submodule.span (ZMod 5) {(![1, 0] : Fin 2 → ZMod 5)}, ?_, ?_, ?_⟩
  · exact fun h ↦ absurd (congrFun (Submodule.span_singleton_eq_bot.mp h) 0) (by decide)
  · intro x hx y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp
  · intro w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact Submodule.mem_span_singleton.mpr ⟨2 * a, by ext i; fin_cases i <;> simp⟩

/-- Non-instance: the trivial representation of `Sp_2(𝔽₅)` is not unipotent cuspidal (its
character is `1 ≠ 0` at the regular element `diag(2, 3)` of the split torus). Catches a
definition without the cuspidality condition `c_T = 0` for `T` in a proper parabolic.
Catalogue: rt-con-functorial-unipotent-cuspidal-module-symplectic-groups. -/
theorem not_isUnipotentCuspidal_trivial :
    ¬ plane.IsUnipotentCuspidal (Representation.trivial ℂ plane.symplecticGroup ℂ) := by
  rintro ⟨-, -, h⟩
  have := h ⟨sDiag, sDiag_mem⟩ isRegularSemisimple_sDiag isInProperParabolic_sDiag
  simp [Representation.trivial, LinearMap.trace_one] at this

/-- Non-instance: in positive rank the identity is not regular semisimple
(its characteristic polynomial `(X - 1)^{2n}` is not separable). Catches a vacuous or
semisimple-only notion of regularity.
Catalogue: rt-con-functorial-unipotent-cuspidal-module-symplectic-groups. -/
theorem not_isRegularSemisimple_one (U : SymplecticSpaceOfRank.{u} K n) (hn : n ≠ 0) :
    ¬ U.IsRegularSemisimple 1 := by
  intro h
  unfold IsRegularSemisimple at h
  rw [LinearEquiv.coe_toLinearMap_one, ← Module.End.one_eq_id, LinearMap.charpoly_one,
    U.finrank_eq] at h
  have hu : ¬ IsUnit (X - 1 : K[X]) := by simpa using not_isUnit_X_sub_C (1 : K)
  have := (h.of_pow hu (by omega)).2
  omega

/-- Non-instance: in positive rank a scalar `c` with `c² ≠ 1` is not symplectic. Catches `Sp(U)`
taken as all of `GL(U)` or as similitudes, and a symplectic space with a degenerate (e.g. zero)
form. Catalogue: rt-con-functorial-unipotent-cuspidal-module-symplectic-groups. -/
theorem smulOfNeZero_notMem_symplecticGroup (U : SymplecticSpaceOfRank.{u} K n) (hn : n ≠ 0) (c : K)
    (hc : c ≠ 0) (hc1 : c * c ≠ 1) : LinearEquiv.smulOfNeZero K U c hc ∉ U.symplecticGroup := by
  intro h
  have : Nontrivial U := Module.nontrivial_of_finrank_pos (by rw [U.finrank_eq]; omega)
  obtain ⟨x, hx⟩ := exists_ne (0 : U)
  obtain ⟨y, hy⟩ : ∃ y, U.form x y ≠ 0 := by
    by_contra! H
    exact hx (U.nondegenerate.1 x H)
  have h2 : U.form (c • x) (c • y) = U.form x y := (mem_symplecticGroup_iff U _).mp h x y
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h2
  apply hc1
  apply mul_right_cancel₀ hy
  linear_combination h2

end SymplecticSpaceOfRank.Sanity
