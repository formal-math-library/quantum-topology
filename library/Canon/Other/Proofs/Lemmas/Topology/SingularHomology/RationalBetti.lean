import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.RationalCoefficients
import Canon.Other.Proofs.Manifold.SingularHomology
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.FiniteType

/-!
# Rational Betti numbers

In every degree the dimension of rational homology is the rank of integral homology: in degree
zero both count the path components, and above it rational homology is a localisation of the
integral one.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped nonZeroDivisors

namespace Canon

variable (X : Type) [TopologicalSpace X]

/-- Over any coefficient ring the rank of homology in degree zero counts the path components. -/
theorem rank_singularHomology_zero (R : Type) [CommRing R] [Nontrivial R] :
    Module.rank R
        (((singularHomologyFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R)).obj (TopCat.of X)) =
      Cardinal.mk (ZerothHomotopy X) := by
  classical
  have e := ((TopCat.of X).singularHomology₀Iso (ModuleCat.of R R) ≪≫
    ModuleCat.coprodIsoDirectSum
      (fun _ : ZerothHomotopy X => ModuleCat.of R R)).toLinearEquiv.rank_eq
  refine e.trans ?_
  change Module.rank R (DirectSum (ZerothHomotopy X) fun _ => R) = _
  simp [rank_directSum]

/-- A rational vector space spanned by the image of an integral map with torsion kernel is its
localisation. -/
theorem isLocalizedModule_of_span_eq_top {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module ℚ N]
    [Module ℤ M] (f : M →ₗ[ℤ] N) (hspan : Submodule.span ℚ (Set.range f) = ⊤)
    (hker : ∀ x, f x = 0 → ∃ k : ℕ, k ≠ 0 ∧ k • x = 0) :
    IsLocalizedModule ℤ⁰ f where
  map_units s := (Module.End.isUnit_iff _).2 <| by
    have hs : ((s : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero s.2)
    refine ⟨fun x y h => ?_, fun y => ⟨((s : ℤ) : ℚ)⁻¹ • y, ?_⟩⟩
    · simp only [Module.algebraMap_end_apply, ← Int.cast_smul_eq_zsmul ℚ] at h
      exact smul_right_injective N hs h
    · simp only [Module.algebraMap_end_apply, ← Int.cast_smul_eq_zsmul ℚ]
      rw [smul_inv_smul₀ hs]
  surj y := by
    have hy : y ∈ Submodule.span ℚ (Set.range f) := hspan ▸ Submodule.mem_top
    obtain ⟨m, hm, x, hx⟩ : ∃ m : ℤ, m ≠ 0 ∧ ∃ x, (m : ℚ) • y = f x := by
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨x, rfl⟩ := hz
        exact ⟨1, one_ne_zero, x, by simp⟩
      | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
      | add z w _ _ ihz ihw =>
        obtain ⟨m, hm, x, hx⟩ := ihz
        obtain ⟨l, hl, u, hu⟩ := ihw
        refine ⟨m * l, mul_ne_zero hm hl, l • x + m • u, ?_⟩
        rw [map_add, map_zsmul, map_zsmul, ← hx, ← hu, ← Int.cast_smul_eq_zsmul ℚ,
          ← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul, smul_add, Int.cast_mul,
          mul_comm (l : ℚ)]
      | smul q z _ ih =>
        obtain ⟨m, hm, x, hx⟩ := ih
        refine ⟨q.den * m, mul_ne_zero (Int.natCast_ne_zero.2 q.den_nz) hm, q.num • x, ?_⟩
        rw [map_zsmul, ← hx, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul, Int.cast_mul,
          Int.cast_natCast, mul_right_comm, Rat.den_mul_eq_num]
    refine ⟨(x, ⟨m, mem_nonZeroDivisors_of_ne_zero hm⟩), ?_⟩
    rw [Submonoid.smul_def]
    exact (Int.cast_smul_eq_zsmul ℚ m y).symm.trans hx
  exists_of_eq {x₁ x₂} h := by
    obtain ⟨k, hk, hk'⟩ := hker (x₁ - x₂) (by rw [map_sub]; exact sub_eq_zero.2 h)
    refine ⟨⟨k, mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.2 hk)⟩, ?_⟩
    obtain rfl := Subsingleton.elim ‹Module ℤ M› (AddCommGroup.toIntModule M)
    rw [← sub_eq_zero, ← smul_sub]
    exact (natCast_zsmul (x₁ - x₂) k).trans hk'

/-- The rational Betti numbers are the ranks of integral homology. -/
theorem bettiNumber_rat_eq_rank (n : ℕ) :
    bettiNumber ℚ n X = Cardinal.toENat (Module.rank ℤ (singularHomology n X)) := by
  cases n with
  | zero => exact congrArg _ ((rank_singularHomology_zero X ℚ).trans (rank_singularHomology_zero X ℤ).symm)
  | succ n =>
    let f : singularHomology (n + 1) X →ₗ[ℤ]
        ((singularHomologyFunctor (ModuleCat.{0} ℚ) (n + 1)).obj (ModuleCat.of ℚ ℚ)).obj
          (TopCat.of X) :=
      { toFun := rationalHomology n
        map_add' := map_add _
        map_smul' := fun m x => map_intCast_smul (rationalHomology n) ℤ ℤ m x }
    have := isLocalizedModule_of_span_eq_top f span_range_rationalHomology
      fun _ => exists_nsmul_eq_zero_of_rationalHomology_eq_zero
    refine congrArg _ ((IsLocalization.rank_eq (R := ℤ) ℚ ℤ⁰ le_rfl).trans ?_)
    simpa using IsLocalizedModule.lift_rank_eq ℤ⁰ f le_rfl

/-- As a natural number, the rational Betti number is the finite rank of integral homology. -/
theorem toNat_bettiNumber_rat (n : ℕ) :
    (bettiNumber ℚ n X).toNat = Module.finrank ℤ (singularHomology n X) :=
  congrArg ENat.toNat (bettiNumber_rat_eq_rank X n)

end Canon

end
