import Canon.Skein.PoissonOrder.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.MvPolynomial.Basic


noncomputable section

open MvPolynomial

namespace PoissonOrderBasicWidening.EquivariantPoissonOrder

abbrev Pinf := MvPolynomial ℕ ℚ

def zeroInf : PoissonAlgebra ℚ Pinf where
  bracket := 0
  bracket_self _ := by simp
  jacobi _ _ _ := by simp
  leibniz _ _ _ := by simp

def permAction : Equiv.Perm ℕ →* (Pinf ≃ₐ[ℚ] Pinf) where
  toFun g := renameEquiv ℚ g
  map_one' := AlgEquiv.ext fun p => by simp
  map_mul' g h := AlgEquiv.ext fun p => by simp [rename_rename, Equiv.Perm.coe_mul]

def permOrder : EquivariantPoissonOrder (Equiv.Perm ℕ) zeroInf Pinf where
  toAlgHom := AlgHom.id ℚ Pinf
  injective := Function.injective_id
  commute z a := Commute.all z a
  finite := ⟨{1}, fun a => ⟨fun _ => a, by simp⟩⟩
  derivation := 0
  derivation_mul _ _ _ := by simp
  derivation_toAlgHom _ _ := by simp [zeroInf]
  action := permAction
  baseAction := permAction
  action_toAlgHom _ _ := rfl
  derivation_action _ _ _ := by simp

theorem equivariantSymplecticCore_permOrder (x : MaximalSpectrum Pinf) :
    permOrder.equivariantSymplecticCore x = Set.range fun g => permOrder.pointAction g x := by
  have hP : ∀ J : Ideal Pinf, zeroInf.IsPoissonIdeal J := fun J a _ b => by
    simp [zeroInf]
  have hcore : ∀ I : Ideal Pinf, zeroInf.poissonCore I = I := fun I =>
    le_antisymm (sSup_le fun _ hJ => hJ.2) (le_sSup ⟨hP I, le_rfl⟩)
  have hC : zeroInf.symplecticCore x = {x} := by
    ext m'
    change zeroInf.poissonCore m'.asIdeal = zeroInf.poissonCore x.asIdeal ↔ m' ∈ ({x} : Set _)
    rw [Set.mem_singleton_iff, hcore, hcore]
    exact ⟨MaximalSpectrum.ext, fun h => h ▸ rfl⟩
  simp [EquivariantPoissonOrder.equivariantSymplecticCore, hC]

theorem not_fg_span_orbit :
    ¬ (Submodule.span ℚ (Set.range fun g => permOrder.baseAction g (X 0))).FG := by
  intro hfg
  have hX : ∀ n : ℕ, (X n : Pinf) ∈
      Submodule.span ℚ (Set.range fun g => permOrder.baseAction g (X 0)) := fun n =>
    Submodule.subset_span ⟨Equiv.swap 0 n, by simp [permOrder, permAction]⟩
  have := Module.Finite.iff_fg.mpr hfg
  have li : LinearIndependent ℚ fun n : ℕ =>
      (⟨X n, hX n⟩ : Submodule.span ℚ (Set.range fun g => permOrder.baseAction g (X 0))) :=
    LinearIndependent.of_comp (Submodule.subtype _)
      (MvPolynomial.linearIndependent_X (R := ℚ) (σ := ℕ))
  have := li.finite
  exact not_finite ℕ

end PoissonOrderBasicWidening.EquivariantPoissonOrder
