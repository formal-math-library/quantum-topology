/-
Tests of free involutions.
-/
import Canon.Bordism.Unoriented.Forget
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Published2.FreeInvolution
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Tests of `Canon.Published2.FreeInvolution`

The antipodal map of a sphere and the exchange of two copies of a manifold are free involutions.  A
finite set of points with a free involution has an even number of points, so one point has none.
-/

namespace Published2.FreeInvolutionSanity

open scoped Manifold ContDiff
open Unoriented.BordismB

/-- The antipodal map of a sphere is a free involution. -/
theorem exists_antipode (n : ℕ) :
    ∃ ν : FreeInvolution (BordismB.ClosedOrientedManifold.sphere n).forget,
      ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ν.toFun x = -x :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  ⟨{ toFun := fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => -x
     contMDiff := contMDiff_neg_sphere
     involutive := fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => neg_neg x
     ne_self := fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => fun h =>
      ne_neg_of_mem_unit_sphere ℝ x h.symm },
    fun _ => rfl⟩

/-- The exchange of two copies of a closed manifold is a free involution. -/
theorem exists_swap {m : ℕ} (X : ClosedManifold m) :
    ∃ ν : FreeInvolution (X.sum X), ∀ x : X.carrier, ν.toFun (Sum.inl x) = Sum.inr x :=
  ⟨{ toFun := (ClosedManifold.sumComm X X : _ → _)
     contMDiff := (ClosedManifold.sumComm X X).contMDiff
     involutive := by rintro (x | x) <;> rfl
     ne_self := by rintro (x | x) h <;> cases h },
    fun _ => rfl⟩

/-- A finite set of points with a free involution has an even number of points. -/
theorem even_card {m : ℕ} {X : ClosedManifold m} [Finite X.carrier] (ν : FreeInvolution X) :
    Even (Nat.card X.carrier) := by
  have := Fintype.ofFinite X.carrier
  by_contra h
  rw [Nat.card_eq_fintype_card, even_iff_two_dvd] at h
  obtain ⟨x, hx⟩ := Equiv.Perm.exists_fixed_point_of_prime (n := 1) h
    (σ := ν.involutive.toPerm) (Equiv.ext fun x => ν.involutive x)
  exact ν.ne_self x hx

/-- One point has no free involution. -/
theorem isEmpty_of_unique {m : ℕ} {X : ClosedManifold m} [Unique X.carrier] :
    IsEmpty (FreeInvolution X) :=
  ⟨fun ν => ν.ne_self default (Subsingleton.elim _ _)⟩

end Published2.FreeInvolutionSanity
