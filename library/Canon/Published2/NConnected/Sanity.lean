/-
Tests for n-connected spaces.
-/
import Canon.Lemmas.HomotopyGroup.Contractible
import Canon.Lemmas.HomotopyGroup.Sphere
import Canon.Lemmas.HomotopyGroup.SphereConnectivity
import Canon.Published2.NConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Tests for `n`-connected spaces

The condition does not depend on the base point; 0-connected spaces are the path connected ones,
1-connected spaces the simply connected ones.  Contractible spaces are `n`-connected for all `n`,
and the sphere of dimension `n + 1` is `n`-connected but not `n + 1`-connected.
-/

namespace Published2.NConnected.Sanity

open Metric Topology

/-- The notion is the library's. -/
theorem isNConnectedSpace_eq : @IsNConnectedSpace = @IsNConnected :=
  rfl

variable {X : Type*} [TopologicalSpace X] {m n : ℕ}

/-- An `n`-connected space is `m`-connected for `m ≤ n`. -/
theorem isNConnectedSpace_mono (h : m ≤ n) (hX : IsNConnectedSpace n X) : IsNConnectedSpace m X :=
  let ⟨x, hx⟩ := hX
  ⟨x, fun k hk => hx k (hk.trans h)⟩

/-- The 0-connected spaces are the path connected ones. -/
theorem isNConnectedSpace_zero_iff : IsNConnectedSpace 0 X ↔ PathConnectedSpace X := by
  rw [pathConnectedSpace_iff_zerothHomotopy]
  constructor
  · rintro ⟨x, hx⟩
    have := hx 0 le_rfl
    exact ⟨⟨⟦x⟧⟩, (HomotopyGroup.pi0EquivZerothHomotopy (X := X) (x := x)).symm.subsingleton⟩
  · rintro ⟨⟨⟨x⟩⟩, h⟩
    refine ⟨x, fun k hk => ?_⟩
    obtain rfl := Nat.le_zero.1 hk
    exact HomotopyGroup.pi0EquivZerothHomotopy.subsingleton

/-- The condition holds at every base point once it holds at one. -/
theorem isNConnectedSpace_iff_forall :
    IsNConnectedSpace n X ↔ Nonempty X ∧ ∀ x : X, ∀ k ≤ n, Subsingleton (π_ k X x) := by
  refine ⟨fun h => ?_, fun ⟨⟨x⟩, h⟩ => ⟨x, h x⟩⟩
  have : PathConnectedSpace X := isNConnectedSpace_zero_iff.1 (isNConnectedSpace_mono n.zero_le h)
  obtain ⟨x, hx⟩ := h
  refine ⟨⟨x⟩, fun y k hk => ?_⟩
  cases k with
  | zero =>
    have := (pathConnectedSpace_iff_zerothHomotopy.1 this).2
    exact HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
  | succ k => exact HomotopyGroup.subsingleton_of_joined (PathConnectedSpace.joined x y) (hx _ hk)

/-- The 1-connected spaces are the simply connected ones. -/
theorem isNConnectedSpace_one_iff : IsNConnectedSpace 1 X ↔ SimplyConnectedSpace X := by
  rw [simply_connected_iff_loops_nullhomotopic]
  constructor
  · intro h
    refine ⟨isNConnectedSpace_zero_iff.1 (isNConnectedSpace_mono zero_le_one h), fun x γ => ?_⟩
    have := (isNConnectedSpace_iff_forall.1 h).2 x 1 le_rfl
    have : Subsingleton (FundamentalGroup X x) :=
      (HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := x)).symm.subsingleton
    exact Quotient.exact (this.elim (⟦γ⟧ : Path.Homotopic.Quotient x x) ⟦Path.refl x⟧)
  · rintro ⟨h, h'⟩
    have : SimplyConnectedSpace X := simply_connected_iff_loops_nullhomotopic.2 ⟨h, h'⟩
    refine isNConnectedSpace_iff_forall.2 ⟨inferInstance, fun x k hk => ?_⟩
    interval_cases k
    · exact (isNConnectedSpace_iff_forall.1 (isNConnectedSpace_zero_iff.2 h)).2 x 0 le_rfl
    · exact HomotopyGroup.pi1EquivFundamentalGroup.subsingleton

/-- A contractible space is `n`-connected for all `n`. -/
theorem isNConnectedSpace_of_contractibleSpace [ContractibleSpace X] : IsNConnectedSpace n X := by
  refine isNConnectedSpace_iff_forall.2 ⟨inferInstance, fun x k _ => ?_⟩
  cases k with
  | zero => exact (isNConnectedSpace_iff_forall.1
      (isNConnectedSpace_zero_iff.2 (inferInstance : PathConnectedSpace X))).2 x 0 le_rfl
  | succ k => exact HomotopyGroup.subsingleton_of_contractibleSpace x

/-- The sphere of dimension `n + 1` is `n`-connected. -/
theorem isNConnectedSpace_sphere (n : ℕ) :
    IsNConnectedSpace n (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) := by
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 2))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n + 2)
  have h0 : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere hr 0 zero_le_one)
  refine isNConnectedSpace_iff_forall.2 ⟨inferInstance, fun x k hk => ?_⟩
  cases k with
  | zero => exact (isNConnectedSpace_iff_forall.1 (isNConnectedSpace_zero_iff.2 h0)).2 x 0 le_rfl
  | succ k => exact EuclideanSpace.subsingleton_homotopyGroup_sphere_of_lt k.succ_pos (by omega) x

/-- The sphere of dimension `n + 1` is not `n + 1`-connected. -/
theorem not_isNConnectedSpace_sphere (n : ℕ) :
    ¬ IsNConnectedSpace (n + 1) (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) := fun h =>
  EuclideanSpace.not_subsingleton_homotopyGroup_sphere n.succ_pos
    ((isNConnectedSpace_iff_forall.1 h).2 _ (n + 1) le_rfl)

/-- The empty space is not `n`-connected. -/
theorem not_isNConnectedSpace_empty (n : ℕ) : ¬ IsNConnectedSpace n Empty :=
  fun ⟨x, _⟩ => x.elim

end Published2.NConnected.Sanity
