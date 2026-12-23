/-
Tests for the coordinate space `ℝ^A`.
-/
import Canon.Topology.Algebra.Module.CoordinateSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Tests for the coordinate space `ℝ^A`

The carrier is the type of all functions and the operations are pointwise. The topology is the
one induced by the coordinates: a map into a subset of `ℝ^A` is continuous exactly when its
coordinates are, and convergence is coordinatewise. Values: `ℝ^A` has dimension `|A|` for a finite
`A`, the plane `ℝ^(Fin 2)` is homeomorphic to `ℝ × ℝ`, and `ℝ^ℕ` is not finitely generated. In
`ℝ^ℕ` the unit vectors tend to `0` and the open unit box is not open, which separates the product
topology from the box topology and from uniform convergence; for a finite index set the box is
open.
-/

namespace RealCoordinateSpaceSanity

universe u

open Filter Topology

variable {A : Type u}

/-! ### The vector space -/

/-- The points of `ℝ^A` are all the functions `A → ℝ`. -/
theorem coe_realCoordinateSpace (A : Type u) : (realCoordinateSpace A : Type u) = (A → ℝ) :=
  rfl

/-- Addition is coordinatewise. -/
theorem add_apply (x y : realCoordinateSpace A) (a : A) : (x + y) a = x a + y a :=
  rfl

/-- Scalar multiplication is coordinatewise. -/
theorem smul_apply (c : ℝ) (x : realCoordinateSpace A) (a : A) : (c • x) a = c * x a :=
  rfl

/-- The zero vector has all coordinates zero. -/
theorem zero_apply (a : A) : (0 : realCoordinateSpace A) a = 0 :=
  rfl

/-- For a finite index set, `ℝ^A` has dimension the number of indices. -/
theorem finrank_realCoordinateSpace (A : Type u) [Fintype A] :
    Module.finrank ℝ (realCoordinateSpace A) = Fintype.card A :=
  Module.finrank_fintype_fun_eq_card ℝ

/-- `ℝ^(Fin 3)` has dimension three. -/
theorem finrank_realCoordinateSpace_fin_three :
    Module.finrank ℝ (realCoordinateSpace (Fin 3)) = 3 :=
  Module.finrank_fin_fun ℝ

/-- With infinitely many indices, `ℝ^A` is not finitely generated: the index set may be
infinite and all functions are kept. -/
theorem not_finite_realCoordinateSpace_nat : ¬ Module.Finite ℝ (realCoordinateSpace ℕ) := by
  intro h
  have hfin : Module.Finite ℝ (ℕ → ℝ) := h
  have hN : IsNoetherian ℝ (ℕ → ℝ) := isNoetherian_of_isNoetherianRing_of_finite ℝ (ℕ → ℝ)
  have hF : Finite ℕ := (Pi.linearIndependent_single_one ℕ ℝ).finite_of_isNoetherian
  exact not_finite ℕ

/-! ### The topology -/

/-- The topology of `ℝ^A` is the coarsest one for which every coordinate is continuous. -/
theorem topologicalSpace_realCoordinateSpace (A : Type u) :
    (realCoordinateSpace A).topologicalSpace =
      ⨅ a : A, TopologicalSpace.induced (fun x : A → ℝ => x a) inferInstance :=
  rfl

/-- Each coordinate is a continuous linear functional on `ℝ^A`. -/
theorem exists_continuousLinearMap_coordinate (a : A) :
    ∃ p : realCoordinateSpace A →L[ℝ] ℝ, ∀ x : realCoordinateSpace A, p x = x a :=
  ⟨ContinuousLinearMap.proj a, fun _ => rfl⟩

/-- A map from a topological space into a subset of `ℝ^A`, with the subspace topology, is
continuous exactly when each of its coordinates is continuous. -/
theorem continuous_subtype_iff {Y : Type*} [TopologicalSpace Y] (M : Set (realCoordinateSpace A))
    (f : Y → M) :
    Continuous f ↔ ∀ a : A, Continuous fun y => (f y : realCoordinateSpace A) a :=
  continuous_induced_rng.trans continuous_pi_iff

/-- A family of points of `ℝ^A` converges exactly when each coordinate converges. -/
theorem tendsto_nhds_iff {ι : Type*} (l : Filter ι) (u : ι → realCoordinateSpace A)
    (x : realCoordinateSpace A) :
    Tendsto u l (𝓝 x) ↔ ∀ a : A, Tendsto (fun i => u i a) l (𝓝 (x a)) :=
  tendsto_pi_nhds

/-- In `ℝ^ℕ` the unit vectors tend to `0`, although each has a coordinate equal to `1`. -/
theorem tendsto_single_nat :
    Tendsto (fun n : ℕ => ((Pi.single n (1 : ℝ) : ℕ → ℝ) : realCoordinateSpace ℕ)) atTop
      (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun a => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop a] with n hn
  exact (Pi.single_eq_of_ne (M := fun _ : ℕ => ℝ) hn.ne 1).symm

/-- The open unit box of `ℝ^ℕ` is not open: a neighbourhood of `0` restricts only finitely many
coordinates. -/
theorem not_isOpen_box_nat : ¬ IsOpen {x : realCoordinateSpace ℕ | ∀ n, |x n| < 1} := by
  intro h
  obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.1 h 0 (fun n => by simp)
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset I
  have hmem : (Pi.single a (1 : ℝ) : ℕ → ℝ) ∈ (I : Set ℕ).pi u := by
    intro b hb
    have hba : b ≠ a := fun h' => ha (h' ▸ hb)
    rw [Pi.single_eq_of_ne hba]
    exact (hu b hb).2
  have h1 := hI hmem a
  rw [Pi.single_eq_same, abs_one] at h1
  exact lt_irrefl _ h1

/-- For a finite index set the open unit box is open. -/
theorem isOpen_box_of_finite [Finite A] : IsOpen {x : realCoordinateSpace A | ∀ a, |x a| < 1} := by
  have h : {x : realCoordinateSpace A | ∀ a, |x a| < 1} =
      ⋂ a : A, (fun x : A → ℝ => x a) ⁻¹' {t : ℝ | |t| < 1} := by
    ext x
    exact ⟨fun hx => Set.mem_iInter.2 fun a => hx a, fun hx a => Set.mem_iInter.1 hx a⟩
  rw [h]
  exact isOpen_iInter_of_finite fun a =>
    (isOpen_lt continuous_abs continuous_const).preimage (continuous_apply a)

/-- The plane `ℝ^(Fin 2)` is homeomorphic to `ℝ × ℝ` by the two coordinates. -/
theorem exists_homeomorph_prod :
    ∃ e : realCoordinateSpace (Fin 2) ≃ₜ ℝ × ℝ, ∀ x, e x = (x 0, x 1) :=
  ⟨Homeomorph.piFinTwo fun _ => ℝ, fun _ => rfl⟩

end RealCoordinateSpaceSanity
