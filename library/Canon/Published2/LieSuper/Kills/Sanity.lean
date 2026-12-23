/-
Tests for the elements of the spaces of Jacobi diagrams that a Lie superalgebra kills.
-/
import Canon.LieSuper.DiagramTensor.Sanity
import Canon.Published2.LieSuper.Kills

/-!
# Tests for `Published2.LieSuper.Kills`

* Examples: the rotation algebra detects the tripod, as every metrized Lie superalgebra does whose
  bracket is not zero; one with zero bracket kills every diagram with a trivalent vertex.
* Property: the elements that are killed form a submodule.
* Link: a simple Lie superalgebra kills an element of Vogel's algebra exactly when its characters
  vanish there.
-/

namespace Published2.LieSuper.KillsSanity

open Jacobi Jacobi.Diagram LieSuperalgebraB

section General

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K] {L : Type*} [AddCommGroup L]
  [Module K L] {g : LieSuperalgebraB K L} {m : ℕ}

/-- Property. A linear combination of elements that are killed is killed. -/
theorem kills_smul_add {u v : Jacobi.Space k (Fin m)} (c : k) (hu : Kills g u) (hv : Kills g v) :
    Kills g (c • u + v) := fun B hB d b => by
  rw [map_add, map_smul, hu B hB d b, hv B hB d b, smul_zero, add_zero]

/-- Example. If the bracket is zero, every diagram with a trivalent vertex is killed. -/
theorem kills_of_bracket_eq_zero (hg : g.bracket = 0) {n : ℕ} (hn : 0 < n)
    (D : Diagram (Fin n) (Fin m)) : Kills g (Space.of k n D) := fun B hB d b => by
  rw [DiagramTensorSanity.diagramTensor_of_isMetrized k hB]
  funext a
  unfold tensorCoeff superStateSum
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) (by simp [hg]), mul_zero]

end General

/-- Example. A metrized Lie superalgebra of finite dimension whose bracket is not zero detects the
tripod. -/
theorem not_kills_tripod {K : Type*} [Field K] [Algebra ℚ K] {L : Type*} [AddCommGroup L]
    [Module K L] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} (h : g.IsMetrized B)
    (hg : ∃ x y, g.bracket x y ≠ 0) {d : ℕ} (b : g.HomogeneousBasis (Fin d)) :
    ¬ Kills g (Space.of ℚ 1 tripod) := fun hk =>
  DiagramTensorSanity.diagramTensor_tripod_ne_zero_of_isMetrized h hg b (hk B h d b)

/-- Example. The rotation algebra, `ℚ³` with the cross product, detects the tripod. -/
theorem not_kills_rotation_tripod : ¬ Kills Witness.rotation (Space.of ℚ 1 tripod) := by
  obtain ⟨d, ⟨b⟩⟩ := HomogeneousBasisSanity.exists_homogeneousBasis Witness.rotation
  refine not_kills_tripod MetrizedSanity.rotation_isMetrized_dotForm ⟨![1, 0, 0], ![0, 1, 0], ?_⟩ b
  exact fun h => by simpa [Witness.rotation_bracket, cross_apply] using congrFun h 2

/-- Link. A simple metrized Lie superalgebra of finite dimension over an algebraically closed field
kills an element of Vogel's algebra exactly when all its characters vanish there. -/
theorem kills_val_iff {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {L : Type*}
    [AddCommGroup L] [Module K L] [FiniteDimensional K L] {g : LieSuperalgebraB K L}
    (hs : g.IsSimple) (u : Lambda) :
    Kills g (Lambda.val u) ↔ ∀ B, g.IsMetrized B → g.vogelCharacter B u = 0 := by
  refine ⟨fun hk B h => ?_, fun hk B h d b => ?_⟩
  · obtain ⟨d, ⟨b⟩⟩ := HomogeneousBasisSanity.exists_homogeneousBasis g
    refine DiagramTensorSanity.vogelCharacter_eq_of_tripod h hs.1 b ?_
    rw [hk B h d b, zero_smul]
  · have h1 := DiagramTensorSanity.diagramTensor_act_eq_vogelCharacter_smul_of_isSimple h hs b u 3 1
      tripod tripod_connected one_pos
    rwa [hk B h, zero_smul, ← cls_fin, Lambda.act_tripod] at h1

end Published2.LieSuper.KillsSanity
