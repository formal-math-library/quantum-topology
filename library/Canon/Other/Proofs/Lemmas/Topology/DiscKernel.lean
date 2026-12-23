import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Canon.Other.Proofs.Lemmas.Topology.PolarDisc
import Mathlib.Analysis.Convex.Contractible

/-!
# Singular discs and the kernel on fundamental groups

An embedded subspace that is not injective on fundamental groups holds a map of the circle that is
not null-homotopic in it and is the rim of a singular disc of the space.

## Main results

* `Canon.nullhomotopic_of_disc`: the rim of a disc is null-homotopic;
* `Canon.exists_disc_of_not_injective`.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace Canon

variable {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]

/-- Every point of the circle is on the loop round it. -/
theorem exists_rimLoop_eq (z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : ∃ θ, rimLoop θ = z := by
  obtain ⟨⟨ρ, θ⟩, h⟩ := surjective_discPolar ⟨z, sphere_subset_closedBall z.2⟩
  obtain rfl : ρ = 1 := Subtype.ext <| by
    simpa [coe_discPolar, norm_turnPolar, abs_of_nonneg ρ.2.1] using
      congrArg (fun w => ‖Subtype.val w‖) h
  exact ⟨θ, Subtype.ext ((coe_discPolar (1, θ)).symm.trans (congrArg Subtype.val h))⟩

/-- The restriction to the rim of a map of the disc is null-homotopic. -/
theorem nullhomotopic_of_disc (F : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, X))
    {R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, X)}
    (h : ∀ z, R z = F ⟨z, sphere_subset_closedBall z.2⟩) : R.Nullhomotopic := by
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  let j : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨Set.inclusion sphere_subset_closedBall, continuous_inclusion _⟩
  rw [show R = F.comp ((ContinuousMap.id _).comp j) from ContinuousMap.ext h]
  exact ((id_nullhomotopic _).comp_left j).comp_right F

/-- A null loop is the rim of a singular disc. -/
theorem exists_disc_of_homotopic_refl {x : X} {γ : Path x x} (h : γ.Homotopic (Path.refl x)) :
    ∃ F : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, X),
      ∀ θ, F ⟨rimLoop θ, sphere_subset_closedBall (rimLoop θ).2⟩ = γ θ := by
  obtain ⟨K⟩ := h
  obtain ⟨F, hF⟩ := exists_disc_lift ⟨fun q => K (unitInterval.symm q.1, q.2), by fun_prop⟩
    (fun θ => by simp) (fun ρ => by simp)
  refine ⟨F, fun θ => ?_⟩
  rw [show (⟨rimLoop θ, sphere_subset_closedBall (rimLoop θ).2⟩ :
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = discPolar (1, θ) from rfl, hF]
  simp

/-- An embedded subspace that is not injective on fundamental groups holds a map of the circle
which is not null-homotopic in it and is the rim of a singular disc of the space. -/
theorem exists_disc_of_not_injective {f : C(T, X)} (hf : IsEmbedding f) {x : T}
    (h : ¬ Function.Injective (FundamentalGroup.map f x)) :
    ∃ (F : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, X))
      (R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, T)),
      (∀ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        F ⟨z, sphere_subset_closedBall z.2⟩ = f (R z)) ∧ ¬ R.Nullhomotopic := by
  rw [fundamentalGroup_map_injective_iff] at h
  obtain ⟨q, hq, hne⟩ : ∃ q : Path.Homotopic.Quotient x x,
      q.map f = .refl (f x) ∧ q ≠ .refl x := by
    by_contra! hc
    exact h hc
  induction q using Path.Homotopic.Quotient.ind with | mk γ =>
  obtain ⟨F, hrim⟩ := exists_disc_of_homotopic_refl (γ := γ.map f.continuous)
    (Path.Homotopic.Quotient.exact hq)
  have hmem : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      F ⟨z, sphere_subset_closedBall z.2⟩ ∈ range f := fun z => by
    obtain ⟨θ, rfl⟩ := exists_rimLoop_eq z
    exact ⟨γ θ, (hrim θ).symm⟩
  let R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, T) :=
    ⟨fun z => hf.toHomeomorph.symm ⟨_, hmem z⟩, hf.toHomeomorph.symm.continuous.comp
      ((F.continuous.comp (continuous_inclusion sphere_subset_closedBall)).subtype_mk _)⟩
  have hR : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
    F ⟨z, sphere_subset_closedBall z.2⟩ = f (R z) := fun z =>
    (congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨_, hmem z⟩)).symm
  refine ⟨F, R, hR, fun hn => hne (Path.Homotopic.Quotient.eq.2 ?_)⟩
  exact homotopic_refl_of_rim_nullhomotopic hn fun θ => hf.injective ((hR _).symm.trans (hrim θ))

end Canon

end
