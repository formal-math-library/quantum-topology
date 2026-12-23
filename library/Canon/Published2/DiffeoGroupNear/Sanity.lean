/-
Tests for the group of diffeomorphisms that are the identity near a subset.
-/
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.StableMappingClass.Bridge.PlaneSwirl
import Canon.Manifold.Models.ClosedBallTwist
import Canon.Published2.DiffeoGroupNear

/-!
# Tests for the diffeomorphisms that are the identity near a subset

The twists of the closed disc are the identity near its boundary.  The twist about a circle of a
surface is the identity near a smaller concentric circle; a half turn of a disc fixes its centre,
but is not the identity near it.
-/

namespace Published2.DiffeoGroupNearSanity

open Function Metric Set StableMappingClass
open scoped Manifold ContDiff Topology

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M)

/-- Near the empty set there is no condition. -/
theorem diffeoGroupNear_empty : diffeoGroupNear o ∅ = Surface.orientationPreserving o := by
  ext f
  simp [diffeoGroupNear, Subgroup.mem_mk]

/-- Only the identity is the identity near the whole manifold. -/
theorem diffeoGroupNear_univ : diffeoGroupNear o univ = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun f hf => Homeomorph.ext fun x => ?_
  have h : ∀ᶠ x in 𝓝ˢ (univ : Set M), f x = x := hf.2
  rw [nhdsSet_univ] at h
  exact Filter.eventually_top.1 h x

/-- The members are the orientation-preserving diffeomorphisms that fix all points of some open set
around `A`. -/
theorem mem_diffeoGroupNear_iff {A : Set M} {f : M ≃ₜ M} : f ∈ diffeoGroupNear o A ↔
    f ∈ Surface.orientationPreserving o ∧ ∃ U, IsOpen U ∧ A ⊆ U ∧ f ∈ Homeomorph.fixing U :=
  and_congr_right fun _ => eventually_nhdsSet_iff_exists

/-- The members for the boundary fix the boundary, so they belong to the group `Diff⁺(M, ∂M)` from
which mapping classes are made. -/
theorem diffeoGroupNear_boundary_le :
    diffeoGroupNear o (I.boundary M) ≤ Surface.diffeoGroup o ∅ := fun f hf =>
  ⟨⟨hf.1, fun x hx => Filter.Eventually.self_of_nhdsSet (p := fun y => f y = y) hf.2 x hx⟩,
    image_empty _⟩

end General

section Disc

open Manifold ClosedBallTwist

/-- The twists of the closed disc are the identity near the boundary, and the twist by one turn is
not the identity of the disc. -/
theorem twist_mem_diffeoGroupNear_boundary (o : Manifold.Orientation (𝓡∂ 2) (ClosedBall 2)) :
    (∀ s, twist s ∈ diffeoGroupNear o ((𝓡∂ 2).boundary (ClosedBall 2))) ∧ twist 1 ≠ 1 := by
  refine ⟨fun s => ⟨⟨contMDiff_twist s, contMDiff_twist_symm s, twist_preserves o s⟩,
    eventually_nhdsSet_iff_forall.2 fun x hx => twist_eventuallyEq_id s ?_⟩, fun h => ?_⟩
  · rwa [ClosedBall.boundary_eq] at hx
  · let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 √(1 / 2)
    have hv : ‖v‖ ^ 2 = 1 / 2 := by simp [v]
    have h1 : planeTwist 1 v = v := congrArg ClosedBall.val (DFunLike.congr_fun h (ClosedBall.mk v
      ((sq_le_one_iff₀ (norm_nonneg _)).1 (hv.trans_le one_half_lt_one.le))))
    have h2 : 0 < √(1 / 2) := by positivity
    have h3 : -√(1 / 2) = √(1 / 2) := by
      simpa [v] using congrArg (· 0) ((planeTwist_one_of_eq hv).symm.trans h1)
    linarith

end Disc

section Surfaces

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] [T2Space X] (o : Manifold.Orientation (𝓡 2) X)
  {D : EuclideanSpace ℝ (Fin 2) → X} (hDs : ContMDiff (𝓡 2) (𝓡 2) ∞ D) (hD : Injective D)
  (hDd : ∀ z, Bijective (mfderiv (𝓡 2) (𝓡 2) D z))

/-- The twist about a circle in a disc of a surface is the identity near the smaller concentric
circle of radius `1`. -/
theorem twist_mem_diffeoGroupNear :
    swirlHomeo hDs hD hDd 1 ∈ diffeoGroupNear o (D '' sphere 0 1) := by
  refine ⟨(swirlHomeo_mem_diffeoGroup o hDs hD hDd 1).1.1, eventually_nhdsSet_iff_exists.2
    ⟨D '' ball 0 2, Manifold.isOpenMap_of_bijective_mfderiv (hDs.of_le (by simp)) hDd _ isOpen_ball,
      image_mono (sphere_subset_closedBall.trans (closedBall_subset_ball one_lt_two)), ?_⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  refine (swirl_apply hD 1 z).trans (congrArg D ?_)
  exact_mod_cast planeSwirl_intCast_of_le_two 1 (mem_ball_zero_iff.1 hz).le

/-- A failure. The half turn of a disc fixes its centre, but is not the identity near the centre. -/
theorem halfTurn_notMem_diffeoGroupNear :
    swirlHomeo hDs hD hDd (1 / 2) ∈ Surface.orientationPreserving o ⊓ Homeomorph.fixing {D 0} ∧
      swirlHomeo hDs hD hDd (1 / 2) ∉ diffeoGroupNear o {D 0} := by
  refine ⟨⟨(swirlHomeo_mem_diffeoGroup o hDs hD hDd _).1.1, ?_⟩, fun h => ?_⟩
  · rintro _ rfl
    exact (swirl_apply hD _ 0).trans (congrArg D (planeSwirl_apply_zero _))
  · have h1 : ∀ᶠ z in 𝓝 0, swirl D (1 / 2) (D z) = D z :=
      hDs.continuous.continuousAt.eventually (nhdsSet_singleton (x := D 0) ▸ h.2)
    have h2 : ∀ᶠ z : EuclideanSpace ℝ (Fin 2) in 𝓝[≠] 0, z = 0 := by
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds,
        nhdsWithin_le_nhds (closedBall_mem_nhds 0 two_pos)] with z hz hz2
      have h3 := hD ((swirl_apply hD _ z).symm.trans hz)
      rw [planeSwirl_of_le_two _ (mem_closedBall_zero_iff.1 hz2),
        show 2 * Real.pi * (1 / 2) = Real.pi by ring] at h3
      ext i
      have hi := congrArg (· i) h3
      fin_cases i <;> simp [FactorizationHomology.PlaneMap.rot] at hi ⊢ <;> linarith
    obtain ⟨z, hz, hz0⟩ := (h2.and self_mem_nhdsWithin).exists
    exact hz0 hz

end Surfaces

end Published2.DiffeoGroupNearSanity
