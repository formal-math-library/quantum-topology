import Canon.Published2.NoClosedComponents
import Canon.Sutured.DecomposingSurface
import Mathlib.Analysis.Convex.Topology

/-!
# Tests for surfaces without closed components
-/

namespace Published2.NoClosedComponentsSanity

open Set Topology
open scoped Manifold ContDiff

variable {X : Type*} [TopologicalSpace X]

/-- A surface without closed components, taken in itself. -/
theorem hasNoClosedComponents_univ {B : Set X} :
    HasNoClosedComponents univ B ↔ ∀ x, (connectedComponent x ∩ B).Nonempty := by
  simp [HasNoClosedComponents, connectedComponentIn_univ]

/-- A connected surface has no closed components if and only if it reaches the boundary. -/
theorem hasNoClosedComponents_of_isPreconnected {S B : Set X} (hS : IsPreconnected S)
    (hne : S.Nonempty) : HasNoClosedComponents S B ↔ (S ∩ B).Nonempty := by
  obtain ⟨y, hy⟩ := hne
  refine ⟨fun h => ?_, fun h x hx => ?_⟩
  · have := h y hy
    rwa [hS.connectedComponentIn hy] at this
  · rwa [hS.connectedComponentIn hx]

/-- Non-example. A nonempty surface in a closed manifold has closed components. -/
theorem not_hasNoClosedComponents_empty {S : Set X} (hS : S.Nonempty) :
    ¬ HasNoClosedComponents S ∅ := fun h => by
  obtain ⟨x, hx⟩ := hS
  simpa using h x hx

/-- Example. A flat disc across the unit ball has no closed components. -/
theorem hasNoClosedComponents_disc : HasNoClosedComponents
    {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ 1 ∧ x 2 = 0} {x | ‖x‖ = 1} := by
  have hc : Convex ℝ {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ 1 ∧ x 2 = 0} := by
    have h1 := convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
    intro x hx y hy a b ha hb hab
    refine ⟨?_, by simp [hx.2, hy.2]⟩
    simpa using h1 (x := x) (by simpa using hx.1) (y := y) (by simpa using hy.1) ha hb hab
  have h1 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
  have h2 : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈
      {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ 1 ∧ x 2 = 0} := ⟨h1.le, by simp⟩
  exact (hasNoClosedComponents_of_isPreconnected hc.isPreconnected ⟨_, h2⟩).2 ⟨_, h2, h1⟩

/-- Non-example. Together with a small sphere beside it in the ball it has a closed component. -/
theorem not_hasNoClosedComponents_disc_union_sphere : ¬ HasNoClosedComponents
    ({x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ 1 ∧ x 2 = 0} ∪
      Metric.sphere (EuclideanSpace.single 2 (1 / 2)) (1 / 4)) {x | ‖x‖ = 1} := by
  intro h
  set c : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (1 / 2) with hc
  have hx : EuclideanSpace.single (2 : Fin 3) (3 / 4 : ℝ) ∈ Metric.sphere c (1 / 4) := by
    have h1 : EuclideanSpace.single (2 : Fin 3) (3 / 4 : ℝ) - c =
        EuclideanSpace.single 2 (1 / 4) := by
      ext k
      fin_cases k <;> simp [hc]
      norm_num
    rw [mem_sphere_iff_norm, h1, PiLp.norm_single]
    norm_num
  obtain ⟨y, hy, hy1⟩ := h _ (Or.inr hx)
  have hS : {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ 1 ∧ x 2 = 0} ∪ Metric.sphere c (1 / 4) ⊆
      {x | x 2 < 1 / 8} ∪ {x | 1 / 8 < x 2} := by
    rintro x (⟨-, hx⟩ | hx)
    · exact Or.inl (by simp [hx])
    · right
      have h2 := (PiLp.norm_apply_le (x - c) 2).trans_eq (mem_sphere_iff_norm.1 hx)
      have h3 := (abs_le.1 h2).1
      simp only [hc, PiLp.sub_apply, PiLp.single_apply, if_true] at h3
      change 1 / 8 < x 2
      linarith
  have hU : IsOpen {x : EuclideanSpace ℝ (Fin 3) | x 2 < 1 / 8} :=
    isOpen_lt (by fun_prop) continuous_const
  have hV : IsOpen {x : EuclideanSpace ℝ (Fin 3) | 1 / 8 < x 2} :=
    isOpen_lt continuous_const (by fun_prop)
  have h3 : (1 / 8 : ℝ) < EuclideanSpace.single (2 : Fin 3) (3 / 4 : ℝ) 2 := by
    simp
    norm_num
  have h4 := isPreconnected_connectedComponentIn.subset_right_of_subset_union hU hV
    (disjoint_left.2 fun x (h1 : x 2 < 1 / 8) h2 => lt_asymm h1 h2)
    ((connectedComponentIn_subset _ _).trans hS)
    ⟨_, mem_connectedComponentIn (Or.inr hx), h3⟩
  have h5 : (1 / 8 : ℝ) < y 2 := h4 hy
  rcases connectedComponentIn_subset _ _ hy with ⟨-, h6⟩ | h6
  · rw [h6] at h5
    norm_num at h5
  · have h7 : ‖c‖ = 1 / 2 := by
      rw [hc, PiLp.norm_single]
      norm_num
    have h8 := norm_le_norm_sub_add y c
    rw [mem_sphere_iff_norm.1 h6, h7, hy1] at h8
    norm_num at h8

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o}

/-- A decomposing surface of a sutured manifold has no closed components if and only if each of its
components has boundary, the first condition on a nice surface. -/
theorem hasNoClosedComponents_carrier (S : Sutured.DecomposingSurface γ) :
    HasNoClosedComponents S.carrier ((𝓡∂ 3).boundary M) ↔
      ∀ x : S.Surface, (connectedComponent x ∩ (𝓡∂ 2).boundary S.Surface).Nonempty := by
  have hf : IsEmbedding fun x : S.Surface => S.tube (x, 0) :=
    S.isDecomposingTube.2.1.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hr : S.carrier = range fun x : S.Surface => S.tube (x, 0) := by
    ext y
    constructor
    · rintro ⟨⟨x, t⟩, rfl, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(x, 0), rfl, rfl⟩
  have hb (x : S.Surface) := S.isDecomposingTube.2.2.2.1 (x, 0)
  have key (x : S.Surface) : connectedComponentIn S.carrier (S.tube (x, 0)) =
      (fun x : S.Surface => S.tube (x, 0)) '' connectedComponent x := by
    have hx : S.tube (x, 0) ∈ S.carrier := ⟨(x, 0), rfl, rfl⟩
    refine Subset.antisymm ?_ ?_
    · have h1 : connectedComponentIn S.carrier (S.tube (x, 0)) ⊆
          range fun x : S.Surface => S.tube (x, 0) := hr ▸ connectedComponentIn_subset _ _
      rw [← image_preimage_eq_of_subset h1]
      refine image_mono (IsPreconnected.subset_connectedComponent ?_ (mem_connectedComponentIn hx))
      rw [← hf.isInducing.isPreconnected_image, image_preimage_eq_of_subset h1]
      exact isPreconnected_connectedComponentIn
    · exact (isPreconnected_connectedComponent.image _ hf.continuous.continuousOn)
        |>.subset_connectedComponentIn (mem_image_of_mem _ mem_connectedComponent)
          (hr ▸ image_subset_range _ _)
  constructor
  · intro h x
    obtain ⟨y, hy, hy1⟩ := h (S.tube (x, 0)) ⟨(x, 0), rfl, rfl⟩
    rw [key] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨z, hz, (hb z).1 hy1⟩
  · intro h y hy
    obtain ⟨⟨x, t⟩, rfl, rfl⟩ := hy
    obtain ⟨z, hz, hz1⟩ := h x
    exact ⟨S.tube (z, 0), (key x).symm ▸ mem_image_of_mem _ hz, (hb z).2 hz1⟩

end

end Published2.NoClosedComponentsSanity
