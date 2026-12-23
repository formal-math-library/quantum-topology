import Canon.Other.Proofs.Lemmas.Skein.LocalModel.GraphModel
import Mathlib.Topology.Connected.Clopen

/-!
# Connected graph models

A graph model whose spine is connected has a connected graph: the centres, radii and axes of a
class of vertices and of the other vertices are disjoint closed sets covering the spine.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.Skein.GraphModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

/-- The part of the spine that belongs to a set of vertices. -/
private def partSpine (Γ : GraphModel o) (S : Set Γ.Vertex) : Set M :=
  (⋃ v ∈ S, {Γ.ball v 0}) ∪
    (⋃ a ∈ Γ.endPoint ⁻¹' S,
      (fun r : ℝ => Γ.ball (Γ.endPoint a) (r • radialVector (Γ.angle a))) '' Icc 0 3) ∪
    ⋃ e ∈ {e | Γ.endPoint (e, true) ∈ S}, (fun t : ℝ => Γ.tube e !₂[t, 0, 0]) '' Icc (-1) 1

/-- A graph model with connected spine has a connected graph. -/
theorem isConnectedGraph_of_isConnected_spine [T2Space M] (Γ : GraphModel o)
    (h : IsConnected Γ.spine) : Γ.IsConnectedGraph := by
  classical
  have hne : Nonempty Γ.Vertex := by
    obtain ⟨x, (hx | hx) | hx⟩ := h.1
    · obtain ⟨v, -⟩ := mem_iUnion.1 hx; exact ⟨v⟩
    · obtain ⟨a, -⟩ := mem_iUnion.1 hx; exact ⟨Γ.endPoint a⟩
    · obtain ⟨e, -⟩ := mem_iUnion.1 hx; exact ⟨Γ.endPoint (e, true)⟩
  refine ⟨hne, fun v w => ?_⟩
  set S := {u | Relation.ReflTransGen Γ.Adjacent v u}
  have hS : ∀ e s, Γ.endPoint (e, s) ∈ S → ∀ s', Γ.endPoint (e, s') ∈ S := fun e s hs s' => by
    rcases eq_or_ne s' s with rfl | hs'
    · exact hs
    · exact Relation.ReflTransGen.tail hs ⟨e, s, rfl, by rw [Bool.eq_not.2 hs']⟩
  have hnorm : ∀ θ : ℝ, ‖radialVector θ‖ = 1 := fun θ => by
    simp [radialVector, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hball : ∀ θ : ℝ, ∀ r ∈ Icc (0 : ℝ) 3,
      r • radialVector θ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3 := fun θ r hr => by
    simp [norm_smul, hnorm, abs_of_nonneg hr.1, hr.2]
  have hslab : ∀ t ∈ Icc (-1 : ℝ) 1, (!₂[t, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ closedSlab :=
    fun t ht => by
      have := abs_le.2 ht
      simp [closedSlab]
      linarith
  -- A point of the spine determines whether its owner lies in the class.
  have hpart : ∀ T : Set Γ.Vertex, ∀ x ∈ partSpine Γ T,
      (∃ u ∈ T, x ∈ Γ.ball u '' closedBall 0 3) ∨
        ∃ e, Γ.endPoint (e, true) ∈ T ∧ x ∈ Γ.tube e '' closedSlab := by
    rintro T x ((hx | hx) | hx) <;> simp only [mem_iUnion] at hx
    · obtain ⟨u, hu, rfl⟩ := hx
      exact .inl ⟨u, hu, 0, by simp, rfl⟩
    · obtain ⟨a, ha, r, hr, rfl⟩ := hx
      exact .inl ⟨_, ha, _, hball _ r hr, rfl⟩
    · obtain ⟨e, he, t, ht, rfl⟩ := hx
      exact .inr ⟨e, he, _, hslab t ht, rfl⟩
  have hbt : ∀ u e, ∀ x ∈ Γ.ball u '' closedBall 0 3, x ∈ Γ.tube e '' closedSlab →
      (u ∈ S ↔ Γ.endPoint (e, true) ∈ S) := by
    rintro u e x ⟨q, hq, rfl⟩ ⟨p, hp, he⟩
    obtain ⟨s, -, rfl, -⟩ := Γ.eq_portMap_of_ball_eq_tube u e q hq p hp he.symm
    exact ⟨fun h => hS e s h true, fun h => hS e true h s⟩
  have hdisj : ∀ x, x ∈ partSpine Γ S → x ∉ partSpine Γ Sᶜ := fun x hx hx' => by
    rcases hpart S x hx with ⟨u, hu, hxu⟩ | ⟨e, he, hxe⟩ <;>
      rcases hpart Sᶜ x hx' with ⟨u', hu', hxu'⟩ | ⟨e', he', hxe'⟩
    · exact Set.disjoint_left.1 (Γ.disjoint_ball u u' fun h => hu' (h ▸ hu)) hxu hxu'
    · exact he' ((hbt u e' x hxu hxe').1 hu)
    · exact hu' ((hbt u' e x hxu' hxe).2 he)
    · exact Set.disjoint_left.1 (Γ.disjoint_tube e e' fun h => he' (h ▸ he)) hxe hxe'
  have hclosed : ∀ T : Set Γ.Vertex, IsClosed (partSpine Γ T) := fun T => by
    refine ((isCompact_iUnion fun u => isCompact_iUnion fun _ => isCompact_singleton).union
      (isCompact_iUnion fun a => isCompact_iUnion fun _ => ?_)).union
      (isCompact_iUnion fun e => isCompact_iUnion fun _ => ?_) |>.isClosed
    · exact isCompact_Icc.image (((Γ.isPositiveEmbedding_ball _).1.continuous).comp
        (continuous_id.smul continuous_const))
    · exact isCompact_Icc.image (((Γ.isPositiveEmbedding_tube _).1.continuous).comp (by fun_prop))
  have hcov : Γ.spine ⊆ partSpine Γ S ∪ partSpine Γ Sᶜ := by
    rintro x ((hx | hx) | hx) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    · by_cases hu : i ∈ S
      · exact .inl (.inl (.inl (mem_biUnion hu hi)))
      · exact .inr (.inl (.inl (mem_biUnion hu hi)))
    · by_cases hu : Γ.endPoint i ∈ S
      · exact .inl (.inl (.inr (mem_biUnion (show i ∈ Γ.endPoint ⁻¹' S from hu) hi)))
      · exact .inr (.inl (.inr (mem_biUnion (show i ∈ Γ.endPoint ⁻¹' Sᶜ from hu) hi)))
    · by_cases hu : Γ.endPoint (i, true) ∈ S
      · exact .inl (.inr (mem_biUnion (show i ∈ {e | Γ.endPoint (e, true) ∈ S} from hu) hi))
      · exact .inr (.inr (mem_biUnion (show i ∈ {e | Γ.endPoint (e, true) ∈ Sᶜ} from hu) hi))
  have hcentre : ∀ T : Set Γ.Vertex, ∀ u ∈ T, Γ.ball u 0 ∈ Γ.spine ∩ partSpine Γ T :=
    fun T u hu => ⟨.inl (.inl (mem_iUnion.2 ⟨u, rfl⟩)), .inl (.inl (mem_biUnion hu rfl))⟩
  by_contra hw
  obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 h.isPreconnected _ _ (hclosed S)
    (hclosed Sᶜ) hcov ⟨_, hcentre S v Relation.ReflTransGen.refl⟩ ⟨_, hcentre Sᶜ w hw⟩
  exact hdisj x hx hx'

end Canon.Skein.GraphModel

end
