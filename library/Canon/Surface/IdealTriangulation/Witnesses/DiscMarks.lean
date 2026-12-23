/-
The closed disc without one or two points or arcs of its boundary circle has no ideal
triangulation.
-/
import Canon.Lemmas.Surface.IdealTriangulationContractible
import Canon.Manifold.Models.ClosedBall
import Mathlib.Analysis.Convex.Contractible

/-!
# The disc with at most two marked points or marked arcs

The closed disc without points of its boundary circle is contractible, so an ideal triangulation
of it has at least three boundary edges.  The boundary circle of the closed disc without two of
its arcs has at most two components, so the closed disc without one or two arcs or points of its
boundary circle has no ideal triangulation: a disc with one or two marked points, or boundary
edges, cannot be cut into triangles.

* `Surface.IdealTriangulation.contractibleSpace_disc`: the closed disc without points of its
  boundary circle is contractible.
* `Surface.IdealTriangulation.false_of_disc_compl_eq_arcs`,
  `Surface.IdealTriangulation.false_of_disc_compl_eq_pair`: the closed disc without two arcs, or
  two points, of its boundary circle has no ideal triangulation.
-/

open scoped Manifold

namespace Surface.IdealTriangulation

open Manifold Real Set

variable {F E : Type*}

/-- The closed disc without a set of points of its boundary circle is contractible: it is
star-shaped around the centre. -/
theorem contractibleSpace_disc {U : TopologicalSpace.Opens (ClosedBall 2)}
    (hU : ∀ x ∈ (U : Set (ClosedBall 2))ᶜ, ‖x.val‖ = 1) : ContractibleSpace U := by
  have hmem : ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ < 1 →
      y ∈ ClosedBall.val '' (U : Set (ClosedBall 2)) := by
    intro y hy
    refine ⟨ClosedBall.mk y hy.le, ?_, rfl⟩
    by_contra hn
    have h := hU _ hn
    rw [ClosedBall.val_mk] at h
    linarith
  have hstar : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin 2))
      (ClosedBall.val '' (U : Set (ClosedBall 2))) := by
    intro y hy a b ha hb hab
    rw [smul_zero, zero_add]
    have hb1 : b ≤ 1 := by linarith
    rcases eq_or_lt_of_le hb1 with rfl | hlt
    · rw [one_smul]
      exact hy
    · refine hmem _ ?_
      obtain ⟨x, -, rfl⟩ := hy
      rw [norm_smul, Real.norm_of_nonneg hb]
      calc b * ‖x.val‖ ≤ b * 1 := mul_le_mul_of_nonneg_left (ClosedBall.norm_val_le x) hb
        _ < 1 := by linarith
  have : ContractibleSpace (ClosedBall.val '' (U : Set (ClosedBall 2))) :=
    hstar.contractibleSpace ⟨0, hmem 0 (by simp)⟩
  exact (ClosedBall.isEmbedding_val.homeomorphImage (U : Set (ClosedBall 2))).contractibleSpace

/-- The closed disc without a set of points of its boundary circle has no ideal triangulation
when the rest of the circle is the union of two preconnected sets.  An ideal triangulation of a
contractible surface has at least three boundary edges, and the boundary edges are the
components of the boundary. -/
theorem false_of_disc_of_isPreconnected {U : TopologicalSpace.Opens (ClosedBall 2)}
    (hU : ∀ x ∈ (U : Set (ClosedBall 2))ᶜ, ‖x.val‖ = 1)
    {A₁ A₂ : Set (EuclideanSpace ℝ (Fin 2))} (h₁ : IsPreconnected A₁) (h₂ : IsPreconnected A₂)
    (hA : A₁ ∪ A₂ = {x | ‖x‖ = 1} ∩ ClosedBall.val '' (U : Set (ClosedBall 2)))
    (T : IdealTriangulation U F E) : False := by
  have := contractibleSpace_disc hU
  have h3 := T.three_le_card_isBoundaryEdge_of_contractibleSpace
  let j : U → EuclideanSpace ℝ (Fin 2) := fun u => u.1.val
  have hj : Topology.IsInducing j :=
    (ClosedBall.isEmbedding_val.comp Topology.IsEmbedding.subtypeVal).isInducing
  have himg : ∀ A : Set (EuclideanSpace ℝ (Fin 2)), A ⊆ A₁ ∪ A₂ → j '' (j ⁻¹' A) = A := by
    intro A hsub
    refine Set.image_preimage_eq_of_subset fun x hx => ?_
    obtain ⟨-, y, hy, rfl⟩ := hA ▸ hsub hx
    exact ⟨⟨y, hy⟩, rfl⟩
  have hB₁ : IsPreconnected (j ⁻¹' A₁) :=
    hj.isPreconnected_image.1 (by rw [himg A₁ Set.subset_union_left]; exact h₁)
  have hB₂ : IsPreconnected (j ⁻¹' A₂) :=
    hj.isPreconnected_image.1 (by rw [himg A₂ Set.subset_union_right]; exact h₂)
  have hcover : j ⁻¹' A₁ ∪ j ⁻¹' A₂ = (𝓡∂ 2).boundary U := by
    ext u
    have h1 := T.coe_mem_boundary_iff u
    rw [ClosedBall.boundary_eq] at h1
    rw [← Set.preimage_union, hA, T.boundary_eq_iUnion_edgeSet]
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
      exists_prop]
    rw [← h1]
    exact ⟨fun h => h.1, fun h => ⟨h, u.1, u.2, rfl⟩⟩
  have h2 := T.card_isBoundaryEdge_le_two hB₁ hB₂ hcover
  omega

/-- The closed disc without two arcs of its boundary circle has no ideal triangulation.  The
arcs are the images of the intervals `[a₁, b₁]` and `[a₂, b₂]` of angles, which follow each other
around the circle; they may be reduced to points, may touch and may coincide, so this is the disc
with one or two marked points or boundary edges. -/
theorem false_of_disc_compl_eq_arcs {U : TopologicalSpace.Opens (ClosedBall 2)}
    {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₁₂ : b₁ ≤ a₂) (h₂ : a₂ ≤ b₂) (h₂₁ : b₂ ≤ a₁ + 2 * π)
    (hU : (U : Set (ClosedBall 2))ᶜ =
      {x | x.val ∈ Diagram.roundCurve '' (Icc a₁ b₁ ∪ Icc a₂ b₂)})
    (T : IdealTriangulation U F E) : False := by
  obtain ⟨A₁, A₂, hA₁, hA₂, hA⟩ := exists_isPreconnected_circle_diff_arcs h₁ h₁₂ h₂ h₂₁
  refine false_of_disc_of_isPreconnected (fun x hx => ?_) hA₁ hA₂ ?_ T
  · rw [hU] at hx
    obtain ⟨θ, -, hθ⟩ := hx
    rw [← hθ, roundCurve_norm]
  · rw [hA]
    ext x
    constructor
    · rintro ⟨hx, hxP⟩
      refine ⟨hx, ClosedBall.mk x hx.le, ?_, rfl⟩
      by_contra hn
      have hc : ClosedBall.mk x hx.le ∈ (U : Set (ClosedBall 2))ᶜ := hn
      rw [hU] at hc
      exact hxP hc
    · rintro ⟨hx, y, hy, rfl⟩
      refine ⟨hx, fun hP => ?_⟩
      have hc : y ∈ (U : Set (ClosedBall 2))ᶜ := by
        rw [hU]
        exact hP
      exact hc hy

/-- The closed disc without two points of its boundary circle, which may coincide, has no ideal
triangulation. -/
theorem false_of_disc_compl_eq_pair {U : TopologicalSpace.Opens (ClosedBall 2)}
    {p q : ClosedBall 2} (hp : ‖p.val‖ = 1) (hq : ‖q.val‖ = 1)
    (hU : (U : Set (ClosedBall 2))ᶜ = {p, q}) (T : IdealTriangulation U F E) : False := by
  obtain ⟨α, -, hα⟩ := exists_mem_Ico_roundCurve_eq 0 hp
  obtain ⟨β, hβ, hβ'⟩ := exists_mem_Ico_roundCurve_eq α hq
  refine false_of_disc_compl_eq_arcs (le_refl α) hβ.1 (le_refl β) hβ.2.le ?_ T
  rw [hU, Set.Icc_self, Set.Icc_self]
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.image_union,
    Set.image_singleton, Set.mem_union]
  rw [hα, hβ']
  constructor
  · rintro (rfl | rfl)
    exacts [Or.inl rfl, Or.inr rfl]
  · rintro (h | h)
    exacts [Or.inl (ClosedBall.ext h), Or.inr (ClosedBall.ext h)]

end Surface.IdealTriangulation
