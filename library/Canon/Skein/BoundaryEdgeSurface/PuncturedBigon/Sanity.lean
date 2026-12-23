/-
Tests for the punctured bigon: consequences of the definition, the standard punctured bigon on
the closed annulus with its presenting graph, and marked surfaces and arcs that fail.
-/
import Canon.Lemmas.Skein.DiscHoles
import Canon.Lemmas.Skein.PuncturedBigon.Corner
import Canon.Lemmas.Skein.PuncturedBigon.RoundAnnulus
import Canon.Lemmas.Skein.PuncturedBigon.Winding
import Canon.Skein.BoundaryEdgeSurface.PuncturedBigon
import Canon.Skein.BoundaryEdgeSurface.PuncturedMonogon.Sanity

/-!
# Tests for the punctured bigon

## General consequences

A corner arc is an embedded arc that meets the boundary exactly at its two end points, the
middle points of two different boundary edges.  A punctured bigon has exactly two boundary
edges, its surface is homeomorphic to the closed annulus `circle × [0, 1]` and is not simply
connected, its two arcs are different, and the pair of the reversed arcs in the opposite order
is again a presenting graph of it.  Forgetting one of its two boundary edges leaves the
punctured monogon `m_1` of `Skein.BoundaryEdgeSurface.IsPuncturedMonogon`.

## The standard punctured bigon

On the closed annulus `circle × [0, 1]` with the two boundary edges of angles `[0, 1]` and
`[2, 3]` on the circle `circle × {0}`, the arcs `alpha` and `beta` of
`Canon.Lemmas.Skein.PuncturedBigon.Model` form a presenting graph:
`Skein.PuncturedBigonSanity.isPuncturedBigon_surface`.  The middle points of the edges are the
points at the angles `1 / 2` and `5 / 2`, the circle `circle × {1}` is the only inner puncture
and there are two boundary punctures.

## What fails

* The reverse of `alpha` and the arc `beta` itself are not corner arcs: they join the right
  points, but in the wrong direction around the annulus.  So `(beta, alpha)`, `(alpha, alpha)`
  and `(alpha, beta⁻¹)` are not presenting graphs of the kind asked for.
* The arc of the boundary circle between the two middle points is not a corner arc.
* The annulus with one boundary edge and the disc with any boundary edges are not punctured
  bigons.
-/

namespace Skein.PuncturedBigonSanity

open Metric Set Real unitInterval Surface.CutExamples
open Skein.BoundaryEdgeSurface Skein.BoundaryEdgeSurface.IsPuncturedBigon
open Skein.BoundaryEdgeSurfaceSanity Skein.PuncturedBigonModel
open scoped Manifold ContDiff

/-! ### General consequences -/

section General

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {A : Set (Set S)}
  {M : BoundaryEdgeSurface S A} {α β γ : I → S}

/-- The middle point of a boundary edge is a point of this edge other than its first point and
its last point. -/
theorem edgeMidpoint_mem (M : BoundaryEdgeSurface S A) (a : A) :
    edgeMidpoint M a ∈ (a : Set S) ∧ edgeMidpoint M a ≠ M.param a 0 ∧
      edgeMidpoint M a ≠ M.param a 1 := by
  refine ⟨param_mem M a _, fun h => ?_, fun h => ?_⟩
  · have := congrArg Subtype.val ((isEmbedding_param M a).injective h)
    norm_num at this
  · have := congrArg Subtype.val ((isEmbedding_param M a).injective h)
    norm_num at this

/-- A corner arc is a continuous injective map: an embedded arc. -/
theorem continuous_injective_of_isCornerArc (h : IsCornerArc M γ) :
    Continuous γ ∧ Function.Injective γ := by
  obtain ⟨a, b, P, -, -, -, -, -, -, K, hK, hK0, -, hKi, -⟩ := h
  have e : γ = fun t => K (0, t) := funext fun t => (hK0 t).symm
  rw [e]
  exact ⟨hK.comp (by fun_prop), hKi 0⟩

/-- A corner arc meets the boundary of the surface exactly at its two end points. -/
theorem mem_boundary_iff_of_isCornerArc (h : IsCornerArc M γ) (t : I) :
    γ t ∈ (𝓡∂ 2).boundary S ↔ t = 0 ∨ t = 1 := by
  obtain ⟨a, b, P, -, -, -, h0, h1, hprop, -⟩ := h
  refine ⟨hprop t, ?_⟩
  rintro (rfl | rfl)
  · rw [h0]
    exact param_mem_boundary M a _
  · rw [h1]
    exact param_mem_boundary M b _

/-- A corner arc runs from the middle point of a boundary edge to the middle point of another
boundary edge. -/
theorem exists_edgeMidpoint_of_isCornerArc (h : IsCornerArc M γ) :
    ∃ a b : A, a ≠ b ∧ γ 0 = edgeMidpoint M a ∧ γ 1 = edgeMidpoint M b := by
  have hinj := (continuous_injective_of_isCornerArc h).2
  obtain ⟨a, b, P, -, -, -, h0, h1, -⟩ := h
  refine ⟨a, b, ?_, h0, h1⟩
  rintro rfl
  have := congrArg Subtype.val (hinj (h0.trans h1.symm))
  norm_num at this

/-- A punctured bigon has exactly two boundary edges. -/
theorem ncard_eq_two_of_isPuncturedBigon (h : M.IsPuncturedBigon α β) : A.ncard = 2 := by
  obtain ⟨⟨aL, aR, hne, rfl⟩, -⟩ := h
  exact ncard_pair hne

/-- The surface of a punctured bigon is homeomorphic to the closed annulus `circle × [0, 1]`,
the surface of the standard punctured bigon: the radius of the inner circle plays no role. -/
theorem nonempty_homeomorph_annulus_of_isPuncturedBigon (h : M.IsPuncturedBigon α β) :
    Nonempty (S ≃ₜ Annulus) := by
  obtain ⟨-, ⟨r, hr, e, -⟩, -⟩ := h
  exact ⟨e.trans (annulusRoundHomeomorph hr).symm⟩

/-- The surface of a punctured bigon is not simply connected: it is not a disc. -/
theorem not_simplyConnectedSpace_of_isPuncturedBigon (h : M.IsPuncturedBigon α β) :
    ¬ SimplyConnectedSpace S := by
  obtain ⟨-, ⟨r, hr, e, -⟩, -⟩ := h
  intro hS
  have hset : closedBall (0 : ℂ) 1 \ ball 0 r =
      closedBall (0 : ℂ) 1 \ ⋃ _ : Unit, ball (0 : ℂ) r := by
    rw [iUnion_const]
  have hs : SimplyConnectedSpace ↥(closedBall (0 : ℂ) 1 \ ⋃ _ : Unit, ball (0 : ℂ) r) :=
    (e.trans (Homeomorph.setCongr hset)).symm.toHomotopyEquiv.simplyConnectedSpace
  exact Complex.not_simplyConnectedSpace_closedBall_diff_iUnion_ball (i := ()) hr.1
    (closedBall_subset_ball hr.2) (fun j hj => absurd rfl hj) hs

/-- The two arcs of a punctured bigon are continuous injective maps. -/
theorem continuous_injective_of_isPuncturedBigon (h : M.IsPuncturedBigon α β) :
    (Continuous α ∧ Function.Injective α) ∧ Continuous β ∧ Function.Injective β := by
  obtain ⟨-, -, hα, hβ, -⟩ := h
  refine ⟨continuous_injective_of_isCornerArc hα, ?_⟩
  have h1 := continuous_injective_of_isCornerArc hβ
  have e : β = fun t => (fun t => β (σ t)) (σ t) :=
    funext fun t => (congrArg β (symm_symm t)).symm
  rw [e]
  exact ⟨h1.1.comp continuous_symm, h1.2.comp symm_bijective.injective⟩

/-- The two arcs of a punctured bigon are different edges of the graph: they do not have the
same points. -/
theorem range_ne_of_isPuncturedBigon (h : M.IsPuncturedBigon α β) : range α ≠ range β := by
  obtain ⟨-, -, -, -, hmeet, -⟩ := h
  intro he
  obtain ⟨t, ht⟩ := he ▸ mem_range_self (f := α) ⟨1 / 2, by norm_num, by norm_num⟩
  rcases (hmeet _ _ ht.symm).1 with h1 | h1
  · have := congrArg Subtype.val h1
    norm_num at this
  · have := congrArg Subtype.val h1
    norm_num at this

/-- Reversing both arcs of a punctured bigon and exchanging them gives again the two edges of a
presenting graph of it: the conditions on `α` and on the reverse of `β` are exchanged. -/
theorem isPuncturedBigon_symm (h : M.IsPuncturedBigon α β) :
    M.IsPuncturedBigon (fun t => β (σ t)) fun t => α (σ t) := by
  obtain ⟨hA, hS, hα, hβ, hmeet, ρ, hρ, hrel⟩ := h
  have e : (fun t => (fun t => α (σ t)) (σ t)) = α :=
    funext fun t => congrArg α (symm_symm t)
  have hα' : range (fun t => α (σ t)) = range α := symm_bijective.surjective.range_comp α
  have hβ' : range (fun t => β (σ t)) = range β := symm_bijective.surjective.range_comp β
  have hr : range (fun t => β (σ t)) ∪ range (fun t => α (σ t)) = range α ∪ range β := by
    rw [hα', hβ', union_comm]
  refine ⟨hA, hS, hβ, by rw [e]; exact hα, fun s t hst => ?_, ρ, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hmeet _ _ hst.symm
    refine ⟨?_, ?_⟩
    · rcases h2 with h2 | h2
      · exact Or.inr (symm_eq_zero.1 h2)
      · exact Or.inl (symm_eq_one.1 h2)
    · rcases h1 with h1 | h1
      · exact Or.inr (symm_eq_zero.1 h1)
      · exact Or.inl (symm_eq_one.1 h1)
  · rw [hr]
    exact hρ
  · rw [hr]
    exact hrel

/-- Forgetting one of the two boundary edges of a punctured bigon leaves the punctured monogon
`m_1`, the annulus with one boundary edge: the surface of a punctured bigon is the disc with
one hole, and its boundary edges lie on the outer circle. -/
theorem isPuncturedMonogon_of_isPuncturedBigon (h : M.IsPuncturedBigon α β) {a : Set S}
    (ha : a ∈ A) (M' : BoundaryEdgeSurface S {a}) : M'.IsPuncturedMonogon 1 := by
  obtain ⟨-, ⟨r, hr, e, he⟩, -⟩ := h
  have hset : closedBall (0 : ℂ) 1 \ ball 0 r =
      discWithHoles (fun _ : Fin 1 => (0 : ℂ)) fun _ => r := by
    rw [discWithHoles, iUnion_const]
  refine ⟨⟨a, rfl⟩, fun _ => 0, fun _ => r, e.trans (Homeomorph.setCongr hset),
    ⟨fun _ => ⟨hr.1, closedBall_subset_ball hr.2⟩, fun i j hij =>
      absurd (Subsingleton.elim i j) hij⟩, fun a' t => ?_⟩
  have hm : M'.param a' t ∈ range (M.param ⟨a, ha⟩) := by
    rw [M.range_param]
    have := param_mem M' a' t
    rwa [a'.2] at this
  obtain ⟨t', ht'⟩ := hm
  rw [← ht']
  exact he ⟨a, ha⟩ t'

end General

/-! ### The standard punctured bigon -/

section Model

/-- The middle points of the two boundary edges of the standard punctured bigon are the points
at the angles `1 / 2` and `5 / 2` of the circle `circle × {0}`. -/
theorem edgeMidpoint_surface : edgeMidpoint surface edgeL = annulusPt (1 / 2) ∧
    edgeMidpoint surface edgeR = annulusPt (5 / 2) :=
  ⟨param_edgeL_half, param_edgeR_half⟩

/-- The arc `alpha` is a corner arc of the standard punctured bigon: the corner arc of the
boundary puncture with the angles in `(1, 2)`. -/
theorem isCornerArc_alpha : IsCornerArc surface alpha := by
  obtain ⟨K, hK, hK0, hKe, hKi, hK1⟩ := exists_slide_alpha
  refine ⟨edgeR, edgeL, annulusPt '' Ioo 1 2, ?_, param_mem_closure_top.1,
    param_mem_closure_top.2, alpha_zero.trans edgeMidpoint_surface.2.symm,
    alpha_one.trans edgeMidpoint_surface.1.symm, fun t => alpha_mem_boundary, K, hK, hK0, hKe,
    hKi, fun t => ?_⟩
  · rw [boundary_eq]
    exact mem_insert _ _
  · rw [union_top]
    exact hK1 t

/-- The reverse of the arc `beta` is a corner arc of the standard punctured bigon: the corner
arc of the boundary puncture with the angles in `(3, 2 π)`. -/
theorem isCornerArc_beta_symm : IsCornerArc surface fun t => beta (σ t) := by
  obtain ⟨K, hK, hK0, hKe, hKi, hK1⟩ := exists_slide_beta_symm
  refine ⟨edgeL, edgeR, annulusPt '' Ioo 3 (2 * π), ?_, param_mem_closure_bottom.1,
    param_mem_closure_bottom.2, ?_, ?_, fun t => beta_symm_mem_boundary, K, hK, hK0, hKe, hKi,
    fun t => ?_⟩
  · rw [boundary_eq]
    exact mem_insert_of_mem _ rfl
  · change beta (σ 0) = _
    rw [symm_zero]
    exact beta_one.trans edgeMidpoint_surface.1.symm
  · change beta (σ 1) = _
    rw [symm_one]
    exact beta_zero.trans edgeMidpoint_surface.2.symm
  · rw [union_bottom]
    exact hK1 t

/-- The standard punctured bigon is a punctured bigon, and the arcs `alpha` and `beta` are the
two edges of a presenting graph of it. -/
theorem isPuncturedBigon_surface : surface.IsPuncturedBigon alpha beta := by
  refine ⟨⟨annulusEdge 0 1, annulusEdge 2 3, annulusEdge_zero_ne_two, rfl⟩,
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, annulusDiscHomeomorph, fun a t => ?_⟩,
    isCornerArc_alpha, isCornerArc_beta_symm, fun s t h => ?_, graphRetraction, fun x => ?_, ?_⟩
  · rcases eq_edgeL_or_edgeR a with rfl | rfl
    · rw [param_edgeL]
      exact norm_annulusDiscHomeomorph_annulusPt _
    · rw [param_edgeR]
      exact norm_annulusDiscHomeomorph_annulusPt _
  · rcases alpha_eq_beta h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Or.inl h1, Or.inl h2⟩
    · exact ⟨Or.inr h1, Or.inr h2⟩
  · rw [range_alpha_union_range_beta]
    exact graphRetraction_mem x
  · rw [range_alpha_union_range_beta]
    exact homotopicRel_graphRetraction

/-- A corner arc of the standard punctured bigon joins the middle points of its two boundary
edges, in one of the two orders. -/
theorem eq_annulusPt_of_isCornerArc {γ : I → Annulus} (h : IsCornerArc surface γ) :
    (γ 0 = annulusPt (5 / 2) ∧ γ 1 = annulusPt (1 / 2)) ∨
      (γ 0 = annulusPt (1 / 2) ∧ γ 1 = annulusPt (5 / 2)) := by
  obtain ⟨a, b, P, hP, hb, ha, h0, h1, -⟩ := h
  rcases corner_cases hP hb ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inl ⟨h0.trans edgeMidpoint_surface.2, h1.trans edgeMidpoint_surface.1⟩
  · exact Or.inr ⟨h0.trans edgeMidpoint_surface.1, h1.trans edgeMidpoint_surface.2⟩

/-- The arc `beta` is not a corner arc of the standard punctured bigon: it runs between the
middle points in the direction of the corner arc `alpha`, but around the other side of the
annulus, and it cannot be moved into the part of the boundary that `alpha` can be moved
into. -/
theorem not_isCornerArc_beta : ¬ IsCornerArc surface beta := by
  have hpi := Real.pi_gt_three
  rintro ⟨a, b, P, hP, hb, ha, h0, h1, -, K, hK, hK0, hKe, -, hK1⟩
  rcases corner_cases hP hb ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [union_top] at hK1
    have := arc_one_mem_Icc (θ₀ := 5 / 2) (θ₁ := 2 * π + 1 / 2) (by linarith) hK hK0 hKe hK1
      (by constructor <;> norm_num)
    linarith [this.2]
  · rw [beta_zero, edgeMidpoint_surface.1] at h0
    exact annulusPt_half_ne h0.symm

/-- The reverse of the corner arc `alpha` is not a corner arc of the standard punctured bigon:
a corner arc has a direction. -/
theorem not_isCornerArc_alpha_symm : ¬ IsCornerArc surface fun t => alpha (σ t) := by
  have hpi := Real.pi_gt_three
  rintro ⟨a, b, P, hP, hb, ha, h0, h1, -, K, hK, hK0, hKe, -, hK1⟩
  rcases corner_cases hP hb ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · change alpha (σ 0) = _ at h0
    rw [symm_zero, alpha_one, edgeMidpoint_surface.2] at h0
    exact annulusPt_half_ne h0
  · rw [union_bottom] at hK1
    have e : ∀ t, alpha (σ t) = arc (1 / 2 + 2 * π) (5 / 2 + 2 * π) t := fun t => by
      rw [arc_add_two_pi]
      exact alpha_symm t
    have := arc_one_mem_Icc (θ₀ := 1 / 2 + 2 * π) (θ₁ := 5 / 2 + 2 * π) (lo := 2)
      (hi := 2 * π + 1) (by linarith) hK (fun t => (hK0 t).trans (e t))
      (fun u => ⟨(hKe u).1.trans (e 0), (hKe u).2.trans (e 1)⟩) hK1
      (by constructor <;> linarith)
    linarith [this.2]

/-- The arc of the boundary circle between the two middle points is not a corner arc: a corner
arc meets the boundary only at its end points. -/
theorem not_isCornerArc_annulusPt :
    ¬ IsCornerArc surface fun t : I => annulusPt (5 / 2 - 2 * t) := by
  rintro ⟨a, b, P, -, -, -, -, -, hprop, -⟩
  rcases hprop ⟨1 / 2, by norm_num, by norm_num⟩ (annulusPt_mem_boundary _) with h | h
  · have := congrArg Subtype.val h
    norm_num at this
  · have := congrArg Subtype.val h
    norm_num at this

/-- The arcs `beta` and `alpha`, in this order, are not the two edges `α`, `β` of the presenting
graph of the standard punctured bigon. -/
theorem not_isPuncturedBigon_beta_alpha : ¬ surface.IsPuncturedBigon beta alpha :=
  fun h => not_isCornerArc_beta h.2.2.1

/-- The arc `alpha` and the reverse of the arc `beta` are not the two edges `α`, `β` of the
presenting graph of the standard punctured bigon: the reverse of `β`, not `β`, has to be a
corner arc. -/
theorem not_isPuncturedBigon_alpha_beta_symm :
    ¬ surface.IsPuncturedBigon alpha fun t => beta (σ t) := by
  intro h
  have e : (fun t => (fun t => beta (σ t)) (σ t)) = beta :=
    funext fun t => congrArg beta (symm_symm t)
  have h1 := h.2.2.2.1
  rw [e] at h1
  exact not_isCornerArc_beta h1

/-- The arc `alpha` taken twice is not a presenting graph of the standard punctured bigon. -/
theorem not_isPuncturedBigon_alpha_alpha : ¬ surface.IsPuncturedBigon alpha alpha :=
  fun h => not_isCornerArc_alpha_symm h.2.2.2.1

/-- The standard punctured bigon has one inner puncture, the boundary circle that carries no
boundary edge, and two boundary punctures. -/
theorem ncard_punctureSets_surface : punctureSets.inner surface = {range annulusTopPt} ∧
    (punctureSets.inner surface).ncard = 1 ∧ (punctureSets.boundary surface).ncard = 2 := by
  refine ⟨inner_eq surface, ?_, ?_⟩
  · rw [inner_eq, ncard_singleton]
  · rw [boundary_eq, ncard_pair image_annulusPt_Ioo_ne.2.2]

/-! ### Other marked surfaces -/

/-- The annulus with one boundary edge, the punctured monogon `m_1`, is not a punctured
bigon. -/
theorem not_isPuncturedBigon_single (M : BoundaryEdgeSurface Annulus {annulusEdge 0 1})
    (α β : I → Annulus) : ¬ M.IsPuncturedBigon α β := fun h => by
  have := ncard_eq_two_of_isPuncturedBigon h
  rw [ncard_singleton] at this
  norm_num at this

/-- The disc is not a punctured bigon, whatever its boundary edges: the bigon, a disc with two
boundary edges, has no puncture in its interior. -/
theorem not_isPuncturedBigon_disc {A : Set (Set (Manifold.ClosedBall 2))}
    (M : BoundaryEdgeSurface (Manifold.ClosedBall 2) A) (α β : I → Manifold.ClosedBall 2) :
    ¬ M.IsPuncturedBigon α β := fun h =>
  not_simplyConnectedSpace_of_isPuncturedBigon h PuncturedMonogonSanity.simplyConnectedSpace_disc

end Model

end Skein.PuncturedBigonSanity
