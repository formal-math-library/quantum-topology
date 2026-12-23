/-
Tests for the standard marked surfaces.
-/
import Canon.Skein.BoundaryEdgeSurface.Standard
import Canon.Skein.BoundaryEdgeSurface.PuncturedMonogon.Sanity
import Canon.Lemmas.Skein.AnnulusStandard
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.TopManifold.Boundary
import Canon.Surface.Basic.Witnesses.Invariants

/-!
# Tests for the standard marked surfaces

* General properties.  The numbers `g` and `n` of a `Σ⁰_{g,n}`, and of a surface `Σ_{g,n}` with
  one boundary edge on each boundary circle, are determined by the marked surface.  The surface
  of a `Σ⁰_{g,n}` has `n + 1` boundary components and one boundary edge; a surface `Σ_{g,n}`
  with one edge on each boundary circle has `n` boundary components and `n` boundary edges, and
  none if `n = 0`.  A marked surface is a `Σ⁰_{g,0}` exactly when it is a surface `Σ_{g,1}` with
  one edge on its boundary circle, and these are the only marked surfaces of both kinds.  Both
  properties are carried along homeomorphisms that carry boundary edges to boundary edges.
* The `n`-th punctured monogon is a `Σ⁰_{0,n}`.
* Examples: the closed disc with one boundary edge is a `Σ⁰_{0,0}`; the closed annulus with one
  boundary edge is a `Σ⁰_{0,1}`; the closed annulus with one boundary edge on each of its two
  boundary circles is a surface `Σ_{0,2}` with one edge on each boundary circle; for every `g`
  a closed surface of genus `g` without boundary edges is a surface `Σ_{g,0}`.
* Non-examples: the annulus with one boundary edge, with two boundary edges on one boundary
  circle, or with two edges on one circle and one on the other, is not a surface with one edge
  on each boundary circle; the annulus with two boundary edges and the bigon are not a
  `Σ⁰_{g,n}`; the disc is a `Σ⁰_{g,n}` only for `g = n = 0`.
-/

namespace Skein.StandardSurfaceSanity

open Metric Set Surface
open scoped Manifold ContDiff

section General

open BoundaryEdgeSurface BoundaryEdgeSurfaceSanity

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {A : Set (Set S)}
  {M : BoundaryEdgeSurface S A} {g g' n n' : ℕ}

/-! ### The numbers `g` and `n` -/

/-- Property.  A marked surface is a `Σ⁰_{g,n}` for at most one pair `(g, n)`. -/
theorem isSigmaZero_unique (h : M.IsSigmaZero g n) (h' : M.IsSigmaZero g' n') :
    g = g' ∧ n = n' :=
  ⟨h.1.genus_unique h'.1, Nat.succ_injective (h.1.boundaryCount_unique h'.1)⟩

/-- Property.  A marked surface is a surface `Σ_{g,n}` with one boundary edge on each boundary
circle for at most one pair `(g, n)`. -/
theorem isSigma_unique (h : M.IsSigma g n) (h' : M.IsSigma g' n') : g = g' ∧ n = n' :=
  ⟨h.1.genus_unique h'.1, h.1.boundaryCount_unique h'.1⟩

/-- Value.  The boundary of the surface of a `Σ⁰_{g,n}` has `n + 1` components. -/
theorem card_connectedComponents_boundary_of_isSigmaZero (h : M.IsSigmaZero g n) :
    Nat.card (ConnectedComponents ((𝓡∂ 2).boundary S)) = n + 1 :=
  h.1.card_connectedComponents_boundary (𝓡∂ 2) finrank_euclideanSpace_fin

/-- Value.  The boundary of a surface `Σ_{g,n}` with one boundary edge on each boundary circle
has `n` components. -/
theorem card_connectedComponents_boundary_of_isSigma (h : M.IsSigma g n) :
    Nat.card (ConnectedComponents ((𝓡∂ 2).boundary S)) = n :=
  h.1.card_connectedComponents_boundary (𝓡∂ 2) finrank_euclideanSpace_fin

/-- Value.  A `Σ⁰_{g,n}` has exactly one boundary edge. -/
theorem ncard_eq_one_of_isSigmaZero (h : M.IsSigmaZero g n) : A.ncard = 1 := by
  obtain ⟨a, rfl⟩ := h.2
  exact ncard_singleton a

/-- A boundary edge lies in the component of the boundary through any of its points. -/
theorem edge_subset_connectedComponentIn (M : BoundaryEdgeSurface S A) {a : Set S} (ha : a ∈ A)
    {x : S} (hx : x ∈ a) : a ⊆ connectedComponentIn ((𝓡∂ 2).boundary S) x :=
  (isConnected_edge M ha).isPreconnected.subset_connectedComponentIn hx
    (edge_subset_boundary M ha)

/-- Value.  A surface `Σ_{g,n}` with one boundary edge on each boundary circle has exactly `n`
boundary edges: sending an edge to the component of the boundary that contains it is a bijection
from the edges to the components. -/
theorem ncard_eq_of_isSigma (h : M.IsSigma g n) : A.ncard = n := by
  have hcard := card_connectedComponents_boundary_of_isSigma h
  rw [← hcard, ← Nat.card_coe_set_eq]
  refine Nat.card_eq_of_bijective (fun a : A => (ConnectedComponents.mk
    (⟨M.param a 0, param_mem_boundary M a 0⟩ : ↥((𝓡∂ 2).boundary S)))) ⟨fun a b hab => ?_, fun c => ?_⟩
  · have hb : M.param b 0 ∈ connectedComponentIn ((𝓡∂ 2).boundary S) (M.param a 0) := by
      rw [connectedComponentIn_eq_image (param_mem_boundary M a 0)]
      exact ⟨⟨M.param b 0, param_mem_boundary M b 0⟩,
        ConnectedComponents.coe_eq_coe'.1 hab.symm, rfl⟩
    have h1 : a.1 ⊆ connectedComponentIn ((𝓡∂ 2).boundary S) (M.param a 0) :=
      edge_subset_connectedComponentIn M a.2 (param_mem M a 0)
    have h2 : b.1 ⊆ connectedComponentIn ((𝓡∂ 2).boundary S) (M.param a 0) := by
      rw [connectedComponentIn_eq hb]
      exact edge_subset_connectedComponentIn M b.2 (param_mem M b 0)
    exact Subtype.ext ((h.2 _ (param_mem_boundary M a 0)).unique ⟨a.2, h1⟩ ⟨b.2, h2⟩)
  · obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨a, ⟨ha, hsub⟩, -⟩ := h.2 x hx
    refine ⟨⟨a, ha⟩, ConnectedComponents.coe_eq_coe'.2 ?_⟩
    have hm := hsub (param_mem M ⟨a, ha⟩ 0)
    rw [connectedComponentIn_eq_image hx] at hm
    obtain ⟨y, hy, hyx⟩ := hm
    have hy' : y = ⟨M.param ⟨a, ha⟩ 0, param_mem_boundary M ⟨a, ha⟩ 0⟩ := Subtype.ext hyx
    rwa [hy'] at hy

/-- Value.  A closed surface `Σ_{g,0}` has no boundary edge. -/
theorem eq_empty_of_isSigma_zero (h : M.IsSigma g 0) : A = ∅ :=
  (ncard_eq_zero M.finite).1 (ncard_eq_of_isSigma h)

/-! ### One boundary circle -/

/-- A set with exactly one component is the component of each of its points. -/
theorem connectedComponentIn_eq_of_card_eq_one {X : Type*} [TopologicalSpace X] {F : Set X}
    (h : Nat.card (ConnectedComponents F) = 1) {x : X} (hx : x ∈ F) :
    connectedComponentIn F x = F := by
  obtain ⟨hsub, -⟩ := Nat.card_eq_one_iff_unique.1 h
  refine Subset.antisymm (connectedComponentIn_subset F x) fun y hy => ?_
  rw [connectedComponentIn_eq_image hx]
  exact ⟨⟨y, hy⟩, ConnectedComponents.coe_eq_coe'.1 (Subsingleton.elim _ _), rfl⟩

/-- Property.  A marked surface is a `Σ⁰_{g,0}` exactly when it is a surface `Σ_{g,1}` with one
boundary edge on its boundary circle. -/
theorem isSigmaZero_zero_iff_isSigma_one : M.IsSigmaZero g 0 ↔ M.IsSigma g 1 := by
  constructor
  · rintro ⟨hT, a, rfl⟩
    have hcard : Nat.card (ConnectedComponents ((𝓡∂ 2).boundary S)) = 1 :=
      hT.card_connectedComponents_boundary (𝓡∂ 2) finrank_euclideanSpace_fin
    refine ⟨hT, fun x hx => ?_⟩
    rw [connectedComponentIn_eq_of_card_eq_one hcard hx]
    exact ⟨a, ⟨rfl, edge_subset_boundary M rfl⟩, fun b hb => hb.1⟩
  · rintro ⟨hT, h⟩
    have hcard : Nat.card (ConnectedComponents ((𝓡∂ 2).boundary S)) = 1 :=
      hT.card_connectedComponents_boundary (𝓡∂ 2) finrank_euclideanSpace_fin
    obtain ⟨⟨x, hx⟩⟩ :=
      ConnectedComponents.nonempty_iff_nonempty.1 (Nat.card_eq_one_iff_unique.1 hcard).2
    obtain ⟨a, ⟨ha, -⟩, huniq⟩ := h x hx
    refine ⟨hT, a, eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb => huniq b ⟨hb, ?_⟩⟩⟩
    rw [connectedComponentIn_eq_of_card_eq_one hcard hx]
    exact edge_subset_boundary M hb

/-- Property.  A marked surface that is a `Σ⁰_{g,n}` and also a surface `Σ_{g',n'}` with one
boundary edge on each boundary circle has `g = g'`, `n = 0` and `n' = 1`. -/
theorem eq_of_isSigmaZero_of_isSigma (h : M.IsSigmaZero g n) (h' : M.IsSigma g' n') :
    g = g' ∧ n = 0 ∧ n' = 1 := by
  have hn : n + 1 = n' := h.1.boundaryCount_unique h'.1
  have hc := ncard_eq_of_isSigma h'
  rw [ncard_eq_one_of_isSigmaZero h] at hc
  exact ⟨h.1.genus_unique h'.1, by omega, hc.symm⟩

/-! ### Homeomorphisms -/

variable {S' : Type*} [TopologicalSpace S'] [T2Space S'] [CompactSpace S']
  [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) ∞ S'] {A' : Set (Set S')}

/-- Property.  A homeomorphism of surfaces that carries the boundary edges of one marked surface
onto the boundary edges of another carries a `Σ⁰_{g,n}` to a `Σ⁰_{g,n}`. -/
theorem isSigmaZero_of_homeomorph (M : BoundaryEdgeSurface S A) (M' : BoundaryEdgeSurface S' A')
    (e : S ≃ₜ S') (hA : A' = (fun a => e '' a) '' A) (h : M.IsSigmaZero g n) :
    M'.IsSigmaZero g n := by
  obtain ⟨hT, a, rfl⟩ := h
  exact ⟨hT.of_homeomorph e, e '' a, by rw [hA, image_singleton]⟩

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S'] [CompactSpace S']
  [IsManifold (𝓡∂ 2) ∞ S'] in
/-- A homeomorphism of surfaces carries the boundary onto the boundary. -/
theorem image_boundary (e : S ≃ₜ S') : e '' (𝓡∂ 2).boundary S = (𝓡∂ 2).boundary S' := by
  rw [← TopManifold.boundary_eq_modelBoundary, ← TopManifold.boundary_eq_modelBoundary]
  exact TopManifold.image_boundary e

/-- Property.  A homeomorphism of surfaces that carries the boundary edges of one marked surface
onto the boundary edges of another carries a surface `Σ_{g,n}` with one boundary edge on each
boundary circle to such a surface. -/
theorem isSigma_of_homeomorph (M : BoundaryEdgeSurface S A) (M' : BoundaryEdgeSurface S' A')
    (e : S ≃ₜ S') (hA : A' = (fun a => e '' a) '' A) (h : M.IsSigma g n) : M'.IsSigma g n := by
  obtain ⟨hT, h⟩ := h
  refine ⟨hT.of_homeomorph e, fun x' hx' => ?_⟩
  have hx : e.symm x' ∈ (𝓡∂ 2).boundary S := by
    rw [← image_boundary e] at hx'
    obtain ⟨x, hx, rfl⟩ := hx'
    rwa [e.symm_apply_apply]
  have hcomp : e '' connectedComponentIn ((𝓡∂ 2).boundary S) (e.symm x') =
      connectedComponentIn ((𝓡∂ 2).boundary S') x' := by
    rw [e.image_connectedComponentIn hx, image_boundary e, e.apply_symm_apply]
  obtain ⟨a, ⟨ha, hsub⟩, huniq⟩ := h (e.symm x') hx
  refine ⟨e '' a, ⟨hA ▸ mem_image_of_mem _ ha, hcomp ▸ image_mono hsub⟩, ?_⟩
  rintro b' ⟨hb', hsub'⟩
  rw [hA] at hb'
  obtain ⟨b, hb, rfl⟩ := hb'
  rw [← hcomp] at hsub'
  rw [huniq b ⟨hb, (image_subset_image_iff e.injective).1 hsub'⟩]

/-! ### Punctured monogons -/

/-- Property.  The `n`-th punctured monogon is a `Σ⁰_{0,n}`. -/
theorem isSigmaZero_of_isPuncturedMonogon (h : M.IsPuncturedMonogon n) : M.IsSigmaZero 0 n :=
  ⟨PuncturedMonogonSanity.isOfType_of_isPuncturedMonogon h, h.1⟩

end General

section Disc

open Manifold MarkedDisc BoundaryEdgeSurface BoundaryEdgeSurfaceSanity PuncturedMonogonSanity

/-! ### The closed disc -/

/-- Every marked surface on the closed disc with exactly one boundary edge is a `Σ⁰_{0,0}`. -/
theorem isSigmaZero_disc {a : Set (ClosedBall 2)} (M : BoundaryEdgeSurface (ClosedBall 2) {a}) :
    M.IsSigmaZero 0 0 :=
  isSigmaZero_of_isPuncturedMonogon (isPuncturedMonogon_zero_disc M)

/-- Example.  The closed disc with the arc `edge 0 1` of its boundary circle as its only
boundary edge is a `Σ⁰_{0,0}`, and it is a surface `Σ_{0,1}` with one boundary edge on its
boundary circle. -/
theorem exists_isSigmaZero_disc :
    ∃ M : BoundaryEdgeSurface (ClosedBall 2) {edge 0 1}, M.IsSigmaZero 0 0 ∧ M.IsSigma 0 1 := by
  obtain ⟨M, -⟩ := exists_of_forall_edge (A := {edge 0 1}) (finite_singleton _)
    (fun a ha => ⟨0, 1, zero_lt_one, ha⟩) (pairwiseDisjoint_singleton _ _)
  exact ⟨M, isSigmaZero_disc M, isSigmaZero_zero_iff_isSigma_one.1 (isSigmaZero_disc M)⟩

/-- Non-example.  Whatever its boundary edges, the closed disc is a `Σ⁰_{g,n}` only for
`g = 0` and `n = 0`. -/
theorem eq_zero_of_isSigmaZero_disc {A : Set (Set (ClosedBall 2))}
    (M : BoundaryEdgeSurface (ClosedBall 2) A) {g n : ℕ} (h : M.IsSigmaZero g n) :
    g = 0 ∧ n = 0 := by
  have hD : IsOfType (ClosedBall 2) 0 1 0 := isOfType_closedBall_euclidean
  exact ⟨h.1.genus_unique hD, Nat.succ_injective (h.1.boundaryCount_unique hD)⟩

/-- Non-example.  The bigon, the closed disc with two boundary edges, is not a `Σ⁰_{g,n}`, and
it is not a surface with one boundary edge on each boundary circle: its boundary circle carries
two edges. -/
theorem not_isSigma_bigon (M : BoundaryEdgeSurface (ClosedBall 2) {discEdge 0, discEdge 1})
    (g n : ℕ) : ¬ M.IsSigmaZero g n ∧ ¬ M.IsSigma g n := by
  have hpair : ({discEdge 0, discEdge 1} : Set (Set (ClosedBall 2))).ncard = 2 :=
    ncard_pair (injective_discEdge.ne (by decide))
  have hD : IsOfType (ClosedBall 2) 0 1 0 := isOfType_closedBall_euclidean
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := ncard_eq_one_of_isSigmaZero h
    omega
  · have h1 := ncard_eq_of_isSigma h
    have h2 : n = 1 := h.1.boundaryCount_unique hD
    omega

end Disc

section Annulus

open Surface.CutExamples BoundaryEdgeSurface BoundaryEdgeSurfaceSanity

/-! ### The closed annulus -/

/-- Example.  Every marked surface on the closed annulus whose only boundary edge is the arc
`annulusEdge 0 1` of one boundary circle is a `Σ⁰_{0,1}`. -/
theorem isSigmaZero_annulus (M : BoundaryEdgeSurface Annulus {annulusEdge 0 1}) :
    M.IsSigmaZero 0 1 :=
  ⟨isOfType_closedAnnulus, _, rfl⟩

/-- Example.  There is such a marked surface on the closed annulus. -/
theorem exists_isSigmaZero_annulus :
    ∃ M : BoundaryEdgeSurface Annulus {annulusEdge 0 1}, M.IsSigmaZero 0 1 := by
  obtain ⟨M⟩ := nonempty_boundaryEdgeSurface_annulusEdge (t₀ := 0) (t₁ := 1) zero_lt_one
    (by norm_num)
  exact ⟨M, isSigmaZero_annulus M⟩

/-- Value.  The closed annulus with one boundary edge is a `Σ⁰_{g,n}` exactly for `g = 0` and
`n = 1`. -/
theorem isSigmaZero_annulus_iff (M : BoundaryEdgeSurface Annulus {annulusEdge 0 1}) (g n : ℕ) :
    M.IsSigmaZero g n ↔ g = 0 ∧ n = 1 :=
  ⟨fun h => isSigmaZero_unique h (isSigmaZero_annulus M), fun h => by
    rw [h.1, h.2]
    exact isSigmaZero_annulus M⟩

/-- Example.  Every marked surface on the closed annulus with the arc `annulusEdge 0 1` of one
boundary circle and the arc `annulusTopEdge 0 1` of the other as its boundary edges is a surface
`Σ_{0,2}` with one boundary edge on each boundary circle. -/
theorem isSigma_annulus_both
    (M : BoundaryEdgeSurface Annulus {annulusEdge 0 1, annulusTopEdge 0 1}) : M.IsSigma 0 2 := by
  refine ⟨isOfType_closedAnnulus, fun x hx => ?_⟩
  rw [boundary_annulus_eq] at hx
  rcases hx with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · refine ⟨annulusEdge 0 1, ⟨Or.inl rfl, annulusEdge_subset_connectedComponentIn 0 1 u⟩, ?_⟩
    rintro b ⟨rfl | rfl, hb⟩
    · rfl
    · exact absurd hb (not_annulusTopEdge_subset_connectedComponentIn zero_le_one u)
  · refine ⟨annulusTopEdge 0 1,
      ⟨Or.inr rfl, annulusTopEdge_subset_connectedComponentIn 0 1 u⟩, ?_⟩
    rintro b ⟨rfl | rfl, hb⟩
    · exact absurd hb (not_annulusEdge_subset_connectedComponentIn zero_le_one u)
    · rfl

/-- Example.  There is such a marked surface on the closed annulus. -/
theorem exists_isSigma_annulus :
    ∃ M : BoundaryEdgeSurface Annulus {annulusEdge 0 1, annulusTopEdge 0 1}, M.IsSigma 0 2 := by
  obtain ⟨M⟩ := nonempty_boundaryEdgeSurface_annulus_both
  exact ⟨M, isSigma_annulus_both M⟩

/-- Value.  The closed annulus with one boundary edge on each boundary circle is a surface
`Σ_{g,n}` with one edge on each boundary circle exactly for `g = 0` and `n = 2`, and it is not
a `Σ⁰_{g,n}`. -/
theorem isSigma_annulus_both_iff
    (M : BoundaryEdgeSurface Annulus {annulusEdge 0 1, annulusTopEdge 0 1}) (g n : ℕ) :
    (M.IsSigma g n ↔ g = 0 ∧ n = 2) ∧ ¬ M.IsSigmaZero g n := by
  refine ⟨⟨fun h => isSigma_unique h (isSigma_annulus_both M), fun h => by
    rw [h.1, h.2]
    exact isSigma_annulus_both M⟩, fun h => ?_⟩
  have h1 := (eq_of_isSigmaZero_of_isSigma h (isSigma_annulus_both M)).2.2
  omega

/-- Non-example.  The closed annulus with one boundary edge is not a surface with one boundary
edge on each boundary circle: the other boundary circle carries no edge. -/
theorem not_isSigma_annulus_one (M : BoundaryEdgeSurface Annulus {annulusEdge 0 1}) (g n : ℕ) :
    ¬ M.IsSigma g n := by
  rintro ⟨-, h⟩
  obtain ⟨a, ⟨rfl, ha⟩, -⟩ := h (annulusTopPt 0) (annulusTopPt_mem_boundary 0)
  exact not_annulusEdge_subset_connectedComponentIn zero_le_one 0 ha

/-- Non-example.  The closed annulus with two boundary edges on one boundary circle is not a
surface with one boundary edge on each boundary circle. -/
theorem not_isSigma_annulus_pair
    (M : BoundaryEdgeSurface Annulus {annulusEdge 0 1, annulusEdge 2 3}) (g n : ℕ) :
    ¬ M.IsSigma g n := by
  rintro ⟨-, h⟩
  exact annulusEdge_zero_ne_two ((h (annulusPt 0) (annulusPt_mem_boundary 0)).unique
    ⟨Or.inl rfl, annulusEdge_subset_connectedComponentIn 0 1 0⟩
    ⟨Or.inr rfl, annulusEdge_subset_connectedComponentIn 2 3 0⟩)

/-- Non-example.  The closed annulus with two boundary edges on one boundary circle is not a
`Σ⁰_{g,n}`. -/
theorem not_isSigmaZero_annulus_pair
    (M : BoundaryEdgeSurface Annulus {annulusEdge 0 1, annulusEdge 2 3}) (g n : ℕ) :
    ¬ M.IsSigmaZero g n := by
  rintro ⟨-, a, ha⟩
  have h1 : annulusEdge 0 1 ∈ ({a} : Set (Set Annulus)) := ha ▸ Or.inl rfl
  have h2 : annulusEdge 2 3 ∈ ({a} : Set (Set Annulus)) := ha ▸ Or.inr rfl
  exact annulusEdge_zero_ne_two (h1.trans h2.symm)

/-- Non-example.  The closed annulus with two boundary edges on one boundary circle and one
boundary edge on the other is not a surface with one boundary edge on each boundary circle. -/
theorem not_isSigma_annulus_three
    (M : BoundaryEdgeSurface Annulus {annulusEdge 0 1, annulusEdge 2 3, annulusTopEdge 0 1})
    (g n : ℕ) : ¬ M.IsSigma g n := by
  rintro ⟨-, h⟩
  exact annulusEdge_zero_ne_two ((h (annulusPt 0) (annulusPt_mem_boundary 0)).unique
    ⟨Or.inl rfl, annulusEdge_subset_connectedComponentIn 0 1 0⟩
    ⟨Or.inr (Or.inl rfl), annulusEdge_subset_connectedComponentIn 2 3 0⟩)

end Annulus

section Closed

open BordismB

/-! ### Closed surfaces -/

/-- Example.  For every `g` there is a closed oriented surface of genus `g` which, without
boundary edges, is a surface `Σ_{g,0}`. -/
theorem exists_isSigma_closed (g : ℕ) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S)
      (M : BoundaryEdgeSurface S ∅), M.IsSigma g 0 := by
  have hA : IsOfType (standard g) g 0 0 :=
    isOfType_of_homeomorph_standard (Homeomorph.refl (standard g))
  obtain ⟨N, W, ⟨e⟩⟩ := hA.exists_bordism
  have hW : IsOfType W.carrier g 0 0 := hA.of_homeomorph e.symm
  refine ⟨W.carrier, W.topologicalSpace, W.t2Space, W.compactSpace, W.chartedSpace,
    W.isManifold, ⟨W.orientation, finite_empty, fun a => (notMem_empty _ a.2).elim,
      fun a => (notMem_empty _ a.2).elim, fun a => (notMem_empty _ a.2).elim,
      pairwiseDisjoint_empty⟩, hW, fun x hx => ?_⟩
  have h0 : (𝓡∂ 2).boundary W.carrier = ∅ :=
    (hW.boundary_eq_empty_iff (𝓡∂ 2) finrank_euclideanSpace_fin).2 rfl
  rw [h0] at hx
  exact hx.elim

end Closed

end Skein.StandardSurfaceSanity
