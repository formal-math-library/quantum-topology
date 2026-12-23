/-
A manifold collapsing onto a subpolyhedron is its regular neighbourhood.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Realised
import Canon.Topology.PiecewiseLinear.Shadow.Embedding
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.CollapseNhd
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Uniqueness

/-!
# Regular neighbourhoods by collapses

An oriented manifold which collapses onto a subpolyhedron of its interior is carried, preserving
the orientation and fixing the subpolyhedron, onto the derived neighbourhood of the latter in any
triangulation in which it is a full subcomplex.

## Main results

* `HandleCalculus.exists_bijOn_derivedNhd_of_collapses`: the neighbourhood.
* `HandleCalculus.disjoint_plBoundary_of_flat`: flat polyhedra lie in the interior.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Topology

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {m : ℕ}

/-- **A manifold collapsing onto an interior subpolyhedron is its regular neighbourhood.**  It is
carried onto the derived neighbourhood by a bijection of sign one fixing the subpolyhedron. -/
theorem exists_bijOn_derivedNhd_of_collapses {W T : SimplicialComplex ℝ E}
    (hW : W.IsCombinatorialManifoldWithBoundary (m + 2)) (ω : W.Orientation (m + 2))
    {X : Set E} (hint : Disjoint X (plBoundary (m + 2) W.space))
    (hcol : PolyhedronCollapses W.space X) (hT : T.faces.Finite) (hTs : T.space = W.space)
    (hX : fullSet T X = X) {c : Finset E → E} (hc : IsCentreMap T c) :
    ∃ g : E → E, IsPiecewiseAffineBijOn g W.space (derivedNhd T c X) ∧
      EqOn g id X ∧ HasSign ω ω g W.space 1 := by
  obtain ⟨D, e, f, hD, hDs, hDX, he, hf, hfX, hev⟩ := exists_bijOn_near_collapsed hW hint hcol
  have hWc : ∀ s ∈ W.faces, s.card ≤ m + 1 + 2 := fun s hs ↦
    card_le_of_isCombinatorialManifoldWithBoundary (m := m + 1) hW hs
  have hNW : derivedNhd D e X ⊆ W.space := hDs ▸ derivedNhd_subset_space he
  have hfs : HasSign ω ω f W.space 1 :=
    hasSign_one_of_eventuallyEq (m := m + 1) hW ω hNW hf hev
  obtain ⟨h, hh, hhN, hhX, hhs⟩ :=
    exists_bijOn_derivedNhd_of_full ω hW.1 hWc hDs hTs hD hT hDX hX he hc
  rw [hDs] at hh hhs
  obtain ⟨Q, hQ, hQs⟩ := isCompactPolyhedron_derivedNhd (c := e) (V := X) hD
  have hcomp := HasSign.comp_bijOn (m := m + 1) hW.1 hW.1 hWc hWc hW.1 hQ subset_rfl
    (hQs ▸ hNW) (hQs ▸ hf) (hQs ▸ hh.1.mono hNW) hfs (hhs.mono (hQs ▸ hNW))
  rw [one_mul] at hcomp
  refine ⟨h ∘ f, IsPiecewiseAffineBijOn.comp ⟨hh.1.mono hNW, hhN ▸
    (hh.bijOn.injOn.mono hNW).bijOn_image⟩ hf, fun x hx ↦ ?_, hcomp⟩
  simp only [Function.comp_apply, hfX hx, id_eq, hhX hx]

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- A flat simple subpolyhedron avoids the boundary. -/
theorem disjoint_plBoundary_of_flat {X M : Set E} (hX : IsFlatSimpleSubpolyhedron X M) :
    Disjoint X (plBoundary 4 M) := by
  rw [disjoint_left]
  rintro x hx ⟨-, U, f, hf, hxU, h0⟩
  obtain ⟨g, -, -, ⟨hinj, T, hT, hmap⟩, hg0, hgM, -, -⟩ := hX.2 x hx
  have hgc : ContinuousOn g (Icc (-1) 1) :=
    hT ▸ (TetrahedralGluing.isPiecewiseAffineOn_of_isPLMap hmap fun _ ↦ rfl).1
  let O : Set (Fin 4 → ℝ) := Metric.ball 0 1
  have hOI : O ⊆ Icc (-1) 1 := fun p hp ↦ by
    have hp' := fun i ↦ abs_le.1 ((norm_le_pi_norm p i).trans (mem_ball_zero_iff.1 hp).le)
    exact ⟨fun i ↦ (hp' i).1, fun i ↦ (hp' i).2⟩
  obtain ⟨V, hV, hVeq⟩ := continuousOn_iff'.1 (hgc.mono hOI) U hf.isOpen
  have h0O : (0 : Fin 4 → ℝ) ∈ O := Metric.mem_ball_self one_pos
  have h0V : (0 : Fin 4 → ℝ) ∈ V :=
    (hVeq.subset (⟨by rwa [mem_preimage, hg0], h0O⟩ : (0 : Fin 4 → ℝ) ∈ g ⁻¹' U ∩ O)).1
  have h := (hf.openEmbedded (hV.inter Metric.isOpen_ball) (h := g)
    (hgc.mono (inter_subset_right.trans hOI)) (hinj.mono (inter_subset_right.trans hOI))
    (fun p hp ↦ ⟨hgM (mem_image_of_mem g (hOI hp.2)), (hVeq.superset hp).1⟩)
    (z := 0) ⟨h0V, h0O⟩).1
  rw [hg0, h0] at h
  exact lt_irrefl 0 h

end HandleCalculus
