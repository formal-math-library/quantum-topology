/-
A surface whose boundary has two components, one of them without marked point.
-/
import Canon.Lemmas.SurfaceDiagram.PuncturedPlane
import Canon.Lemmas.SurfaceDiagram.Parabolas

/-!
# The half-plane without a boundary point

Removing the boundary point `(0, 3)` from the closed half-plane gives a surface whose boundary
has two components, the open half-lines below and above the gap.  With the single marked point
`(0, 5)`, the upper component is marked and the lower one is not: a parabola arc with both ends
above the gap is a link diagram on this marked surface, and no link diagram reaches the boundary
below the gap.

## Main definitions and results

* `Skein.SurfaceDiagram.isEndAt_preimage_val`: the end of an arc of a surface is the end of an
  arc of each open subset.
* `Skein.SurfaceDiagram.SplitBoundary.surface`, `marked`: the surface and its marked point.
* `Skein.SurfaceDiagram.SplitBoundary.mem_connectedComponentIn_boundary_iff`: the two boundary
  components.
* `Skein.SurfaceDiagram.SplitBoundary.highArc`: the diagram of an arc that ends above the gap.
* `Skein.SurfaceDiagram.SplitBoundary.three_lt_of_mem_carrier`: every diagram meets the boundary
  above the gap only.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.SurfaceDiagram

section OpenSubset

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The end of an arc of a surface is the end of an arc of each open subset of the surface that
contains the point. -/
theorem isEndAt_preimage_val {U : TopologicalSpace.Opens F} {K : Set F} {p : U}
    (h : IsEndAt K p.1) : IsEndAt (Subtype.val ⁻¹' K : Set U) p := by
  obtain ⟨e, he, hp, hp0, hK⟩ := isEndAt_iff.1 h
  refine isEndAt_iff.2 ⟨e.subtypeRestr ⟨p⟩, he.subtypeRestr ⟨p⟩, ?_, hp0, fun q hq => ?_⟩
  · rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact hp
  · rw [OpenPartialHomeomorph.subtypeRestr_source] at hq
    exact hK q.1 hq

end OpenSubset

namespace SplitBoundary

/-- The boundary point `(0, 3)` of the half-plane, which is removed. -/
def gap : EuclideanHalfSpace 2 :=
  Parabolas.pt 0 3 le_rfl

/-- The half-plane without its boundary point `(0, 3)`, an open subset of the half-plane and so
a surface with boundary. -/
def surface : TopologicalSpace.Opens (EuclideanHalfSpace 2) :=
  ⟨{z | z ≠ gap}, haveI := PuncturedPlane.t2Space_halfSpace; isOpen_ne⟩

/-- A point of the half-plane lies in the surface when it is not the removed point. -/
theorem mem_surface_iff {z : EuclideanHalfSpace 2} : z ∈ surface ↔ z ≠ gap :=
  Iff.rfl

/-- The marked points of the surface: the single boundary point `(0, 5)`. -/
def marked : Set surface :=
  Subtype.val ⁻¹' Parabolas.B₀

/-- The boundary points of the surface are its points on the line `x₀ = 0`. -/
theorem isBoundaryPoint_iff (p : surface) : (𝓡∂ 2).IsBoundaryPoint p ↔ p.1.1 0 = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val, isBoundaryPoint_halfSpace_iff]

/-- The second coordinate of a boundary point of the surface is not `3`. -/
theorem ne_three_of_isBoundaryPoint {p : surface} (hp : (𝓡∂ 2).IsBoundaryPoint p) :
    p.1.1 1 ≠ 3 := fun h =>
  p.2 (Parabolas.eq_pt p.1 le_rfl ((isBoundaryPoint_iff p).1 hp) h)

/-- The boundary point of the surface at height `3 + σ * exp t`, where `σ ≠ 0`. -/
def ray (σ : ℝ) (hσ : σ ≠ 0) (t : ℝ) : surface :=
  ⟨Parabolas.pt 0 (3 + σ * Real.exp t) le_rfl, fun h => by
    have h1 : 3 + σ * Real.exp t = 3 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 1) h
    have h2 : σ * Real.exp t = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact hσ h3
    · exact (Real.exp_pos t).ne' h3⟩

/-- The boundary points on one side of the gap move continuously. -/
theorem continuous_ray (σ : ℝ) (hσ : σ ≠ 0) : Continuous (ray σ hσ) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  fun_prop

/-- Each boundary point of the surface is on one of the two rays from the gap. -/
theorem exists_ray_eq {p : surface} (hp : (𝓡∂ 2).IsBoundaryPoint p) {σ : ℝ} (hσ : σ ≠ 0)
    (h : 0 < σ * (p.1.1 1 - 3)) : ∃ t, ray σ hσ t = p := by
  have hpos : 0 < (p.1.1 1 - 3) / σ := by
    have h1 : (p.1.1 1 - 3) / σ = σ * (p.1.1 1 - 3) / σ ^ 2 := by
      field_simp
    rw [h1]
    exact div_pos h (by positivity)
  refine ⟨Real.log ((p.1.1 1 - 3) / σ), Subtype.ext ?_⟩
  refine (Parabolas.eq_pt p.1 le_rfl ((isBoundaryPoint_iff p).1 hp) ?_).symm
  rw [Real.exp_log hpos]
  field_simp
  ring

/-- The boundary of the surface has two components: two boundary points lie in one component
exactly when they are on the same side of the gap. -/
theorem mem_connectedComponentIn_boundary_iff {p q : surface} (hp : (𝓡∂ 2).IsBoundaryPoint p)
    (hq : (𝓡∂ 2).IsBoundaryPoint q) :
    q ∈ connectedComponentIn ((𝓡∂ 2).boundary surface) p ↔ (p.1.1 1 < 3 ↔ q.1.1 1 < 3) := by
  constructor
  · intro h
    have hcont : Continuous fun x : surface => x.1.1 1 := by fun_prop
    have hpre : IsPreconnected ((fun x : surface => x.1.1 1) ''
        connectedComponentIn ((𝓡∂ 2).boundary surface) p) :=
      isPreconnected_connectedComponentIn.image _ hcont.continuousOn
    have hpC : p ∈ connectedComponentIn ((𝓡∂ 2).boundary surface) p :=
      mem_connectedComponentIn hp
    have key : ∀ a b : surface, a ∈ connectedComponentIn ((𝓡∂ 2).boundary surface) p →
        b ∈ connectedComponentIn ((𝓡∂ 2).boundary surface) p → a.1.1 1 < 3 → b.1.1 1 < 3 := by
      intro a b ha hb ha3
      by_contra hb3
      obtain ⟨x, hx, hx3⟩ := hpre.Icc_subset ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        (show (3 : ℝ) ∈ Icc (a.1.1 1) (b.1.1 1) from ⟨ha3.le, not_lt.1 hb3⟩)
      have hxb : x ∈ (𝓡∂ 2).boundary surface := connectedComponentIn_subset _ _ hx
      exact ne_three_of_isBoundaryPoint hxb hx3
    exact ⟨key p q hpC h, key q p h hpC⟩
  · intro h
    have hp3 := ne_three_of_isBoundaryPoint hp
    have hq3 := ne_three_of_isBoundaryPoint hq
    have key : ∀ (σ : ℝ) (hσ : σ ≠ 0), 0 < σ * (p.1.1 1 - 3) → 0 < σ * (q.1.1 1 - 3) →
        q ∈ connectedComponentIn ((𝓡∂ 2).boundary surface) p := by
      intro σ hσ hpσ hqσ
      obtain ⟨s, hs⟩ := exists_ray_eq hp hσ hpσ
      obtain ⟨t, ht⟩ := exists_ray_eq hq hσ hqσ
      refine (isPreconnected_range (continuous_ray σ hσ)).subset_connectedComponentIn
        ⟨s, hs⟩ ?_ ⟨t, ht⟩
      rintro x ⟨u, rfl⟩
      exact (isBoundaryPoint_iff _).2 rfl
    rcases lt_or_gt_of_ne hp3 with hlt | hgt
    · have hq' := h.1 hlt
      exact key (-1) (by norm_num) (by linarith) (by linarith)
    · have hq' : 3 < q.1.1 1 :=
        lt_of_le_of_ne (not_lt.1 fun hc => absurd (h.2 hc) (not_lt.2 hgt.le)) (Ne.symm hq3)
      exact key 1 one_ne_zero (by linarith) (by linarith)

/-- The marked point `(0, 5)` of the surface. -/
def b : surface :=
  ⟨Parabolas.b₀, fun h => by
    have h1 : (5 : ℝ) = 3 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 1) h
    norm_num at h1⟩

/-- The marked point is the only marked point. -/
theorem mem_marked_iff {x : surface} : x ∈ marked ↔ x = b :=
  ⟨fun h => Subtype.ext h, fun h => by rw [h]; exact rfl⟩

/-- The parabola arc `x₀ = 1 - (x₁ - 10)²` lies in the surface. -/
theorem arc_ten_subset :
    Parabolas.arc 10 ⊆ range (Subtype.val : surface → EuclideanHalfSpace 2) := by
  intro z hz
  refine ⟨⟨z, ?_⟩, rfl⟩
  rintro rfl
  have h : (0 : ℝ) = 1 - (3 - 10) ^ 2 := hz
  norm_num at h

/-- The parabola arc `x₀ = 1 - (x₁ - 10)²` as a link diagram on the half-plane without `(0, 3)`,
marked at `(0, 5)`: its ends `(0, 9)` and `(0, 11)` lie on the boundary component of the marked
point. -/
def highArc : SurfaceDiagram marked where
  carrier := Subtype.val ⁻¹' Parabolas.arc 10
  mark p := ((fun _ => False : surface → Prop) : Filter.Germ (𝓝 p) Prop)
  isCompact_carrier :=
    (Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage_iff arc_ten_subset).2
      (Parabolas.isCompact_arc 10)
  local_model _ hp := (Parabolas.isArcAt_or_isEndAt_arc hp).elim
    (fun h => Or.inl (isArcAt_preimage_val h)) fun h => Or.inr (Or.inr (isEndAt_preimage_val h))
  mark_eq _ _ := rfl
  end_mem p hp hb := by
    have hp0 := (isBoundaryPoint_iff p).1 hb
    have hp1 : 3 < p.1.1 1 := by
      have hp' : p.1.1 0 = 1 - (p.1.1 1 - 10) ^ 2 := hp
      nlinarith
    refine ⟨fun h => ?_, b, mem_marked_iff.2 rfl, ?_⟩
    · have h' : p.1 = Parabolas.b₀ := h
      have hp' : p.1 ∈ Parabolas.arc 10 := hp
      rw [h'] at hp'
      exact Parabolas.b₀_notMem_arc (by norm_num) hp'
    · refine (mem_connectedComponentIn_boundary_iff hb ((isBoundaryPoint_iff b).2 rfl)).2 ?_
      have hb1 : b.1.1 1 = 5 := rfl
      rw [hb1]
      constructor
      · intro h
        linarith
      · intro h
        norm_num at h

/-- The curve of the high arc is the parabola arc `x₀ = 1 - (x₁ - 10)²`. -/
theorem highArc_carrier : highArc.carrier = Subtype.val ⁻¹' Parabolas.arc 10 :=
  rfl

/-- A link diagram on the surface marked at `(0, 5)` meets the boundary above the gap only: the
boundary component below the gap has no marked point. -/
theorem three_lt_of_mem_carrier (D : SurfaceDiagram marked) {p : surface} (hp : p ∈ D.carrier)
    (hb : (𝓡∂ 2).IsBoundaryPoint p) : 3 < p.1.1 1 := by
  obtain ⟨-, c, hc, hcp⟩ := D.end_mem p hp hb
  rw [mem_marked_iff.1 hc] at hcp
  have h := (mem_connectedComponentIn_boundary_iff hb ((isBoundaryPoint_iff b).2 rfl)).1 hcp
  have hb1 : b.1.1 1 = 5 := rfl
  rw [hb1] at h
  by_contra hcon
  have h3 := ne_three_of_isBoundaryPoint hb
  have h4 : p.1.1 1 < 3 := lt_of_le_of_ne (not_lt.1 hcon) h3
  have h5 := h.1 h4
  norm_num at h5

end SplitBoundary

end Skein.SurfaceDiagram
