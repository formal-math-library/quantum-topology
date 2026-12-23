import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinning.EdgeChart
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Decomposition.StatesModulo
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.PositivePosition

/-!
# Diagrams without returning arcs modulo fewer ends

With a marked point on every boundary circle an embedded diagram without loops whose arcs join
different edges is, modulo fewer ends, a unit times a simple positively ordered diagram with
increasing states and the same numbers of ends and of signs `+` on every edge.

## Main results

* `Canon.MarkedSurface.boundaryPrecedes_trans`
* `Canon.Skein.Tangle.IsEmbeddedDiagram.exists_positive_endHeights`
* `Canon.Skein.StatedTangle.exists_simple_eqModulo`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open Skein

namespace MarkedSurface

/-- The order along the boundary is transitive on circles with marked points. -/
theorem boundaryPrecedes_trans {S : MarkedSurface} {x y z : S.punctured} (hm : HasMarkedCircle x)
    (hxy : S.BoundaryPrecedes x.1 y.1) (hyz : S.BoundaryPrecedes y.1 z.1) :
    S.BoundaryPrecedes x.1 z.1 := by
  have h1 := sameBoundaryEdge_of_boundaryPrecedes hxy
  have h2 : SameBoundaryEdge x z :=
    SameBoundaryEdge.trans h1 (sameBoundaryEdge_of_boundaryPrecedes hyz)
  obtain ⟨ψ, hψ, hr⟩ := exists_edgeChart_finite (o := S.puncturedOrientation) h1.mem_boundary
    (toFinite {y, z}) fun w hw => by rcases hw with rfl | rfl <;> assumption
  obtain ⟨a, ha⟩ := hψ.eq_edgePoint h1.mem_boundary (hr (mem_insert _ _))
  obtain ⟨b, hb⟩ := hψ.eq_edgePoint h1.symm.mem_boundary (hr (by simp))
  obtain ⟨c, hc⟩ := hψ.eq_edgePoint h2.symm.mem_boundary (hr (by simp))
  rw [← ha, ← hb, hψ.boundaryPrecedes_iff (ha.symm ▸ hm)] at hxy
  rw [← hb, ← hc, hψ.boundaryPrecedes_iff (hb.symm ▸ hm.of_sameBoundaryEdge h1)] at hyz
  rw [← ha, ← hc]
  exact hψ.boundaryPrecedes (hyz.trans hxy)

end MarkedSurface

namespace Skein

variable {S : MarkedSurface}

/-- With a marked point on every boundary circle an embedded diagram has heights of its ends in
positive order. -/
theorem Tangle.IsEmbeddedDiagram.exists_positive_endHeights {T : Tangle S.punctured}
    (hT : T.IsEmbeddedDiagram)
    (hb : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x) :
    ∃ (v : T.End → Ioo (0 : ℝ) 1) (hv : Injective fun p => (T.endComponent p, v p)),
      (hT.withEndHeights v hv).IsPositivelyOrdered := by
  classical
  let x : T.End → S.punctured := fun p => (T.endPoint p).proj.1
  let below : T.End → Finset T.End := fun p => {q | S.BoundaryPrecedes (x q).1 (x p).1}
  have hm : ∀ p, HasMarkedCircle (x p) := fun p =>
    hb _ ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 (T.isTangleBand.end_boundary p.1 p.2))
  have hlt : ∀ p q, S.BoundaryPrecedes (x p).1 (x q).1 → (below p).card < (below q).card := by
    intro p q h
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun r hr => ?_).2 ⟨p, ?_, ?_⟩)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        MarkedSurface.boundaryPrecedes_trans (hm r) (Finset.mem_filter.1 hr).2 h⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    · exact fun hp =>
        MarkedSurface.not_boundaryPrecedes_self (hm p) (Finset.mem_filter.1 hp).2
  have hpos : (0 : ℝ) < Fintype.card T.End + 2 := by positivity
  let v : T.End → Ioo (0 : ℝ) 1 := fun p => ⟨((below p).card + 1) / (Fintype.card T.End + 2),
    by positivity, (div_lt_one hpos).2 (by
      have : ((below p).card : ℝ) ≤ Fintype.card T.End := by exact_mod_cast (below p).card_le_univ
      linarith)⟩
  have hv' : ∀ p q, S.BoundaryPrecedes (x p).1 (x q).1 → (v p : ℝ) < v q := fun p q h =>
    (div_lt_div_iff_of_pos_right hpos).2 (by exact_mod_cast Nat.succ_lt_succ (hlt p q h))
  have hinj : Injective fun p => (T.endComponent p, v p) := fun p q e => by
    obtain ⟨hc, he⟩ := Prod.ext_iff.1 e
    by_contra hne
    have hxne : x p ≠ x q := fun h => hne (T.endPoint_injective
      (hT.proj_eq (p := T.endParam p) (q := T.endParam q) h))
    rcases boundaryPrecedes_or ((T.sameBoundaryEdge_iff_endComponent_eq p q).2 hc) hxne with h | h
    · exact (hv' p q h).ne (congrArg Subtype.val he)
    · exact (hv' q p h).ne (congrArg Subtype.val he).symm
  refine ⟨v, hinj, fun p q h => ?_⟩
  show ((hT.withEndHeights v hinj).endPoint p).proj.2 <
    ((hT.withEndHeights v hinj).endPoint q).proj.2
  rw [hT.proj_endPoint_withEndHeights, hT.proj_endPoint_withEndHeights]
  exact hv' p q h

/-- An arc between different edges is not trivial. -/
lemma Tangle.not_isTrivialArc_of_not_sameBoundaryEdge {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {T : Tangle F}
    {i : Fin T.numArcs}
    (h : ¬SameBoundaryEdge (T.endPoint (i, false)).proj.1 (T.endPoint (i, true)).proj.1) :
    ¬T.IsTrivialArc i := by
  rintro ⟨H, hc, -, hbd, hends, -⟩
  obtain ⟨h0, h1⟩ := hends 1 (right_mem_Icc.2 zero_le_one)
  have hp : IsPreconnected ((fun t => H (1, t)) '' Icc 0 1) :=
    isPreconnected_Icc.image _ (hc.comp (Continuous.continuousOn (by fun_prop))
      fun t ht => ⟨right_mem_Icc.2 zero_le_one, ht⟩)
  refine h (hp.subset_connectedComponentIn ⟨0, left_mem_Icc.2 zero_le_one, h0⟩
    (by rintro _ ⟨t, ht, rfl⟩; exact hbd t ht) ⟨1, right_mem_Icc.2 zero_le_one, h1⟩)

/-- Modulo fewer ends an embedded diagram without loops whose arcs join different edges is a unit
times a simple positively ordered diagram with increasing states and the same numbers. -/
theorem StatedTangle.exists_simple_eqModulo {R : Type*} [CommRing R] {u : Rˣ}
    (hb : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x)
    (α : StatedTangle S.punctured) (hd : α.toTangle.IsEmbeddedDiagram) (hl : α.numLoops = 0)
    (harc : ∀ i, ¬SameBoundaryEdge (α.endPoint (i, false)).proj.1 (α.endPoint (i, true)).proj.1) :
    ∃ γ : StatedTangle S.punctured, γ.toTangle.IsSimple ∧ γ.toTangle.IsPositivelyOrdered ∧
      γ.IsIncreasing ∧ γ.endsOn = α.endsOn ∧ γ.plusOn = α.plusOn ∧
      EqModulo S.puncturedOrientation u α.endsOn α γ := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) := (𝓡∂ 2).secondCountableTopology
  have : LocallyCompactSpace (EuclideanHalfSpace 2) := (𝓡∂ 2).locallyCompactSpace
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier
  have : SecondCountableTopology S.punctured :=
    (Topology.IsInducing.subtypeVal).secondCountableTopology
  have : LocallyCompactSpace S.punctured :=
    ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) _
  obtain ⟨v, hv, hpos⟩ := hd.exists_positive_endHeights hb
  obtain ⟨s, hs, hplus, h⟩ :=
    exists_increasing_withEndHeights_modulo (o := S.puncturedOrientation) (u := u) α hd hv
  refine ⟨⟨hd.withEndHeights v hv, s⟩, ⟨hd.isEmbeddedDiagram_withEndHeights hv,
    fun l => absurd l.isLt (by simp [hl]), fun i => ?_⟩, hpos, hs, rfl, hplus, h⟩
  refine Tangle.not_isTrivialArc_of_not_sameBoundaryEdge ?_
  rw [hd.proj_endPoint_withEndHeights hv, hd.proj_endPoint_withEndHeights hv]
  exact harc i

end Skein

end Canon

end
