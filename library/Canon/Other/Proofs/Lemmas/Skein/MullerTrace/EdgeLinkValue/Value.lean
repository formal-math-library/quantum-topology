import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.EdgeLinkValue.NormalEdge
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.InjectiveNormal
import Canon.Other.Proofs.QuantumGroup.Cluster.MarkedSurface

/-!
# The value of the trace on the links of an edge

The links of one edge move to normal diagrams that cross the edges as often as the shifted edge,
so they have one class. A trace whose value on a normal arc that turns twice is a unit multiple of
the monomial of its crossing numbers sends this class to a unit multiple of the monomial of the
shifted edge.

## Main results

* `Canon.MarkedSurface.ShiftBoxes.exists_normal_of_isEdgeLink`
* `Canon.MarkedSurface.MullerAlgebra.exists_value_of_isEdgeLink`
-/

noncomputable section

open Set Function MulOpposite
open scoped Manifold

namespace Canon.MarkedSurface

open Skein

variable {S : MarkedSurface} {T : IdealTriangulation S} {G : SurfaceGluing S}
  {Tp : ∀ j, IdealTriangulation (G.piece j)} {π : ∀ j, Fin (Tp j).numEdges → Fin T.numEdges}
  {k : Type*} [CommRing k] {v : kˣ}

/-- A link of one curve without crossing whose ends are at one height when at one point has the
class of its diagram with simultaneous ends. -/
lemma Link.mk_eq_mk_flatLink {L : Link S} (hone : L.numCurves = 1) (hc : L.IsCrossingless)
    (hends : ∀ j, L.isArc j = true ∧ (L.curve j 0 = L.curve j 1 → L.height j 0 = L.height j 1)) :
    MullerAlgebra.mk k v L = MullerAlgebra.mk k v hc.flatLink := by
  refine MullerAlgebra.mk_eq_of_isHomotopic (.of_eq rfl (Eq.trans ?_ hc.flatLink_isOver.symm))
  refine funext fun x => funext₂ fun u w => eq_false ?_
  rintro ⟨i, s, hs, j, t, ht, rfl, e, hlt, -, -⟩
  obtain rfl : i = j := Fin.ext (by omega)
  obtain ⟨hi, hh⟩ := hends i
  have hin : ∀ {a}, a ∈ innerDomain (L.isArc i) → L.curve i a ∉ S.marked := fun ha =>
    (L.isTransverse.2.2.2.2.1 i _ ha).2
  rcases mem_innerDomain_or_eq_endParam hs with hs | ⟨-, a, rfl⟩ <;>
    rcases mem_innerDomain_or_eq_endParam ht with ht | ⟨-, c, rfl⟩
  · obtain ⟨-, n, rfl⟩ := hc i i t ht s hs e
    have : n = 0 := by
      rw [hi] at hs ht
      have h₁ : (-1 : ℝ) < n := by linarith [hs.1, ht.2]
      have h₂ : (n : ℝ) < 1 := by linarith [hs.2, ht.1]
      norm_cast at h₁ h₂
      omega
    simp [this] at hlt
  · exact hin hs (e ▸ L.isTransverse.end_mem_marked hi c)
  · exact hin ht (e.symm ▸ L.isTransverse.end_mem_marked hi a)
  · cases a <;> cases c <;> simp only [endParam, cond_false, cond_true] at e hlt
    exacts [lt_irrefl _ hlt, hlt.ne' (hh e.symm), hlt.ne (hh e), lt_irrefl _ hlt]

/-- A link of an edge has the class of a crossingless diagram with a normal slid shadow, one arc
that is arc homotopic to the edge. -/
theorem ShiftBoxes.exists_normal_of_isEdgeLink (B : ShiftBoxes S)
    (htri : ∀ j, (G.piece j).IsIdealTriangle) (hG : G.IsCompatible T Tp π) {i : Fin T.numEdges}
    {L : Link S} (hL : T.IsEdgeLink i L) :
    ∃ (D : CurveDiagram S) (hD : D.IsCrossingless),
      MullerAlgebra.mk k v L = MullerAlgebra.mk k v hD.flatLink ∧
      G.IsNormalShadow Tp (B.slidImage D) ∧ ∃ i₀ : Fin D.numCurves, (∀ i', i' = i₀) ∧
        D.isArc i₀ = true ∧ ∃ b : Bool,
          IsArcHomotopic (D.curve i₀) fun u => T.edge i (bif b then 1 - u else u) := by
  obtain ⟨⟨hone, hirr, hends⟩, hhom⟩ := hL
  obtain ⟨Φ, ⟨hΦ, h0, hland⟩, hN⟩ := B.exists_isNormalShadow_slideMotion htri hG hirr
  obtain ⟨D, hD, hiso, himg, hn, harcs⟩ := B.exists_diagram_of_slide_motion Φ hΦ hirr.1 h0 hland
  let i₀ : Fin L.numCurves := ⟨0, by omega⟩
  obtain ⟨hi, hδ⟩ := harcs i₀ (hends i₀).1
  obtain ⟨b, hb⟩ := hhom i₀
  exact ⟨D, hD, (Link.mk_eq_mk_flatLink hone hirr.1 hends).trans
      (MullerAlgebra.mk_eq_of_isHomotopic
        (CurveDiagram.IsCrossingless.flatLink_isHomotopic_of_isIsotopic hiso hirr.1 hD)),
    himg ▸ hN, _, fun i' => Fin.ext (by have := i'.2; simp only [Fin.val_cast, i₀]; omega),
    hi, b, hδ.symm.trans hb⟩

open BasedQuantumTorus in
/-- **The value on the links of an edge**: one unit multiple of the monomial of the shifted edge,
for a map with a value on slid tangles that gives a normal arc which turns twice a unit multiple of
the monomial of its crossing numbers. -/
theorem MullerAlgebra.exists_value_of_isEdgeLink (B : ShiftBoxes S)
    (htri : ∀ j, (G.piece j).IsIdealTriangle) (hG : G.IsCompatible T Tp π)
    (μ : MullerAlgebra S k v →ₐ[k] (T.gluing.ChekhovFockAlgebra v⁻¹)ᵐᵒᵖ)
    (F : StatedTangle S.punctured → T.gluing.ChekhovFockAlgebra v⁻¹)
    (hiso : ∀ α α', α.IsIsotopic α' → F α = F α')
    (hval : ∀ (D : CurveDiagram S) (hD : D.IsCrossingless)
      (h : Fin hD.flatLink.numCurves → ℝ → ℝ) (H : IsShiftHeight B hD.flatLink h),
      ∃ c : k, IsUnit c ∧ unop (μ (mk k v hD.flatLink)) = c • F
        (B.shiftTangle hD.flatLink h H.toIsLinkHeight))
    (harc : ∀ (α : StatedTangle S.punctured) (β : ∀ j, Tangle (G.piece j).punctured),
      α.IsPlus → G.IsNormal Tp α.toTangle β → α.numLoops = 0 → ∀ j : Fin α.numArcs,
      (∀ j', j' = j) → ∀ τ, T.TurnsTwice (α.toTangle.arcShadow j) τ →
      ∃ c : k, IsUnit c ∧ F α = c • monomial v⁻¹ T.gluing.skewAdjacency
        fun e => (T.crossingCount α.toTangle e : ℤ))
    (i : Fin T.numEdges) :
    ∃ c : kˣ, ∀ L, T.IsEdgeLink i L → μ (mk k v L) =
      op ((c : k) • monomial v⁻¹ T.gluing.skewAdjacency (T.gluing.edgeVector i)) := by
  have hone : ∀ L, T.IsEdgeLink i L → ∃ (D : CurveDiagram S) (hD : D.IsCrossingless),
      mk k v L = mk k v hD.flatLink ∧ G.IsNormalShadow Tp (B.slidImage D) ∧
      (∀ e, (ShiftBoxes.edgePoints T (B.slidImage D) e : ℤ) = T.gluing.edgeVector i e) ∧
      ∃ c : kˣ, μ (mk k v L) =
        op ((c : k) • monomial v⁻¹ T.gluing.skewAdjacency (T.gluing.edgeVector i)) := by
    intro L hL
    obtain ⟨D, hD, hmk, hN, i₀, hi₀, hi, b, hb⟩ :=
      B.exists_normal_of_isEdgeLink (k := k) (v := v) htri hG hL
    obtain ⟨⟨f, n⟩, rfl⟩ := T.exists_side_eq i
    obtain ⟨K, hK⟩ := exists_shiftField B hD.flatLink
    obtain ⟨α, β, hi', hp, hn, himg⟩ := hN _
      (B.isPlus_shiftTangle hK.isShiftHeight.toIsLinkHeight)
      (B.isEmbeddedDiagram_shiftTangle (L := hD.flatLink) hD hK.isShiftHeight.toIsLinkHeight)
      (B.fst_image_shiftTangle hK.isShiftHeight.toIsLinkHeight)
    obtain ⟨hcount, hloop, j, hj, τ, hτ⟩ :=
      B.crossingCount_and_turnsTwice htri hG hi₀ hi hb hn himg
    refine ⟨D, hD, hmk, hN, fun e => ?_, ?_⟩
    · refine Eq.trans ?_ (hcount e)
      rw [IdealTriangulation.crossingCount, ShiftBoxes.edgePoints, ← himg, image_image]
    · obtain ⟨c, hc, hv⟩ := hval D hD _ hK.isShiftHeight
      obtain ⟨c', hc', hF⟩ := harc α β hp hn hloop j hj τ hτ
      refine ⟨hc.unit * hc'.unit, unop_injective ?_⟩
      rw [hmk, hv, hiso _ _ hi', hF, funext hcount, smul_smul, unop_op, Units.val_mul,
        IsUnit.unit_spec, IsUnit.unit_spec]
  by_cases hex : ∃ L, T.IsEdgeLink i L
  swap
  · exact ⟨1, fun L hL => absurd ⟨L, hL⟩ hex⟩
  obtain ⟨L₀, hL₀⟩ := hex
  obtain ⟨D₀, hD₀, hmk₀, hN₀, hc₀, c, hv⟩ := hone L₀ hL₀
  refine ⟨c, fun L hL => ?_⟩
  obtain ⟨D, hD, hmk, hN, hc, -⟩ := hone L hL
  obtain ⟨Φ, ⟨hΦ, h0, hland⟩, h1⟩ := B.exists_slideMotion_of_isNormalShadow htri hG hD hD₀ hN hN₀
    (funext fun e => by exact_mod_cast (hc e).trans (hc₀ e).symm)
  rw [hmk, mk_eq_of_isHomotopic (CurveDiagram.IsCrossingless.flatLink_isHomotopic_of_isIsotopic
    (B.isIsotopic_of_slide_motion Φ hΦ hD h0 hland h1) hD hD₀), ← hmk₀]
  exact hv

end Canon.MarkedSurface

end
