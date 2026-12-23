/-
Normal arcs at heights that stack their strands in every triangle.
-/
import Canon.Bridge.Proofs.Skein.Marked.OreFactor
import Canon.Skein.MullerBracelet.Proofs.Positivity.StrandOrder

/-!
# Arcs with their strands stacked

Disjoint simple arcs in normal position, with all signs `+`, are up to a power of the parameter the
same arcs one above the other, each with monotone height. Then their strands pass one above the
other in every triangle.

## Main results

* `FurtherProofs.exists_isBelow_of_arcs`: the arcs with stacked strands.
-/

noncomputable section

open Set Function Canon Canon.Skein Canon.TriangleGluing
open scoped Manifold

namespace FurtherProofs

variable {S : Canon.MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- **Arcs with stacked strands.** Disjoint simple arcs in normal position with all signs `+` have,
up to a power of the parameter, the class of arcs in normal position whose strands pass one above
the other in every triangle. -/
theorem exists_isBelow_of_arcs {R : Type*} [CommRing R] (A : Rˣ)
    {α : Canon.Skein.StatedTangle S.punctured} (hα : α.IsPlus)
    {β : ∀ k, Canon.Skein.Tangle (G.piece k).punctured}
    (hn : G.IsNormal Tp α.toTangle β) (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π) (hloop : α.numLoops = 0) :
    ∃ (α' : Canon.Skein.StatedTangle S.punctured)
      (β' : ∀ k, Canon.Skein.Tangle (G.piece k).punctured) (r : ∀ k, Fin (β' k).numArcs → ℤ)
      (z : ℤ),
      StatedSkeinAlgebra.mk S.puncturedOrientation A α =
        ((A ^ z : Rˣ) : R) • StatedSkeinAlgebra.mk S.puncturedOrientation A α' ∧
      G.IsNormal Tp α'.toTangle β' ∧ (∀ k, Injective (r k)) ∧
      ∀ k i j, r k i < r k j → (β' k).IsBelow i j := by
  classical
  have := S.secondCountableTopology_carrier
  have : LocallyCompactSpace S.punctured := S.punctured.isOpen.locallyCompactSpace
  have hd := hn.isEmbeddedDiagram
  let mk := StatedSkeinAlgebra.mk (R := R) S.puncturedOrientation A
  obtain ⟨α', ⟨hl, z, hz⟩, hd', -, hsh, hbdry, hhalf, htop, htr, -⟩ :=
    α.exists_levelled hd (X := ∅) finite_empty (fun _ => 1 / 4) (fun _ h => h.elim)
      (r := fun a b => a.numLoops = b.numLoops ∧ ∃ z : ℤ, mk a = ((A ^ z : Rˣ) : R) • mk b)
      (fun h => ⟨h.numLoops_eq, 0, by
        rw [zpow_zero, Units.val_one, one_smul]
        exact StatedSkeinAlgebra.mk_eq_of_isIsotopic h⟩)
      (fun ⟨h, a, h₁⟩ ⟨h', b, h₂⟩ => ⟨h.trans h', a + b, by
        rw [h₁, h₂, smul_smul, zpow_add, Units.val_mul]⟩)
      fun u hu p q hpq hlt hgap hu' => ⟨rfl, StatedTangle.exists_zpow_mk_withEndHeights_swap_of_eq α
        hd hu hpq hlt hgap hu' ((hα p).trans (hα q).symm)⟩
  -- the arcs start on the boundary, so they stay above one half
  have hhigh : ∀ z ∈ α'.image, 1 / 2 < z.2 := by
    rintro _ ⟨w, hw, rfl⟩
    rcases hw with hw | hw
    · obtain ⟨i, -⟩ := mem_iUnion.1 hw
      exact (Fin.cast (hl.symm.trans hloop) i).elim0
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hw
    have hmem : ∀ u ∈ Icc (0 : ℝ) 1, (α'.arc i u).proj ∈ α'.image := fun u hu =>
      ⟨_, .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hu⟩), rfl⟩
    have hτ : ContinuousOn (fun u => (α'.arc i u).height) (Icc 0 1) :=
      (contMDiff_height.comp_contMDiffOn (α'.isTangleBand.smooth i)).continuousOn
    have h0 : 1 / 2 < (α'.arc i 0).height :=
      hbdry _ (hmem 0 (by simp)) (α'.isTangleBand.end_boundary i false)
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) (hhalf _ (hmem t ht)).symm
    obtain ⟨u, hu, e⟩ := intermediate_value_Icc' ht.1 (hτ.mono (Icc_subset_Icc_right ht.2))
      ⟨le_of_lt h, h0.le⟩
    exact hhalf _ (hmem u ⟨hu.1, hu.2.trans ht.2⟩) e
  obtain ⟨β', hn'⟩ := hn.exists_isNormal_of_heights hG hd' hsh htr fun e _ w hw w' hw' h =>
    htop w hw.1 w' hw'.1 (hhigh w hw.1) h
  obtain ⟨upper, raised, b, r, hr, -, hur, hglue, hbd, -, hsep⟩ :=
    hn'.exists_segmentOrder htri hG hbdry hhalf htop fun k _ p q hp _ _ _ _ _ =>
      absurd (hp p.2) (hhigh (G.thickProj k ((β' k).endPoint p).proj)
        ⟨_, (hn'.isPreimage k).subset ((β' k).endPoint_mem_support p), rfl⟩).not_gt
  refine ⟨α', β', r, z, hz, hn', hr, fun k i j hij => ?_⟩
  -- the strands of an arc are upper from the boundary on
  obtain ⟨c, hc⟩ := hn'.exists_isNormalWithColour htri hG
  obtain ⟨P⟩ := hn'.nonempty_sideCoordinates htri hG hc
  obtain ⟨lab, -, -, htrans, -, harc, -, -⟩ := hn'.exists_strandLabel htri hG hc
  have hpt : ∀ q, G.thickProj (P.spotEnd q).1 ((β' _).endPoint (P.spotEnd q).2).proj ∈ α'.image :=
    fun q => ⟨_, (hn'.isPreimage _).subset ((β' _).endPoint_mem_support _), rfl⟩
  have hupper : ∀ q : Spot c, upper (P.spotEnd q).1 (P.spotEnd q).2.1 = true := fun q => by
    rcases hq : lab q with i | i
    · exact (Fin.cast (hl.symm.trans hloop) i).elim0
    obtain ⟨q₀, hq₀, hb⟩ := harc i
    refine htrans (fun q => upper (P.spotEnd q).1 (P.spotEnd q).2.1 = true) (fun q => ?_)
      (fun q => ?_) q₀ q (hq.trans hq₀.symm) (hbd _ _ ?_)
    · rw [P.spotEnd_otherEnd]
      rfl
    · rw [hglue _ _ _ _ (hd'.injOn_fst (hpt (glueSpot hc.isCornerData q)) (hpt q)
        (P.spotPoint_glueSpot hc.isCornerData q))]
    · rw [show (Tp (P.spotEnd q₀).1).endEdge (β' _) (P.spotEnd q₀).2 = P.edge q₀.1.1 q₀.1.2 from
        (P.place q₀.1 _).2]
      exact (P.π_edge q₀.1.1 q₀.1.2).symm ▸ hb
  obtain ⟨q, hq⟩ := P.spotEnd_surjective ⟨k, (j, false)⟩
  have hj := hupper q
  rw [hq] at hj
  exact hsep k i j (hur k j hj) fun _ => hij

end FurtherProofs

end
