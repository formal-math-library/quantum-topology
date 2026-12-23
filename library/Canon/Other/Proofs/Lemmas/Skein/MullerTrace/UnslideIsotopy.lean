import Canon.Other.Proofs.Lemmas.Manifold.ArcHomotopy
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.CurveFamilies
import Canon.Other.Proofs.Skein.Marked.Lamination

/-!
# Motions of slid diagrams descend to isotopies of diagrams

A smooth motion of the punctured surface which keeps every end of a slid crossingless diagram on
its interval of landing places, and carries the slid curves onto those of a second diagram, gives,
after undoing the slide, an isotopy between the two diagrams.

## Main results

* `Canon.MarkedSurface.ShiftBoxes.isIsotopic_of_slide_motion`
* `Canon.MarkedSurface.ShiftBoxes.exists_diagram_of_slide_motion`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.MarkedSurface.ShiftBoxes

open Skein Skein.Shift

variable {S : MarkedSurface} (B : ShiftBoxes S)

/-- The points of the slid curves of a diagram. -/
def slidImage (G : CurveDiagram S) : Set S.punctured :=
  ⋃ i, B.slidePunctured G i '' paramDomain (G.isArc i)

variable {G G' : CurveDiagram S} (Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured)

/-- The slid curve at time `s` of a motion. -/
private def moved (G : CurveDiagram S) (i : Fin G.numCurves) (s t : ℝ) : S.carrier :=
  (Φ s (B.slidePunctured G i t) : S.carrier)

/-- The curve at time `s`: the moved slid curve with the slide undone, and the same ends. -/
private def lowered (G : CurveDiagram S) (i : Fin G.numCurves) (s : ℝ) : ℝ → S.carrier :=
  B.unslideCurve (G.isArc i) (fun b => G.curve i (endParam b)) (B.moved Φ G i s)

private lemma moved_notMem_boundary {i : Fin G.numCurves} {t : ℝ}
    (ht : t ∈ innerDomain (G.isArc i))
    (s : ℝ) : B.moved Φ G i s t ∉ S.boundary := fun h => by
  have h1 : (𝓡∂ 2).IsBoundaryPoint (Φ s (B.slidePunctured G i t)) :=
    (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 h
  have h2 := (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1
    ((Skein.isBoundaryPoint_diffeomorph (Φ s) _).1 h1)
  exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (B.slideCurve_interior G ht) h2

private lemma lowered_end {i : Fin G.numCurves} (hi : G.isArc i = true) (b : Bool) (s : ℝ) :
    B.lowered Φ G i s (endParam b) = G.curve i (endParam b) :=
  B.unslideCurve_end hi b _ _

variable (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun q : ℝ × S.punctured => Φ q.1 q.2)

include hΦ in
private lemma contMDiffOn_moved (i : Fin G.numCurves) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun q : ℝ × ℝ => B.moved Φ G i q.1 q.2)
      (univ ×ˢ paramDomain (G.isArc i)) :=
  contMDiff_subtype_val.comp_contMDiffOn (hΦ.comp_contMDiffOn
    (contMDiff_fst.contMDiffOn.prodMk
      ((B.contMDiffOn_slidePunctured G i).comp contMDiff_snd.contMDiffOn fun _ hq => hq.2)))

/-- The slid curves of a crossingless diagram form a proper family. -/
theorem isProperCurveFamily_slidePunctured (hG : G.IsCrossingless) :
    IsProperCurveFamily G.isArc (B.slidePunctured G) where
  contMDiffOn := B.contMDiffOn_slidePunctured G
  periodic i hi t := by
    have hu : ∀ u, u ∈ innerDomain (G.isArc i) := fun u => by simp [hi, innerDomain]
    refine Subtype.ext ?_
    show B.slideCurve G i (t + 1) = B.slideCurve G i t
    rw [B.slideCurve_inner G (hu _), B.slideCurve_inner G (hu _), G.isTransverse.periodic hi t]
  isInteriorPoint _ _ ht := (𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.2
    (B.slideCurve_interior G ht)
  isBoundaryPoint i hi b := (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 <| by
    show (𝓡∂ 2).IsBoundaryPoint (B.slideCurve G i (endParam b))
    rw [B.slideCurve_end G hi]
    exact B.edgePlace_mem_boundary _ _
  velocity_ne_zero _ _ ht := B.velocity_slideCurve_ne_zero G ht
  transverse i hi b := by
    show curveVelocityWithin S true (B.slideCurve G i) (endParam b) 0 ≠ 0
    rw [show B.slideCurve G i = B.slidePath fun t => G.curve i t by rw [slideCurve, if_pos hi]]
    exact B.slidePath_transverse (B.isArcFamily hi) 0 b
  meet i j u hu t ht e := by
    rcases B.slideCurve_meet G hu ht (congrArg Subtype.val e) with ⟨rfl, rfl⟩ | ⟨hu', ht', he⟩
    · exact ⟨rfl, ⟨0, by simp⟩, fun _ => rfl⟩
    · obtain ⟨rfl, k, rfl⟩ := hG i j u hu' t ht' he
      refine ⟨rfl, ⟨k, rfl⟩, fun hi => ?_⟩
      simp only [hi, innerDomain, cond_true, mem_Ioo] at hu' ht'
      have h1 : (k : ℝ) < 1 := by linarith
      have h2 : (-1 : ℝ) < k := by linarith
      have : k < 1 ∧ -1 < k := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      simp [show k = 0 by omega]

variable (hland : ∀ i (hi : G.isArc i = true) b s,
  B.moved Φ G i s (endParam b) ∈ B.landing ⟨_, G.isTransverse.end_mem_marked hi b⟩)

include hΦ hland in
/-- The moved curves of a slid crossingless diagram form a slid family. -/
private lemma isSlidFamily_moved (hG : G.IsCrossingless) :
    B.IsSlidFamily G.isArc (fun i b => G.curve i (endParam b)) (B.moved Φ G) where
  contMDiffOn := B.contMDiffOn_moved Φ hΦ
  periodic i hi s t :=
    congrArg Subtype.val (((B.isProperCurveFamily_slidePunctured hG).map (Φ s)).periodic i hi t)
  notMem_boundary _ _ ht := B.moved_notMem_boundary Φ ht
  velocity_ne_zero i t ht s :=
    ((B.isProperCurveFamily_slidePunctured hG).map (Φ s)).velocity_ne_zero i t ht
  transverse i hi b s :=
    ((B.isProperCurveFamily_slidePunctured hG).map (Φ s)).transverse i hi b
  landing i hi b s := ⟨G.isTransverse.end_mem_marked hi b, hland i hi b s⟩
  meet i j u hu t ht s e :=
    ((B.isProperCurveFamily_slidePunctured hG).map (Φ s)).meet i j u hu t ht (Subtype.ext e)

include hΦ in
/-- A motion which keeps the ends of a slid diagram on their landing intervals and carries it onto
a slid diagram gives an isotopy of the two diagrams. -/
theorem isIsotopic_of_slide_motion (hG : G.IsCrossingless) (h0 : ∀ x, Φ 0 x = x)
    (hland : ∀ i (hi : G.isArc i = true) b s,
      (Φ s (B.slidePunctured G i (endParam b)) : S.carrier) ∈
      B.landing ⟨_, G.isTransverse.end_mem_marked hi b⟩)
    (h1 : Φ 1 '' B.slidImage G = B.slidImage G') : G.IsIsotopic G' := by
  simp only [slidImage, image_iUnion, image_image] at h1
  have hF := B.isSlidFamily_moved Φ hΦ hland hG
  refine .rel _ _ ⟨fun i s => B.lowered Φ G i s, ⟨hF.contMDiffOn_unslideCurve,
    hF.isTransverse, fun i t ht => ?_⟩, ?_⟩
  · rcases mem_innerDomain_or_eq_endParam ht with h | ⟨hi, b, rfl⟩
    · simp only [lowered, unslideCurve, moved, h, if_true, h0]
      show B.unslide (B.slideCurve G i t) = _
      rw [B.slideCurve_inner G h, B.unslide_slide (notMem_boundary_inner G h)]
    · exact B.lowered_end Φ hi b 0
  have key : ∀ i t, t ∈ paramDomain (G.isArc i) → ∀ j u, u ∈ paramDomain (G'.isArc j) →
      Φ 1 (B.slidePunctured G i t) = B.slidePunctured G' j u →
      B.lowered Φ G i 1 t = G'.curve j u := by
    intro i t ht j u hu he
    have he' : B.moved Φ G i 1 t = B.slideCurve G' j u := congrArg Subtype.val he
    rcases mem_innerDomain_or_eq_endParam ht with h | ⟨hi, b, rfl⟩ <;>
      rcases mem_innerDomain_or_eq_endParam hu with h' | ⟨hj, c, rfl⟩
    · rw [lowered, unslideCurve, if_pos h, he', B.slideCurve_inner G' h',
        B.unslide_slide (notMem_boundary_inner G' h')]
    · exact absurd (he' ▸ B.slideCurve_end G' hj c ▸ B.edgePlace_mem_boundary _ _)
        (B.moved_notMem_boundary Φ h 1)
    · have hl := B.mem_landing (hland i hi b 1)
      refine absurd (((B.box _).coord_zero_iff _ hl.1).1 (by obtain ⟨-, r, hr⟩ := hl; simp [hr])) ?_
      show B.moved Φ G i 1 (endParam b) ∉ S.boundary
      rw [he', B.slideCurve_inner G' h']
      exact B.slide_notMem_boundary (notMem_boundary_inner G' h')
    · rw [B.lowered_end Φ hi]
      have hm := hland i hi b 1
      rw [show (Φ 1 (B.slidePunctured G i (endParam b)) : S.carrier) = _ from he',
        B.slideCurve_end G' hj] at hm
      exact congrArg Subtype.val (B.eq_of_mem_landing hm (B.edgePlace_mem_landing _ _))
  show (⋃ i, _) = ⋃ j, G'.curve j '' paramDomain (G'.isArc j)
  refine Subset.antisymm (iUnion_subset fun i => ?_) (iUnion_subset fun j => ?_) <;>
    rintro _ ⟨t, ht, rfl⟩
  · obtain ⟨j, hm⟩ := mem_iUnion.1 (h1.le (mem_iUnion.2 ⟨i, t, ht, rfl⟩))
    obtain ⟨u, hu, hu'⟩ := hm
    exact mem_iUnion.2 ⟨j, u, hu, (key i t ht j u hu hu'.symm).symm⟩
  · obtain ⟨i, hm⟩ := mem_iUnion.1 (h1.ge (mem_iUnion.2 ⟨j, t, ht, rfl⟩))
    obtain ⟨u, hu, hu'⟩ := hm
    exact mem_iUnion.2 ⟨i, u, hu, key i u hu j t ht hu'⟩

include hΦ in
/-- A motion which keeps the ends of a slid diagram on their landing intervals carries it onto a
slid diagram isotopic to the first, with arc homotopic arcs. -/
theorem exists_diagram_of_slide_motion (hG : G.IsCrossingless) (h0 : ∀ x, Φ 0 x = x)
    (hland : ∀ i (hi : G.isArc i = true) b s,
      (Φ s (B.slidePunctured G i (endParam b)) : S.carrier) ∈
      B.landing ⟨_, G.isTransverse.end_mem_marked hi b⟩) :
    ∃ G₁ : CurveDiagram S, G₁.IsCrossingless ∧ G.IsIsotopic G₁ ∧
      B.slidImage G₁ = Φ 1 '' B.slidImage G ∧ ∃ hn : G.numCurves = G₁.numCurves,
        ∀ i, G.isArc i = true → G₁.isArc (Fin.cast hn i) = true ∧
          IsArcHomotopic (G.curve i) (G₁.curve (Fin.cast hn i)) := by
  have hF := B.isSlidFamily_moved Φ hΦ hland hG
  let G₁ := hF.diagram 1
  have hs : ∀ i, ∀ t ∈ paramDomain (G.isArc i),
      B.slidePunctured G₁ i t = Φ 1 (B.slidePunctured G i t) := fun i _ ht =>
    Subtype.ext (hF.slideCurve_diagram 1 i ht)
  have himg : B.slidImage G₁ = Φ 1 '' B.slidImage G := by
    simp only [slidImage, image_iUnion, image_image]
    exact iUnion_congr fun i => image_congr (hs i)
  refine ⟨G₁, hF.isCrossingless_diagram 1, B.isIsotopic_of_slide_motion Φ hΦ hG h0 hland himg.symm,
      himg, rfl,
    fun i hi => ⟨hi, fun q => B.lowered Φ G i q.1 q.2, ?_, fun t ht => ?_, fun _ _ => rfl,
      fun s _ => ⟨B.lowered_end Φ hi false s, B.lowered_end Φ hi true s⟩, fun s _ t ht => ?_⟩⟩
  · exact (hF.contMDiffOn_unslideCurve i).continuousOn.mono
      fun q hq => ⟨mem_univ _, by rw [hi]; exact hq.2⟩
  · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    · exact B.lowered_end Φ hi false 0
    · exact B.lowered_end Φ hi true 0
    · have h' : t ∈ innerDomain (G.isArc i) := by rw [hi]; exact h
      simp only [lowered, unslideCurve, moved, h', if_true, h0]
      show B.unslide (B.slideCurve G i t) = _
      rw [B.slideCurve_inner G h', B.unslide_slide (notMem_boundary_inner G h')]
  · exact ((hF.isTransverse s).2.2.2.2.1 i t (by rw [hi]; exact ht)).2

end Canon.MarkedSurface.ShiftBoxes

end
