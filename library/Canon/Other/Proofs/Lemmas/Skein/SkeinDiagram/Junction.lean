import Canon.Other.Proofs.Lemmas.Analysis.EventuallyConstantFamily
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.NormalFamily

/-!
# Continuing the arcs of a family beyond the faces

Near an end on a face the arcs of a family that is parametrised by height are, at each time,
vertical in some neighbourhood of the face, and so they continue smoothly, as a family, by the
vertical line beyond the face.

## Main results

* `Canon.SkeinDiagram.IsDiagramFamily.exists_extension`.
-/

noncomputable section

open CategoryTheory Set Filter
open scoped Manifold ContDiff Topology
open Canon.Skein

namespace Canon.SkeinDiagram

universe u v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type w} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : SkeinObject V I S} {T : SkeinDiagram X Y}
  {loop : Fin T.graph.numLoops → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)}
  {edge : Fin T.graph.numEdges → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)}
  {coupon : Fin T.graph.numCoupons → ℝ × (ℝ × ℝ) → S × ℝ} {δ : ℝ}

omit [FiniteDimensional ℝ E] in
/-- An arc of a family, near an end on the face of height `h₀`, as a smooth family in the distance
from the face, continued beyond the face by the vertical line over its point there. -/
theorem IsDiagramFamily.exists_extension [T2Space S] (hf : IsDiagramFamily T loop edge coupon)
    (hn : IsHeightParametrised edge δ) (i : Fin T.graph.numEdges) (b : Fin 2) {h₀ : ℝ}
    (h : (edge i (0, ((b : ℕ) : ℝ))).proj.2 = h₀) (hh : h₀ = 0 ∨ h₀ = 1) :
    ∃ (j : Fin (if h₀ = 0 then X else Y).size)
      (Φ : ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)),
      (∀ s, (edge i (s, ((b : ℕ) : ℝ))).proj =
          (((if h₀ = 0 then X else Y).point j).proj, h₀) ∧
        ((edge i (s, ((b : ℕ) : ℝ))).2 : E × ℝ) =
          ((((if h₀ = 0 then X else Y).point j).2 : E), 0)) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)).tangent ∞ Φ (univ ×ˢ Iic δ) ∧
      (∀ s, ∀ w ∈ Icc (0 : ℝ) δ,
        Φ (s, w) = edge i (s, ((b : ℕ) : ℝ) + (1 - 2 * ((b : ℕ) : ℝ)) * w)) ∧
      ∀ s, ∀ w ≤ (0 : ℝ), Φ (s, w) = ⟨(((if h₀ = 0 then X else Y).point j).proj,
        h₀ + (1 - 2 * h₀) * w), ((((if h₀ = 0 then X else Y).point j).2 : E), (0 : ℝ))⟩ := by
  set Z := if h₀ = 0 then X else Y with hZ
  obtain ⟨j, hj⟩ : ∃ j : Fin Z.size, ∀ s, (edge i (s, ((b : ℕ) : ℝ))).proj.2 = h₀ ∧
      (hf.member s).IsOverPoint Z j (Sum.inr i) ((b : ℕ) : ℝ) := hf.end_fixed i b h hh
  obtain ⟨hδ, hδ2, hnorm⟩ := hn
  set β : ℝ := ((b : ℕ) : ℝ) with hβ
  have hpar : ∀ w ∈ Icc (0 : ℝ) δ, β + (1 - 2 * β) * w ∈ Icc (0 : ℝ) 1 ∧
      |β + (1 - 2 * β) * w - β| = w := fun w hw => by
    fin_cases b <;> simp [hβ, abs_of_nonneg hw.1] <;> (try constructor) <;>
      norm_num <;> (try constructor) <;> linarith [hw.1, hw.2]
  have hend : ∀ s, (edge i (s, β)).proj = ((Z.point j).proj, h₀) ∧
      ((edge i (s, β)).2 : E × ℝ) = (((Z.point j).2 : E), 0) := fun s =>
    ⟨Prod.ext (hj s).2.1 (hj s).1, (hj s).2.2.1⟩
  have hinner : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      fun p : ℝ × ℝ => (p.1, β + (1 - 2 * β) * -p.2) :=
    (show ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, β + (1 - 2 * β) * -p.2) by fun_prop).contMDiff
  have hx : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)).tangent ∞
      (fun p : ℝ × ℝ => edge i (p.1, β + (1 - 2 * β) * -p.2)) (univ ×ˢ Icc (-δ) 0) :=
    (hf.smooth_edge i).comp hinner.contMDiffOn fun p hp =>
      ⟨mem_univ _, (hpar (-p.2) ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩).1⟩
  set f : ℝ × ℝ → TangentBundle I S × ℝ := fun p =>
    ((equivTangentBundleProd I S 𝓘(ℝ) ℝ (edge i (p.1, β + (1 - 2 * β) * -p.2))).1,
      (equivTangentBundleProd I S 𝓘(ℝ) ℝ (edge i (p.1, β + (1 - 2 * β) * -p.2))).2.2)
  set c : TangentBundle I S × ℝ := (Z.point j, 0)
  have heq := (contMDiff_equivTangentBundleProd (I := I) (M := S) (I' := 𝓘(ℝ)) (M' := ℝ)
    (n := ∞)).comp_contMDiffOn hx
  have hfs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.tangent.prod 𝓘(ℝ)) ∞ f (univ ×ˢ Icc (-δ) 0) :=
    (contMDiff_fst.comp_contMDiffOn heq).prodMk
      ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp_contMDiffOn
        (contMDiff_snd.comp_contMDiffOn heq))
  have hev : ∀ s, ∀ᶠ q in 𝓝[≤] (0 : ℝ), f (s, q) = c := fun s => by
    obtain ⟨η, hη⟩ := (hf.member s).collar
    obtain ⟨hη0, hη1, -⟩ := id hη
    have hcont : ContinuousWithinAt (fun u => (edge i (s, u)).proj.1) (Icc 0 1) β :=
      (continuous_fst.comp_continuousOn (((hf.member s).graph.contMDiffOn_curve (Sum.inr i)
        ).continuousOn)) β (arcEnd_mem_Icc b)
    have hother : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] β,
        (edge i (s, u)).proj.1 ∉ (fun k => (Z.point k).proj) '' {k | k ≠ j} := by
      refine hcont.eventually ((Set.toFinite _).isClosed.isOpen_compl.mem_nhds ?_)
      rintro ⟨k, hk, he⟩
      exact hk (Z.injective_proj (he.trans (congrArg Prod.fst (hend s).1)))
    have hto : Tendsto (fun q : ℝ => β + (1 - 2 * β) * -q) (𝓝[Icc (-δ) 0] 0)
        (𝓝[Icc (0 : ℝ) 1] β) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun q hq =>
        (hpar (-q) ⟨by linarith [hq.2], by linarith [hq.1]⟩).1⟩
      exact ((show Continuous fun q : ℝ => β + (1 - 2 * β) * -q by fun_prop).tendsto' 0 β
        (by simp)).mono_left nhdsWithin_le_nhds
    rw [← nhdsWithin_Icc_eq_nhdsLE (neg_lt_zero.2 hδ)]
    filter_upwards [hto.eventually hother, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_gt_nhds (neg_lt_zero.2 hη0))] with q hq hqI hqη
    obtain ⟨hu, hud⟩ := hpar (-q) ⟨by linarith [hqI.2], by linarith [hqI.1]⟩
    set u := β + (1 - 2 * β) * -q
    have hy : (edge i (s, u)).proj.2 = h₀ + (1 - 2 * h₀) * -q := by
      rw [hnorm i b h₀ h hh s u hu (by rw [hud]; linarith [hqI.1]), hud]
    have hv : ∃ k, (hf.member s).IsOverPoint Z k (Sum.inr i) u := by
      rcases IsCollarWidth.exists_isOverPoint (T := hf.member s) hη (Sum.inr i) hu (by
          show (edge i (s, u)).proj.2 ∉ _
          rw [hy]
          rcases hh with rfl | rfl
          · exact fun hm => by linarith [hm.1]
          · exact fun hm => by linarith [hm.2]) with ⟨hm, hk⟩ | ⟨hm, hk⟩
      · have hm' : h₀ + (1 - 2 * h₀) * -q ∈ Icc 0 η := hy ▸ hm
        rcases hh with rfl | rfl
        · rwa [hZ, if_pos rfl]
        · linarith [hm'.2, hqη]
      · have hm' : h₀ + (1 - 2 * h₀) * -q ∈ Icc (1 - η) 1 := hy ▸ hm
        rcases hh with rfl | rfl
        · linarith [hm'.1, hqη]
        · rwa [hZ, if_neg one_ne_zero]
    obtain ⟨k, hk1, hk2, -⟩ := hv
    obtain rfl : k = j := not_not.1 fun hkj => hq ⟨k, hkj, hk1.symm⟩
    have hk1' : (edge i (s, u)).proj.1 = (Z.point k).proj := hk1
    have hk2' : ((edge i (s, u)).2 : E × ℝ) = (((Z.point k).2 : E), 0) := hk2
    exact Prod.ext (Bundle.TotalSpace.ext hk1' (heq_of_eq (congrArg Prod.fst hk2' :)))
      (congrArg Prod.snd hk2' :)
  have hg := contMDiffOn_continue_const (J := I.tangent.prod 𝓘(ℝ)) (neg_lt_zero.2 hδ) hfs hev
  set g : ℝ × ℝ → TangentBundle I S × ℝ := fun p => if p.2 ≤ 0 then f p else c with hgdef
  set Φ : ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ) := fun p =>
    (equivTangentBundleProd I S 𝓘(ℝ) ℝ).symm
      ((g (p.1, -p.2)).1, ⟨h₀ + (1 - 2 * h₀) * p.2, (g (p.1, -p.2)).2⟩)
  refine ⟨j, Φ, hend, ?_, fun s w hw => ?_, fun s w hw => ?_⟩
  · have hneg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : ℝ × ℝ => (p.1, -p.2) :=
      (show ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, -p.2) by fun_prop).contMDiff
    have hgn := hg.comp hneg.contMDiffOn (s := univ ×ˢ Iic δ) fun p hp =>
      ⟨mem_univ _, mem_Ici.2 (neg_le_neg (mem_Iic.1 hp.2))⟩
    refine (contMDiff_equivTangentBundleProd_symm (I := I) (M := S) (I' := 𝓘(ℝ)) (M' := ℝ)
      (n := ∞)).comp_contMDiffOn ((contMDiff_fst.comp_contMDiffOn hgn).prodMk ?_)
    have hpair : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
        (fun p : ℝ × ℝ => (h₀ + (1 - 2 * h₀) * p.2, (g (p.1, -p.2)).2)) (univ ×ˢ Iic δ) :=
      ((show ContDiff ℝ ∞ fun p : ℝ × ℝ => h₀ + (1 - 2 * h₀) * p.2 by fun_prop
        ).contMDiff.contMDiffOn).prodMk (contMDiff_snd.comp_contMDiffOn hgn)
    rw [chartedSpaceSelf_prod] at hpair
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ))).comp_contMDiffOn hpair
  · obtain ⟨hu, hud⟩ := hpar w hw
    have hy := hnorm i b h₀ h hh s _ hu (hud.trans_le hw.2)
    rw [hud] at hy
    simp only [Φ, hgdef, if_pos (neg_nonpos.2 hw.1), f]
    rw [neg_neg w, ← hy]
    rfl
  · rcases hw.eq_or_lt with rfl | hlt
    · have he := hend s
      have hc : g (s, -(0 : ℝ)) = c := by
        rw [neg_zero]
        simp only [hgdef, if_pos le_rfl, f]
        rw [neg_zero, mul_zero, add_zero]
        exact Prod.ext (Bundle.TotalSpace.ext (congrArg Prod.fst he.1 :)
          (heq_of_eq (congrArg Prod.fst he.2 :))) (congrArg Prod.snd he.2 :)
      simp only [Φ, hc]
      rfl
    · simp only [Φ, hgdef, if_neg (show ¬(-w ≤ 0) by linarith)]
      rfl

end Canon.SkeinDiagram

end
