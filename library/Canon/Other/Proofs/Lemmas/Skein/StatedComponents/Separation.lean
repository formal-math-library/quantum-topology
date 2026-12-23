import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.Part
import Canon.Other.Proofs.Lemmas.Skein.Stated.Insertion

/-!
# A tangle is the stack of its parts over two complementary parts of a surface

If the surface is the disjoint union of two open parts, the components over the first can be
lifted above all others, so the tangle is isotopic to the stack of its two parts, in either order.
-/

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {U V : Opens F}

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Two complementary open parts are closed. -/
lemma isClosed_of_isCompl (h : IsCompl (U : Set F) V) : IsClosed (U : Set F) :=
  h.eq_compl ▸ V.isOpen.isClosed_compl

/-- A tangle is isotopic to the stack of the part over one open part and the part over the
complementary one. -/
theorem StatedTangle.isIsotopic_stack_pushOpens [T2Space F] (h : IsCompl (U : Set F) V)
    {α : StatedTangle F} {A : StatedTangle U} {B : StatedTangle V} (hA : IsOpensPart α A)
    (hB : IsOpensPart α B) :
    ((A.pushOpens (isEdgeReflecting_of_isClosed (isClosed_of_isCompl h))).stack
      (B.pushOpens (isEdgeReflecting_of_isClosed (isClosed_of_isCompl h.symm)))).IsIsotopic α := by
  set hU := isClosed_of_isCompl h
  set hV := isClosed_of_isCompl h.symm
  set sU := isEdgeReflecting_of_isClosed hU
  set sV := isEdgeReflecting_of_isClosed hV
  set P := A.pushOpens sU
  set Q := B.pushOpens sV
  let w : ℝ → ℝ := fun s => Real.smoothTransition s
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => w p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 - w p.1 / 2 := contDiff_const.sub (hw.div_const 2)
  have hb' : ContDiff ℝ ∞ fun p : ℝ × ℝ => w p.1 / 2 := hw.div_const 2
  let Φ : Fin (P.numLoops + Q.numLoops) → ℝ × ℝ → FramedPoint F :=
    Fin.append (fun i p => heightMap (1 - w p.1 / 2) (w p.1 / 2) (P.loop i p.2))
      fun i p => heightMap (1 - w p.1 / 2) 0 (Q.loop i p.2)
  let Ψ : Fin (P.numArcs + Q.numArcs) → ℝ × ℝ → FramedPoint F :=
    Fin.append (fun i p => heightMap (1 - w p.1 / 2) (w p.1 / 2) (P.arc i p.2))
      fun i p => heightMap (1 - w p.1 / 2) 0 (Q.arc i p.2)
  have hband : ∀ s, IsTangleBand (fun i t => Φ i (s, t)) fun i t => Ψ i (s, t) := fun s => by
    have h0 : 0 ≤ w s := Real.smoothTransition.nonneg s
    have h1 : w s ≤ 1 := Real.smoothTransition.le_one s
    simp only [Φ, Ψ]
    rw [append_comp _ _ (fun t : ℝ => (s, t)), append_comp _ _ (fun t : ℝ => (s, t))]
    refine IsTangleBand.append_of_disjoint
      (P.isTangleBand.heightMap (a := 1 - w s / 2) (b := w s / 2) (by linarith) (by linarith)
        (by linarith))
      (Q.isTangleBand.heightMap (a := 1 - w s / 2) (b := 0) (by linarith) le_rfl (by linarith))
      {x | x.1 ∈ V} (fun i t => h.disjoint.notMem_of_mem_left (A.loop i t).proj.1.2)
      (fun i t _ => h.disjoint.notMem_of_mem_left (A.arc i t).proj.1.2)
      (fun i t => (B.loop i t).proj.1.2) (fun i t _ => (B.arc i t).proj.1.2)
      fun p c i b he => ?_
    exact absurd (SameBoundaryEdge.mem_of_mem hV he (B.arc p _).proj.1.2)
      (h.disjoint.notMem_of_mem_left (A.arc i _).proj.1.2)
  let T : StatedTangle F :=
    ⟨⟨_, _, fun i t => Φ i (0, t), fun i t => Ψ i (0, t), hband 0⟩, (P.stack Q).state⟩
  have hT : T.support = P.support ∪ Q.support := by
    simp only [Tangle.support, T]
    conv_rhs => rw [union_union_union_comm, ← StatedTangle.iUnion_fin_append,
      ← StatedTangle.iUnion_fin_append]
    refine congrArg₂ (· ∪ ·) (iUnion_congr fun i => ?_) (iUnion_congr fun i => ?_) <;>
      induction i using Fin.addCases <;> simp [Φ, Ψ, w, heightMap_one_zero]
  have hTe : T.statedEnds = P.statedEnds ∪ Q.statedEnds := by
    ext q
    simp only [StatedTangle.statedEnds, mem_union, mem_range]
    constructor
    · rintro ⟨⟨i, b⟩, rfl⟩
      induction i using Fin.addCases with
      | left i => exact .inl ⟨(i, b), by simp [T, Ψ, w, Tangle.endPoint, heightMap_one_zero]⟩
      | right i => exact .inr ⟨(i, b), by simp [T, Ψ, w, Tangle.endPoint, heightMap_one_zero]⟩
    · rintro (⟨⟨i, b⟩, rfl⟩ | ⟨⟨i, b⟩, rfl⟩)
      · exact ⟨(Fin.castAdd _ i, b), by simp [T, Ψ, w, Tangle.endPoint, heightMap_one_zero]⟩
      · exact ⟨(Fin.natAdd _ i, b), by simp [T, Ψ, w, Tangle.endPoint, heightMap_one_zero]⟩
  have hcov : ∀ x : F, x ∈ U ∨ x ∈ V := fun x =>
    (em (x ∈ U)).imp_right fun hx => by
      have : x ∈ (U : Set F)ᶜ := hx
      rwa [← h.symm.eq_compl] at this
  refine .trans _ T _ (.symm _ _ (.rel _ _ ⟨Equiv.refl _, fun _ => false,
    ⟨Equiv.refl _, fun _ => false, Φ, Ψ, fun i => ?_, fun i => ?_, hband, fun _ _ => rfl,
      fun _ _ _ => rfl, fun i t => ?_, fun i t _ => ?_⟩, fun i b => ?_⟩)) ?_
  · induction i using Fin.addCases <;> simp only [Φ, Fin.append_left, Fin.append_right]
    · exact contMDiffOn_univ.1 (contMDiffOn_heightMap
        ((P.isTangleBand.loops.smooth _).comp contDiff_snd.contMDiff).contMDiffOn
        ha.contMDiff.contMDiffOn hb'.contMDiff.contMDiffOn)
    · exact contMDiffOn_univ.1 (contMDiffOn_heightMap
        ((Q.isTangleBand.loops.smooth _).comp contDiff_snd.contMDiff).contMDiffOn
        ha.contMDiff.contMDiffOn contMDiffOn_const)
  · induction i using Fin.addCases <;> simp only [Ψ, Fin.append_left, Fin.append_right]
    · exact contMDiffOn_heightMap ((P.isTangleBand.smooth _).comp
        contDiff_snd.contMDiff.contMDiffOn (fun p hp => hp.2))
        ha.contMDiff.contMDiffOn hb'.contMDiff.contMDiffOn
    · exact contMDiffOn_heightMap ((Q.isTangleBand.smooth _).comp
        contDiff_snd.contMDiff.contMDiffOn (fun p hp => hp.2))
        ha.contMDiff.contMDiffOn contMDiffOn_const
  · induction i using Fin.addCases <;> norm_num [T, Φ, w, stack]
  · induction i using Fin.addCases <;> norm_num [T, Ψ, w, stack]
  · simp [T, stack]
  refine StatedTangle.isIsotopic_of_support_eq ?_ fun p q e => ?_
  · rw [hT, Tangle.support_pushOpens sU, Tangle.support_pushOpens sV, hA.1, hB.1,
      image_preimage_eq_inter_range, image_preimage_eq_inter_range, ← inter_union_distrib_left]
    exact inter_eq_left.2 fun z _ => (hcov z.proj.1).imp mem_range_opensFramed_iff.2
      mem_range_opensFramed_iff.2
  · have hm : ((T.endPoint p).proj, T.state p) ∈ α.statedEnds := by
      have : ((T.endPoint p).proj, T.state p) ∈ T.statedEnds := ⟨p, rfl⟩
      rw [hTe, StatedTangle.statedEnds_pushOpens sU, StatedTangle.statedEnds_pushOpens sV, hA.2,
        hB.2] at this
      rcases this with this | this <;> exact image_preimage_subset _ _ this
    obtain ⟨q', hq'⟩ := hm
    obtain rfl : q' = q := α.endPoint_injective ((congrArg Prod.fst hq').trans e)
    exact congrArg Prod.snd hq'

end Canon.Skein

end
