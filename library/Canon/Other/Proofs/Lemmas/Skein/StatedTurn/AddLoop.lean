import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Family
import Canon.Other.Proofs.Skein.FramedLink

/-!
# A loop beside a stated tangle

A framed loop over the interior of the surface that misses a stated tangle may be added to it, and
a family of such loops gives an isotopy of the tangles with the loop added.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The strands of a tangle and one more loop. -/
def withLoop (T : StatedTangle F) (γ : ℝ → FramedPoint F) :
    Strands F (T.numLoops + 1) T.numArcs :=
  Sum.elim (Fin.append T.loop fun _ => γ) T.arc

/-- A framed loop over the interior that misses a tangle makes a tangle with it. -/
lemma isTangle_withLoop (T : StatedTangle F) {γ : ℝ → FramedPoint F}
    (hband : IsFramedLinkBand fun (_ : Fin 1) => γ)
    (hh : ∀ t, (γ t).height ∈ Ioo (0 : ℝ) 1) (hi : ∀ t, (𝓡∂ 2).IsInteriorPoint (γ t).proj.1)
    (hd : ∀ t, (γ t).proj ∉ T.image) : IsTangle (T.withLoop γ) := by
  have hT := T.isTangleBand
  have hl : ∀ i t, (T.loop i t).proj ∈ T.image := fun i t =>
    mem_image_of_mem _ (.inl (mem_iUnion.2 ⟨i, mem_range_self t⟩))
  have ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).proj ∈ T.image := fun i t ht =>
    mem_image_of_mem _ (.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩))
  refine
    { loops := ((⟨_, T.loop, hT.loops⟩ : FramedLink thickeningModel (F × ℝ)).union
        ⟨1, fun _ => γ, hband⟩ (Set.disjoint_left.2 fun x hx hx' => ?_)).isFramedLinkBand
      smooth := hT.smooth
      injective := hT.injective
      disjoint := fun i j s t ht e => ?_
      loop_height := fun i t => ?_
      arc_height := hT.arc_height
      loop_interior := fun i t => ?_
      arc_interior := hT.arc_interior
      end_boundary := hT.end_boundary
      transverse := hT.transverse
      independent := hT.independent
      vertical := hT.vertical
      heights_ne := hT.heights_ne }
  · obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    obtain ⟨j, u, e⟩ := FramedLink.mem_image.1 hx'
    exact hd u (show (γ u).proj ∈ T.image from (show (γ u).proj = _ from e) ▸ hl i t)
  · simp only [withLoop, Sum.elim_inl, Sum.elim_inr] at e
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left] at e; exact hT.disjoint i j s t ht e
    | right i => rw [Fin.append_right] at e; exact hd s (e ▸ ha j t ht)
  · simp only [withLoop, Sum.elim_inl]
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hT.loop_height i t
    | right i => rw [Fin.append_right]; exact hh t
  · simp only [withLoop, Sum.elim_inl]
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hT.loop_interior i t
    | right i => rw [Fin.append_right]; exact hi t

/-- The framed points and signed ends of a tangle with a loop added. -/
lemma support_withLoop (T : StatedTangle F) {γ : ℝ → FramedPoint F}
    (h : IsTangle (T.withLoop γ)) : (ofStrands (T.withLoop γ) h T.state).support =
      T.support ∪ range γ ∧ (ofStrands (T.withLoop γ) h T.state).statedEnds = T.statedEnds := by
  refine ⟨Set.ext fun x => ⟨?_, ?_⟩, rfl⟩
  · rintro (hx | hx)
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      induction i using Fin.addCases with
      | left i => exact .inl (.inl (mem_iUnion.2 ⟨i, t, by simp [ofStrands, withLoop]⟩))
      | right i => exact .inr ⟨t, by simp [ofStrands, withLoop]⟩
    · exact .inl (.inr hx)
  · rintro ((hx | hx) | ⟨t, rfl⟩)
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact .inl (mem_iUnion.2 ⟨Fin.castAdd 1 i, t, by simp [ofStrands, withLoop]⟩)
    · exact .inr hx
    · exact .inl (mem_iUnion.2 ⟨Fin.natAdd T.numLoops 0, t, by simp [ofStrands, withLoop]⟩)

/-- A family of loops beside a tangle gives isotopic tangles. -/
theorem exists_isIsotopic_addLoop (T : StatedTangle F) {ℓ : ℝ × ℝ → FramedPoint F}
    (hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ ℓ)
    (hband : ∀ s, IsFramedLinkBand fun (_ : Fin 1) t => ℓ (s, t))
    (hh : ∀ s t, (ℓ (s, t)).height ∈ Ioo (0 : ℝ) 1)
    (hi : ∀ s t, (𝓡∂ 2).IsInteriorPoint (ℓ (s, t)).proj.1)
    (hd : ∀ s t, (ℓ (s, t)).proj ∉ T.image) :
    ∃ α β : StatedTangle F,
      α.support = T.support ∪ range (fun t => ℓ (0, t)) ∧ α.statedEnds = T.statedEnds ∧
      β.support = T.support ∪ range (fun t => ℓ (1, t)) ∧ β.statedEnds = T.statedEnds ∧
      α.IsIsotopic β := by
  have hT : ∀ s, IsTangle (T.withLoop fun t => ℓ (s, t)) := fun s =>
    T.isTangle_withLoop (hband s) (hh s) (hi s) (hd s)
  refine ⟨_, _, (T.support_withLoop (hT 0)).1, (T.support_withLoop (hT 0)).2,
    (T.support_withLoop (hT 1)).1, (T.support_withLoop (hT 1)).2,
    isIsotopic_ofStrands_stages T.state (fun c p => T.withLoop (fun t => ℓ (p.1, t)) c p.2)
      (fun c => ?_) hT⟩
  rcases c with i | i
  · induction i using Fin.addCases with
    | left i =>
      simp only [withLoop, Sum.elim_inl, Fin.append_left]
      exact ((T.isTangleBand.loops.smooth i).comp contDiff_snd.contMDiff).contMDiffOn
    | right i =>
      simp only [withLoop, Sum.elim_inl, Fin.append_right]
      exact hs.contMDiffOn
  · exact (T.isTangleBand.smooth i).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2

end Canon.Skein.StatedTangle

end
