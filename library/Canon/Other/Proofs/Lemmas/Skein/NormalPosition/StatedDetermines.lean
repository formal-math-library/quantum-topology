import Canon.Other.Proofs.Lemmas.Skein.HomotopicArcs
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.CrossingDetermines
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.SegmentTimes

/-!
# Crossing numbers and signs determine a normal stated diagram

An arc over the shadow of an arc of an embedded diagram is homotopic to it. So positively ordered
normal stated diagrams with equal crossing numbers are isotopic when homotopic arcs have equal
signs.

## Main results

* `Canon.Skein.Tangle.areHomotopicArcs_of_mapsTo`
* `Canon.SurfaceGluing.IsNormal.isIsotopic_stated_of_crossingCount_eq`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open Skein

variable {S : MarkedSurface}

/-- An arc whose shadow lies in that of an arc of another embedded diagram is homotopic to it. -/
lemma Skein.Tangle.areHomotopicArcs_of_mapsTo {α α' : Tangle S.punctured}
    (hα : α.IsEmbeddedDiagram) (hα' : α'.IsEmbeddedDiagram) {i : Fin α.numArcs}
    {j : Fin α'.numArcs}
    (h : ∀ t ∈ Icc (0 : ℝ) 1,
      (α.arc i t).proj.1 ∈ (fun u => (α'.arc j u).proj.1) '' Icc 0 1) :
    α.AreHomotopicArcs i α' j := by
  have hcont : Continuous fun z : FramedPoint S.punctured => z.proj.1 :=
    continuous_fst.comp (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ)
      (TangentSpace thickeningModel : S.punctured × ℝ → Type _))
  choose! ρ hρ hρe using h
  replace hρe : ∀ t ∈ Icc (0 : ℝ) 1, (α'.arc j (ρ t)).proj.1 = (α.arc i t).proj.1 := hρe
  have hρc : ContinuousOn ρ (Icc 0 1) := hα'.continuousOn_lift_arc
    (hcont.comp_continuousOn (α.isTangleBand.smooth i).continuousOn) hρ hρe
  have hend : ∀ b, ρ (endTime b) = 0 ∨ ρ (endTime b) = 1 := fun b => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (hρ _ (endTime_mem b)) with h | h | h
    · exact .inl h
    · exact .inr h
    refine absurd ?_ (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (α'.isTangleBand.arc_interior j _ h))
    rw [hρe _ (endTime_mem b)]
    exact α.isTangleBand.end_boundary i b
  have hne : ρ (endTime false) ≠ ρ (endTime true) := fun e => by
    have := (hα.2.2.2.2 i i _ (endTime_mem false) _ (endTime_mem true)
      (by rw [← hρe _ (endTime_mem false), ← hρe _ (endTime_mem true), e])).2
    simp [endTime] at this
  -- the straight change of parameter
  set r : Bool := decide (ρ (endTime false) = 1) with hr
  set σ : ℝ → ℝ := fun t => if r then 1 - t else t with hσdef
  have hσe : ∀ b, σ (endTime b) = ρ (endTime b) := by
    have h0 := hend false
    have h1 := hend true
    rintro (_ | _) <;> rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    all_goals first
      | exact absurd (h0.trans h1.symm) hne
      | (simp only [endTime, cond_false, cond_true] at h0 h1; simp [hσdef, hr, endTime, h0, h1])
  have hσI : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    cases hr' : r <;> simp only [hσdef, hr', Bool.false_eq_true, if_false, if_true]
    exacts [ht, ⟨by linarith [ht.2], by linarith [ht.1]⟩]
  have hσc : Continuous σ := by
    cases hr' : r <;> simp only [hσdef, hr', Bool.false_eq_true, if_false, if_true] <;> fun_prop
  have hK : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (1 - q.1) * ρ q.2 + q.1 * σ q.2 ∈ Icc (0 : ℝ) 1 := fun q hq =>
    convex_Icc (0 : ℝ) 1 (hρ _ hq.2) (hσI _ hq.2) (by linarith [hq.1.2]) hq.1.1 (by ring)
  refine ⟨r, fun q => (α'.arc j ((1 - q.1) * ρ q.2 + q.1 * σ q.2)).proj.1,
    (hcont.comp_continuousOn (α'.isTangleBand.smooth j).continuousOn).comp
      (((continuous_const.sub continuous_fst).continuousOn.mul
        (hρc.comp continuous_snd.continuousOn fun q hq => hq.2)).add
        (continuous_fst.mul (hσc.comp continuous_snd)).continuousOn) hK,
    fun t ht => ?_, fun t _ => ?_, fun b s hs => ?_⟩
  · simpa using hρe t ht
  · simp [hσdef]
  · dsimp only
    rw [hσe b, show (1 - s) * ρ (endTime b) + s * ρ (endTime b) = ρ (endTime b) by ring,
      hρe _ (endTime_mem b)]
    exact α.isTangleBand.end_boundary i b

/-- A motion gives a homotopy of an arc to its image. -/
lemma Skein.Tangle.areHomotopicArcs_map {α : Tangle S.punctured}
    {Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun q : ℝ × S.punctured => Φ q.1 q.2)
    (h0 : ∀ x, Φ 0 x = x) (i : Fin α.numArcs) : α.AreHomotopicArcs i (α.map (Φ 1)) i := by
  have hcont : Continuous fun z : FramedPoint S.punctured => z.proj.1 :=
    continuous_fst.comp (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ)
      (TangentSpace thickeningModel : S.punctured × ℝ → Type _))
  refine ⟨false, fun q => Φ q.1 (α.arc i q.2).proj.1, hΦ.continuous.comp_continuousOn
    (continuous_fst.continuousOn.prodMk ((hcont.comp_continuousOn
      (α.isTangleBand.smooth i).continuousOn).comp continuous_snd.continuousOn fun q hq => hq.2)),
    fun t _ => h0 _, fun t _ => rfl, fun b s _ => (α.map (Φ s)).isTangleBand.end_boundary i b⟩

namespace SurfaceGluing

variable {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  {α α' : StatedTangle S.punctured} {β β' : ∀ k, Tangle (G.piece k).punctured}

/-- Positively ordered normal stated diagrams with equal crossing numbers are isotopic when
homotopic arcs have equal signs at all ends. -/
theorem IsNormal.isIsotopic_stated_of_crossingCount_eq
    (htri : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π)
    (hb : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x)
    (h : G.IsNormal Tp α.toTangle β) (h' : G.IsNormal Tp α'.toTangle β')
    (hp : α.toTangle.IsPositivelyOrdered) (hp' : α'.toTangle.IsPositivelyOrdered)
    (hc : T.crossingCount α.toTangle = T.crossingCount α'.toTangle)
    (hs : ∀ i i', α.toTangle.AreHomotopicArcs i α'.toTangle i' →
      ∀ b b', α'.state (i', b') = α.state (i, b)) :
    α.IsIsotopic α' := by
  have := S.secondCountableTopology_carrier
  have : LocallyCompactSpace S.punctured := S.punctured.isOpen.locallyCompactSpace
  obtain ⟨Φ, hΦ, h0, h1, -, -⟩ := (h.isNormalSystem htri hG).exists_motion
    (h'.isNormalSystem htri hG)
    fun e => by rw [ncard_shadow_inter_inner, ncard_shadow_inter_inner, hc]
  have hd := h.isEmbeddedDiagram
  have hd' := h'.isEmbeddedDiagram
  have hinj : Injective fun p : α.End => (α.endPoint p).proj.1 := fun p q e =>
    α.endPoint_injective (hd.proj_eq (p := α.toTangle.endParam p) (q := α.toTangle.endParam q) e)
  have hq := hp.map_family hb hinj hΦ h0
  refine .trans _ (α.map (Φ 1)) _ (StatedTangle.isIsotopic_map_family hΦ h0 α) ?_
  have himg : Prod.fst '' (α.toTangle.map (Φ 1)).image = Prod.fst '' α'.toTangle.image := by
    rw [← h1]
    show Prod.fst '' (_ '' (α.map (Φ 1)).support) = _
    rw [StatedTangle.support_map]
    ext z
    simp only [Tangle.image, image_image, proj_framedMap, mem_image]
  refine StatedTangle.isIsotopic_of_shadow_eq (hd.map (Φ 1)) hd' himg (fun p q e => ?_)
    fun p p' q q' e e' hse hlt => ?_
  · refine hs p.1 q.1 ((Tangle.areHomotopicArcs_map (α := α.toTangle) hΦ h0 p.1).trans
      (Tangle.areHomotopicArcs_of_mapsTo (hd.map (Φ 1)) hd' fun t ht => ?_)) p.2 q.2
    exact mem_arc_of_path hd' isPreconnected_Icc
      ((continuous_fst.comp (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ)
        (TangentSpace thickeningModel : S.punctured × ℝ → Type _))).comp_continuousOn
          ((α.toTangle.map (Φ 1)).isTangleBand.smooth p.1).continuousOn)
      (fun u hu => himg.subset ⟨_, ⟨_, .inr (mem_iUnion.2 ⟨p.1, mem_image_of_mem _ hu⟩), rfl⟩,
        rfl⟩) (endTime_mem p.2) ⟨endTime q.2, endTime_mem _, e.symm⟩ t ht
  have hne : ((α.map (Φ 1)).endPoint p).proj.1 ≠ ((α.map (Φ 1)).endPoint p').proj.1 := fun he =>
    lt_irrefl _ ((hinj ((Φ 1).injective he)) ▸ hlt)
  refine (boundaryPrecedes_or hse hne).elim (fun hpr => hp' q q' ?_)
    fun hpr => absurd hlt (hq p' p hpr).le.not_gt
  rwa [← e, ← e']

end SurfaceGluing

end Canon

end
