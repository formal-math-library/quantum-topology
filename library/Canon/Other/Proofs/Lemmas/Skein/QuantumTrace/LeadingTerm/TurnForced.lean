import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.Proper
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.SegmentTimes
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.ForcedState
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleCount

/-!
# Negative signs propagate along arcs that turn one way

An arc of a diagram in normal position turns one way if in every piece the later end of each of
its segments is on the side after that of the earlier one, or in every piece on the side before.
Then its negative signs force the signs of all its segments to be negative. More generally a
negative end forces the segments between it and a time if the end nearer to it is chosen on each.

## Main results

* `Canon.IdealTriangulation.eq_of_side_succ`
* `Canon.SurfaceGluing.IsNormal.isForcedMinus_of_chosen`
* `Canon.SurfaceGluing.IsNormal.isForcedMinus_of_turn`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

/-- In an ideal triangle only one end of an arc is on the side after that of the other end. -/
lemma IdealTriangulation.eq_of_side_succ {P : MarkedSurface} (hP : P.IsIdealTriangle)
    (T : IdealTriangulation P) {ι : Type*} (e : ι × Bool → Fin T.numEdges) {i : ι} {b c : Bool}
    (hb : ∃ f n, T.side f (n + 1) = e (i, b) ∧ T.side f n = e (i, !b))
    (hc : ∃ f n, T.side f (n + 1) = e (i, c) ∧ T.side f n = e (i, !c)) : b = c := by
  obtain ⟨f, n, h₁, h₂⟩ := hc
  obtain ⟨f', n', h₁', h₂'⟩ := hb
  obtain ⟨hF, hinj⟩ := hP.numFaces_eq_one_and_side_injective T
  obtain rfl : f = f' := Fin.ext (by omega)
  by_contra hne
  have hbc : b = !c := by cases c <;> simpa using hne
  rw [hbc] at h₁'
  rw [hbc, Bool.not_not] at h₂'
  have e₁ := hinj f (h₁.trans h₂'.symm)
  have e₂ := hinj f (h₁'.trans h₂.symm)
  rw [← e₁] at e₂
  revert e₂
  generalize n = m
  revert m
  decide

namespace SurfaceGluing

open Skein

variable {S : MarkedSurface} {G : SurfaceGluing S} {Tp : ∀ k, IdealTriangulation (G.piece k)}

/-- A negative end of an arc forces the ends of the segments between it and a time to be
negative, if on each of these segments the end nearer to it is the chosen one. -/
theorem IsNormal.isForcedMinus_of_chosen {α : StatedTangle S.punctured}
    {β : ∀ k, Tangle (G.piece k).punctured} (hn : G.IsNormal Tp α.toTangle β)
    {i : Fin α.numArcs} {d : Bool} (hneg : α.state (i, d) = -1) {θ : ℝ}
    (b : ∀ k, Fin (β k).numArcs → Bool)
    (hchosen : ∀ k (j : Fin (β k).numArcs) (c : Bool) (t t' : ℝ),
      t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
      (α.arc i t).proj.1 = G.proj k ((β k).endPoint (j, c)).proj.1 →
      (α.arc i t').proj.1 = G.proj k ((β k).endPoint (j, !c)).proj.1 →
      (if d then t' < t ∧ θ ≤ t' else t < t' ∧ t' ≤ θ) → b k j = c)
    (k : Fin G.numPieces) (p : (β k).End) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hp : (α.arc i s).proj.1 = G.proj k ((β k).endPoint p).proj.1)
    (hθ : if d then θ ≤ s else s ≤ θ) : G.IsForcedMinus α β b k p := by
  classical
  have hemb := fun k => hn.isPreimage.isEmbeddedDiagram hn.isEmbeddedDiagram k
  -- times run towards the end from which the signs are passed on
  set σ : ℝ → ℝ := fun t => if d then t else 1 - t with hσdef
  have hσσ : ∀ t, σ (σ t) = t := fun t => by cases d <;> simp [σ]
  have hσI : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    cases d <;> simp [σ] <;> constructor <;> linarith [ht.1, ht.2]
  have hσc : Continuous σ := by
    cases d <;> simp only [σ, Bool.false_eq_true, if_false, if_true] <;> fun_prop
  have hσd : σ (endTime d) = 1 := by cases d <;> simp [σ, endTime]
  let over : ∀ k, (β k).End → ℝ → Prop := fun k p t =>
    t ∈ Icc (0 : ℝ) 1 ∧ (α.arc i t).proj.1 = G.proj k ((β k).endPoint p).proj.1
  have huniq : ∀ k p t t', over k p t → over k p t' → t = t' := fun k p t t' h h' =>
    (hn.isEmbeddedDiagram.2.2.2.2 i i t h.1 t' h'.1 (h.2.trans h'.2.symm)).2
  -- two ends over one point are glued
  have hglue : ∀ k p k' p', G.proj k ((β k).endPoint p).proj.1 =
      G.proj k' ((β k').endPoint p').proj.1 →
      G.thickProj k ((β k).endPoint p).proj = G.thickProj k' ((β k').endPoint p').proj :=
    fun k p k' p' e => hn.isEmbeddedDiagram.injOn_fst
      ⟨_, (hn.isPreimage k).subset ((β k).endPoint_mem_support p), rfl⟩
      ⟨_, (hn.isPreimage k').subset ((β k').endPoint_mem_support p'), rfl⟩ e
  let T₀ : Finset ℝ := insert 1 ((Finset.univ : Finset (Σ k, (β k).End)).image fun e =>
    if h : ∃ t, over e.1 e.2 t then σ h.choose else 1)
  have hT₀ : ∀ k p t, over k p t → σ t ∈ T₀ := fun k p t h => by
    refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨⟨k, p⟩, Finset.mem_univ _, ?_⟩)
    rw [dif_pos ⟨t, h⟩, huniq k p _ t (Exists.choose_spec (p := over k p) ⟨t, h⟩) h]
  have hle : ∀ x, (if d then θ ≤ x else x ≤ θ) ↔ σ θ ≤ σ x := fun x => by
    cases d <;> simp [σ]
    constructor <;> intro h <;> linarith
  by_contra hcon
  -- the last unforced end
  let bad : Finset (Σ k, (β k).End) := Finset.univ.filter fun e =>
    (∃ t, over e.1 e.2 t ∧ σ θ ≤ σ t) ∧ ¬G.IsForcedMinus α β b e.1 e.2
  have hτex : ∀ e ∈ bad, ∃ t, over e.1 e.2 t ∧ σ θ ≤ σ t := fun e he =>
    (Finset.mem_filter.1 he).2.1
  choose! τ hτ using hτex
  obtain ⟨⟨k, p⟩, he, hmax⟩ := bad.exists_max_image (fun e => σ (τ e))
    ⟨⟨k, p⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨s, ⟨hs, hp⟩, (hle s).1 hθ⟩, hcon⟩⟩
  obtain ⟨hov, hθt⟩ := hτ _ he
  set t := τ ⟨k, p⟩
  refine (Finset.mem_filter.1 he).2.2 ?_
  dsimp only at hov hθt ⊢
  rcases (hσI t hov.1).2.eq_or_lt with h1 | h1
  · -- a negative end of the arc
    have htd : t = endTime d := by rw [← hσσ t, h1, ← hσd, hσσ]
    refine .boundary (q := (i, d)) ?_ hneg
    exact hn.isEmbeddedDiagram.injOn_fst
      ⟨_, (hn.isPreimage k).subset ((β k).endPoint_mem_support p), rfl⟩
      ⟨_, α.endPoint_mem_support (i, d), rfl⟩ (hov.2.symm.trans (by rw [htd]; rfl))
  -- a point just after the end
  set L := T₀.filter (σ t < ·) with hL
  have hL' : L.Nonempty := ⟨1, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, h1⟩⟩
  set μ := L.min' hL'
  have hμ : σ t < μ := (Finset.mem_filter.1 (L.min'_mem hL')).2
  have hμ1 : μ ≤ 1 := L.min'_le 1 (Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, h1⟩)
  set y := (σ t + μ) / 2 with hy
  have hyt : σ t < y := by linarith
  have hyμ : y < μ := by linarith
  have hno : ∀ k p u, over k p u → σ u ≠ y := fun k p u h e => by
    have := L.min'_le (σ u) (Finset.mem_filter.2 ⟨hT₀ k p u h, e.symm ▸ hyt⟩)
    linarith
  have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [(hσI t hov.1).1], by linarith⟩
  -- a segment runs through it
  obtain ⟨⟨k', z⟩, hz⟩ := G.isQuotientMap.surjective (α.arc i (σ y)).proj.1
  obtain ⟨q, hq, hqw⟩ := exists_framedProj_eq_over (α.arc i (σ y)) k' z hz
  have hqs : q ∈ (β k').support := (hn.isPreimage k').symm.subset
    (show G.framedProj k' q ∈ α.support from
      hqw ▸ .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ (hσI y hyI)⟩))
  rcases hqs with hqs | hqs
  · obtain ⟨l, -⟩ := mem_iUnion.1 hqs
    exact (Fin.cast (hn.numLoops_eq k') l).elim0
  obtain ⟨j, v, hv, hvq⟩ := mem_iUnion.1 hqs
  have hyv : (α.arc i (σ y)).proj.1 = G.proj k' ((β k').arc j v).proj.1 := by
    rw [hvq, show q.proj.1 = z from congrArg Prod.fst hq]; exact hz.symm
  have hv' : v ∈ Ioo (0 : ℝ) 1 := (Tangle.exists_endTime_eq hv).resolve_right fun ⟨c, hc⟩ =>
    hno k' (j, c) (σ y) ⟨hσI y hyI, by rw [hyv, ← hc]; rfl⟩ (hσσ y)
  -- its times
  obtain ⟨ρ, hρc, hρ', -⟩ := hn.exists_segmentTimes hv (j := j) ⟨σ y, hσI y hyI, hyv⟩
  have hρ := fun u hu => (hρ' u hu).1
  have hρe := fun u hu => (hρ' u hu).2
  -- no inner point has the place of another point of a piece
  have hinner : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ (k'' : Fin G.numPieces) (x : (G.piece k'').punctured),
      G.proj k'' x = G.proj k' ((β k').arc j u).proj.1 →
      (⟨k', ((β k').arc j u).proj.1⟩ : Σ l, (G.piece l).punctured) = ⟨k'', x⟩ :=
    fun u hu k'' x e => G.eq_of_proj_eq e.symm
      (G.proj_mem_offCut_of_isInteriorPoint ((β k').isTangleBand.arc_interior j u hu))
  have hinj : InjOn (fun u => σ (ρ u)) (Ioo 0 1) := fun u hu w hw e => by
    have e' : ρ u = ρ w := by rw [← hσσ (ρ u), show σ (ρ u) = σ (ρ w) from e, hσσ]
    have := hinner u hu k' ((β k').arc j w).proj.1 (by
      rw [← hρe u (Ioo_subset_Icc_self hu), ← hρe w (Ioo_subset_Icc_self hw), e'])
    exact ((hemb k').2.2.2.2 j j u (Ioo_subset_Icc_self hu) w (Ioo_subset_Icc_self hw)
      (eq_of_heq (Sigma.mk.inj this).2)).2
  have hne : ∀ u ∈ Ioo (0 : ℝ) 1, σ (ρ u) ≠ σ t := fun u hu e => by
    have e' : ρ u = t := by rw [← hσσ (ρ u), e, hσσ]
    have hx := hinner u hu k ((β k).endPoint p).proj.1
      (by rw [← hov.2, ← hρe u (Ioo_subset_Icc_self hu), e'])
    obtain ⟨rfl, hx⟩ := Sigma.mk.inj hx
    have := eq_of_heq hx
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      ((β k').isTangleBand.arc_interior j u hu)
      (this ▸ (β k').isTangleBand.end_boundary p.1 p.2)
  have hρv : σ (ρ v) = y := by
    have := (hn.isEmbeddedDiagram.2.2.2.2 i i _ (hρ v hv) _ (hσI y hyI)
      ((hρe v hv).trans hyv.symm)).2
    rw [this, hσσ]
  have hσρc : ContinuousOn (fun u => σ (ρ u)) (Icc 0 1) := hσc.comp_continuousOn hρc
  have hge : ∀ u ∈ Icc (0 : ℝ) 1, σ t ≤ σ (ρ u) := by
    have hpos : ∀ u ∈ Ioo (0 : ℝ) 1, σ t ≤ σ (ρ u) := fun u hu => by
      by_contra h
      obtain ⟨w, hw, e⟩ := isPreconnected_Ioo.intermediate_value hu hv'
        (hσρc.mono Ioo_subset_Icc_self)
        (show σ t ∈ Icc (σ (ρ u)) (σ (ρ v)) from ⟨(not_le.1 h).le, hρv.symm ▸ hyt.le⟩)
      exact hne w hw e
    intro u hu
    exact le_on_closure hpos continuousOn_const
      (by rwa [closure_Ioo zero_ne_one]) (by rwa [closure_Ioo zero_ne_one])
  have hover : ∀ c, over k' (j, c) (ρ (endTime c)) := fun c =>
    ⟨hρ _ (endTime_mem c), hρe _ (endTime_mem c)⟩
  have hside : ∀ c, σ (ρ (endTime c)) = σ t ∨ y < σ (ρ (endTime c)) := fun c =>
    (hge _ (endTime_mem c)).eq_or_lt.imp Eq.symm fun h => lt_of_lt_of_le hyμ
      (L.min'_le _ (Finset.mem_filter.2 ⟨hT₀ _ _ _ (hover c), h⟩))
  obtain ⟨c, hct, hcy⟩ :
      ∃ c, σ (ρ (endTime c)) = σ t ∧ y < σ (ρ (endTime (!c))) := by
    obtain ⟨h₁, h₂⟩ := lt_or_gt_of_injOn_Ioo hσρc hinj hv'
    simp only [hρv] at h₁ h₂
    rcases hside false with a | a <;> rcases hside true with a' | a'
    · exact absurd ⟨a ▸ hyt, a' ▸ hyt⟩ h₂
    · exact ⟨false, a, a'⟩
    · exact ⟨true, a', a⟩
    · exact absurd ⟨a, a'⟩ h₁
  have hforced : G.IsForcedMinus α β b k' (j, !c) := by
    by_contra hnf
    have hmem : (⟨k', (j, !c)⟩ : Σ k, (β k).End) ∈ bad :=
      Finset.mem_filter.2
        ⟨Finset.mem_univ _, ⟨_, hover (!c), hθt.trans (hyt.trans hcy).le⟩, hnf⟩
    have := hmax _ hmem
    rw [huniq k' (j, !c) _ _ (hτ _ hmem).1 (hover (!c))] at this
    exact not_lt.2 this (hyt.trans hcy)
  -- the later end is the chosen one
  have hbj : b k' j = !c := by
    have hlt : σ (ρ (endTime c)) < σ (ρ (endTime (!c))) := hct ▸ hyt.trans hcy
    have hθc : σ θ ≤ σ (ρ (endTime c)) := hct ▸ hθt
    refine hchosen k' j (!c) (ρ (endTime (!c))) (ρ (endTime c)) (hover (!c)).1 (hover c).1
      (hover (!c)).2 (by rw [Bool.not_not]; exact (hover c).2) ?_
    cases d <;> simp [σ] at hlt hθc ⊢ <;> exact ⟨by linarith, by linarith⟩
  have hcross : G.IsForcedMinus α β b k' (j, c) := by
    have := SurfaceGluing.IsForcedMinus.across (i := j)
      (show G.IsForcedMinus α β b k' (j, b k' j) by
      rw [hbj]; exact hforced)
    rwa [hbj, Bool.not_not] at this
  refine hcross.glue (hglue _ _ _ _ ?_)
  rw [← (hover c).2, ← hov.2, show ρ (endTime c) = t by rw [← hσσ (ρ _), hct, hσσ]]

/-- If the segments of an arc with two negative ends turn one way, all their ends are forced to
be negative, for the chosen ends on the sides after those of the other ends. -/
theorem IsNormal.isForcedMinus_of_turn (hpiece : ∀ k, (G.piece k).IsIdealTriangle)
    {α : StatedTangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured}
    (hn : G.IsNormal Tp α.toTangle β) {i : Fin α.numArcs} (hneg : ∀ c, α.state (i, c) = -1)
    (hturn : ∃ d : Bool, ∀ k (j : Fin (β k).numArcs) (c : Bool) (t t'' : ℝ),
      t ∈ Icc (0 : ℝ) 1 → t'' ∈ Icc (0 : ℝ) 1 →
      (α.arc i t).proj.1 = G.proj k ((β k).endPoint (j, c)).proj.1 →
      (α.arc i t'').proj.1 = G.proj k ((β k).endPoint (j, !c)).proj.1 → t'' < t →
      ∃ f n, (Tp k).side f (n + 1) = (Tp k).endEdge (β k) (j, if d then c else !c) ∧
        (Tp k).side f n = (Tp k).endEdge (β k) (j, if d then !c else c))
    (b : ∀ k, Fin (β k).numArcs → Bool)
    (hb : ∀ k j, ∃ f n, (Tp k).side f (n + 1) = (Tp k).endEdge (β k) (j, b k j) ∧
      (Tp k).side f n = (Tp k).endEdge (β k) (j, !b k j))
    (k : Fin G.numPieces) (p : (β k).End)
    (hp : G.proj k ((β k).endPoint p).proj.1 ∈ (fun t => (α.arc i t).proj.1) '' Icc 0 1) :
    G.IsForcedMinus α β b k p := by
  obtain ⟨d, hd⟩ := hturn
  obtain ⟨t, ht, e⟩ := hp
  refine hn.isForcedMinus_of_chosen (θ := endTime (!d)) (hneg d) b ?_ k p ht e ?_
  · intro k j c t t' ht ht' e e' h
    refine IdealTriangulation.eq_of_side_succ (hpiece k) (Tp k) _ (hb k j) ?_
    cases d
    · simp only [Bool.false_eq_true, if_false] at h
      simpa using hd k j (!c) t' t ht' ht e' (by rw [Bool.not_not]; exact e) h.1
    · simp only [if_true] at h
      simpa using hd k j c t t' ht ht' e e' h.1
  · cases d <;> simp [endTime, ht.1, ht.2]

end SurfaceGluing

end Canon
