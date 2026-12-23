import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.Proper
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Reheight

/-!
# The times of the segments of a normal diagram

A segment of a diagram in normal position over an arc runs over an interval of the times of the
arc, between those of its two ends, and the open intervals of different segments are disjoint.

## Main results

* `Canon.SurfaceGluing.IsNormal.exists_segmentTimes`
* `Canon.SurfaceGluing.IsNormal.eq_of_mem_uIoo_times`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

/-- A continuous function on an interval that takes no value twice inside is on one side of an
inner value at each of the two ends. -/
lemma lt_or_gt_of_injOn_Ioo {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hi : InjOn f (Ioo 0 1)) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    ¬(f v < f 0 ∧ f v < f 1) ∧ ¬(f 0 < f v ∧ f 1 < f v) := by
  have key : ∀ y, y ∈ Ioo (f v) (f 0) ∪ Ioo (f 0) (f v) → y ∈ Ioo (f v) (f 1) ∪ Ioo (f 1) (f v) →
      False := fun y h₀ h₁ => by
    obtain ⟨a, ha, hay⟩ : ∃ a ∈ Ioo 0 v, f a = y := by
      rcases h₀ with h₀ | h₀
      · exact intermediate_value_Ioo' hv.1.le (hf.mono (Icc_subset_Icc_right hv.2.le)) h₀
      · exact intermediate_value_Ioo hv.1.le (hf.mono (Icc_subset_Icc_right hv.2.le)) h₀
    obtain ⟨b, hb, hby⟩ : ∃ b ∈ Ioo v 1, f b = y := by
      rcases h₁ with h₁ | h₁
      · exact intermediate_value_Ioo hv.2.le (hf.mono (Icc_subset_Icc_left hv.1.le)) h₁
      · exact intermediate_value_Ioo' hv.2.le (hf.mono (Icc_subset_Icc_left hv.1.le)) h₁
    have := hi ⟨ha.1, ha.2.trans hv.2⟩ ⟨hv.1.trans hb.1, hb.2⟩ (hay.trans hby.symm)
    linarith [ha.2, hb.1]
  constructor <;> rintro ⟨h₀, h₁⟩
  · exact key ((f v + min (f 0) (f 1)) / 2)
      (.inl ⟨by linarith [lt_min h₀ h₁], by linarith [min_le_left (f 0) (f 1)]⟩)
      (.inl ⟨by linarith [lt_min h₀ h₁], by linarith [min_le_right (f 0) (f 1)]⟩)
  · exact key ((f v + max (f 0) (f 1)) / 2)
      (.inr ⟨by linarith [le_max_left (f 0) (f 1)], by linarith [max_lt h₀ h₁]⟩)
      (.inr ⟨by linarith [le_max_right (f 0) (f 1)], by linarith [max_lt h₀ h₁]⟩)

/-- The times along an arc of the points of a path in its shadow are continuous. -/
lemma Skein.Tangle.IsEmbeddedDiagram.continuousOn_lift_arc {S : MarkedSurface}
    {α : Skein.Tangle S.punctured} (hα : α.IsEmbeddedDiagram) {i : Fin α.numArcs} {s : Set ℝ}
    {g : ℝ → S.punctured} (hg : ContinuousOn g s) {ρ : ℝ → ℝ}
    (hρ : ∀ u ∈ s, ρ u ∈ Icc (0 : ℝ) 1) (hρe : ∀ u ∈ s, (α.arc i (ρ u)).proj.1 = g u) :
    ContinuousOn ρ s := by
  have hScont : Continuous fun z : Skein.FramedPoint S.punctured => z.proj.1 :=
    continuous_fst.comp (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ)
      (TangentSpace Skein.thickeningModel : S.punctured × ℝ → Type _))
  let a : Icc (0 : ℝ) 1 → S.punctured := fun u => (α.arc i u).proj.1
  have ha : Topology.IsEmbedding a :=
    (Continuous.isClosedEmbedding (hScont.comp (α.isTangleBand.smooth i).continuousOn.domRestrict)
      fun u w e => Subtype.ext (hα.2.2.2.2 i i u u.2 w w.2 e).2).isEmbedding
  rw [continuousOn_iff_continuous_domRestrict] at hg ⊢
  have hρ' : Continuous fun u : s => (⟨ρ u, hρ u u.2⟩ : Icc (0 : ℝ) 1) :=
    ha.continuous_iff.2 (hg.congr fun u => (hρe u u.2).symm)
  exact continuous_subtype_val.comp hρ'

namespace SurfaceGluing

open Skein

variable {S : MarkedSurface} {G : SurfaceGluing S} {Tp : ∀ k, IdealTriangulation (G.piece k)}

/-- A path in the shadow of an embedded diagram that meets an arc stays on it. -/
lemma mem_arc_of_path {α : Tangle S.punctured} (hα : α.IsEmbeddedDiagram) {s : Set ℝ}
    (hs : IsPreconnected s) {g : ℝ → S.punctured} (hg : ContinuousOn g s)
    (hsub : ∀ u ∈ s, g u ∈ Prod.fst '' α.image) {i : Fin α.numArcs} {u₀ : ℝ} (hu₀ : u₀ ∈ s)
    (hu₀i : g u₀ ∈ (fun t => (α.arc i t).proj.1) '' Icc 0 1) :
    ∀ u ∈ s, g u ∈ (fun t => (α.arc i t).proj.1) '' Icc 0 1 := by
  set A : Fin α.numArcs → Set S.punctured := fun j => (fun t => (α.arc j t).proj.1) '' Icc 0 1
  set B : Fin α.numLoops → Set S.punctured := fun j => range fun t => (α.loop j t).proj.1
  have hcont : Continuous fun z : FramedPoint S.punctured => z.proj.1 :=
    continuous_fst.comp (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ)
      (TangentSpace thickeningModel : S.punctured × ℝ → Type _))
  have hA : ∀ j, IsClosed (A j) := fun j => (isCompact_Icc.image_of_continuousOn
    (hcont.comp_continuousOn (α.isTangleBand.smooth j).continuousOn)).isClosed
  have hB : ∀ j, IsClosed (B j) := fun j => by
    have hp : Function.Periodic (fun t => (α.loop j t).proj.1) 1 := fun t =>
      congrArg (fun z : FramedPoint S.punctured => z.proj.1) (α.isTangleBand.loops.periodic j t)
    rw [show B j = (fun t => (α.loop j t).proj.1) '' Icc 0 (0 + 1) from
      (hp.image_Icc one_pos 0).symm]
    exact (isCompact_Icc.image (hcont.comp (α.isTangleBand.loops.smooth j).continuous)).isClosed
  set C := (⋃ j ∈ ({i}ᶜ : Set (Fin α.numArcs)), A j) ∪ ⋃ j, B j
  have hC : IsClosed C :=
    ((toFinite _).isClosed_biUnion fun j _ => hA j).union (isClosed_iUnion_of_finite hB)
  have hcov : ∀ v ∈ s, g v ∈ A i ∪ C := fun v hv => by
    obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := hsub v hv
    rcases hw with hw | hw
    · obtain ⟨l, t, rfl⟩ := mem_iUnion.1 hw
      exact .inr (.inr (mem_iUnion.2 ⟨l, t, e⟩))
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hw
      by_cases hji : j = i
      · exact .inl (hji ▸ ⟨t, ht, e⟩)
      · exact .inr (.inl (mem_iUnion₂.2 ⟨j, hji, t, ht, e⟩))
  intro u hu
  refine (hcov u hu).resolve_right fun hu' => ?_
  obtain ⟨_, -, ⟨a, ha, rfl⟩, hy⟩ := isPreconnected_closed_iff.1 (hs.image g hg) _ _ (hA i) hC
    (fun y hy => by obtain ⟨v, hv, rfl⟩ := hy; exact hcov v hv)
    ⟨_, ⟨u₀, hu₀, rfl⟩, hu₀i⟩ ⟨_, ⟨u, hu, rfl⟩, hu'⟩
  rcases hy with hy | hy
  · obtain ⟨j, hji, c, hc, e⟩ := mem_iUnion₂.1 hy
    exact hji (hα.2.2.2.2 j i c hc a ha e).1
  · obtain ⟨j, c, e⟩ := mem_iUnion.1 hy
    exact hα.2.2.2.1 j i c a ha e

/-- An inner point of a segment lies under no other point of a segment. -/
lemma IsNormal.eq_of_proj_eq_of_mem_Ioo {α : Tangle S.punctured}
    {β : ∀ k, Tangle (G.piece k).punctured} (hn : G.IsNormal Tp α β) {k k' : Fin G.numPieces}
    {j : Fin (β k).numArcs} {j' : Fin (β k').numArcs} {u u' : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hu' : u' ∈ Icc (0 : ℝ) 1)
    (e : G.proj k ((β k).arc j u).proj.1 = G.proj k' ((β k').arc j' u').proj.1) :
    (⟨k, j⟩ : Σ l, Fin (β l).numArcs) = ⟨k', j'⟩ ∧ u = u' := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj (G.eq_of_proj_eq e
    (G.proj_mem_offCut_of_isInteriorPoint ((β k).isTangleBand.arc_interior j u hu)))
  obtain ⟨rfl, rfl⟩ := (hn.isPreimage.isEmbeddedDiagram hn.isEmbeddedDiagram k).2.2.2.2 j j' u
    (Ioo_subset_Icc_self hu) u' hu' (eq_of_heq h)
  exact ⟨rfl, rfl⟩

/-- A segment with one point over an arc runs over it, an inner point at a time strictly between
those of its ends. -/
theorem IsNormal.exists_segmentTimes {α : Tangle S.punctured}
    {β : ∀ k, Tangle (G.piece k).punctured} (hn : G.IsNormal Tp α β) {k : Fin G.numPieces}
    {j : Fin (β k).numArcs} {i : Fin α.numArcs} {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    (h : G.proj k ((β k).arc j u₀).proj.1 ∈ (fun t => (α.arc i t).proj.1) '' Icc 0 1) :
    ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Icc 0 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ρ u ∈ Icc (0 : ℝ) 1 ∧
        (α.arc i (ρ u)).proj.1 = G.proj k ((β k).arc j u).proj.1) ∧
      ∀ v ∈ Ioo (0 : ℝ) 1, ρ 0 < ρ v ∧ ρ v < ρ 1 ∨ ρ 1 < ρ v ∧ ρ v < ρ 0 := by
  have hcont : Continuous fun z : FramedPoint (G.piece k).punctured => z.proj.1 :=
    continuous_fst.comp (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ)
      (TangentSpace thickeningModel : (G.piece k).punctured × ℝ → Type _))
  have hgc : ContinuousOn (fun u => G.proj k ((β k).arc j u).proj.1) (Icc 0 1) :=
    (G.proj_contMDiff k).continuous.comp_continuousOn
      (hcont.comp_continuousOn ((β k).isTangleBand.smooth j).continuousOn)
  have hgi := mem_arc_of_path hn.isEmbeddedDiagram isPreconnected_Icc hgc
    (fun u hu => ⟨_, ⟨_, (hn.isPreimage k).subset (.inr (mem_iUnion.2
      ⟨j, mem_image_of_mem _ hu⟩)), rfl⟩, rfl⟩) hu₀ h
  choose! ρ hρ hρe using hgi
  have hρc : ContinuousOn ρ (Icc 0 1) :=
    hn.isEmbeddedDiagram.continuousOn_lift_arc hgc hρ hρe
  refine ⟨ρ, hρc, fun u hu => ⟨hρ u hu, hρe u hu⟩, fun v hv => ?_⟩
  have hinj : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, ρ u = ρ w → u = w :=
    fun u hu w hw e => (hn.eq_of_proj_eq_of_mem_Ioo hu hw
      (by rw [← hρe u (Ioo_subset_Icc_self hu), ← hρe w hw, e])).2
  obtain ⟨h₁, h₂⟩ := lt_or_gt_of_injOn_Ioo hρc
    (fun u hu w hw e => hinj u hu w (Ioo_subset_Icc_self hw) e) hv
  rcases lt_or_gt_of_ne fun e => hv.1.ne' (hinj v hv 0 (by simp) e) with h | h <;>
    rcases lt_or_gt_of_ne fun e => hv.2.ne (hinj v hv 1 (by simp) e) with h' | h'
  exacts [absurd ⟨h, h'⟩ h₁, .inr ⟨h', h⟩, .inl ⟨h, h'⟩, absurd ⟨h, h'⟩ h₂]

/-- The two ends of a segment over an arc are at different times. -/
lemma IsNormal.time_ne {α : Tangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured}
    (hn : G.IsNormal Tp α β) {k : Fin G.numPieces} {j : Fin (β k).numArcs} {c : Bool}
    {i : Fin α.numArcs} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (e : (α.arc i t).proj.1 = G.proj k ((β k).endPoint (j, c)).proj.1)
    (e' : (α.arc i t').proj.1 = G.proj k ((β k).endPoint (j, !c)).proj.1) : t ≠ t' := by
  obtain ⟨ρ, -, hρ, hb⟩ := hn.exists_segmentTimes (endTime_mem c) (j := j) ⟨t, ht, e⟩
  have hinj : ∀ {b s}, s ∈ Icc (0 : ℝ) 1 →
      (α.arc i s).proj.1 = G.proj k ((β k).endPoint (j, b)).proj.1 → s = ρ (endTime b) :=
    fun {b s} hs h => (hn.isEmbeddedDiagram.2.2.2.2 i i s hs _ (hρ _ (endTime_mem b)).1
      (h.trans (hρ _ (endTime_mem b)).2.symm)).2
  have := hb (1 / 2) (by norm_num)
  rw [hinj ht e, hinj ht' e']
  cases c <;> simp only [endTime, Bool.not_false, Bool.not_true, cond_false, cond_true] <;>
    intro h₀ <;> rcases this with h | h <;> linarith [h.1, h.2]

/-- A time strictly between the ends of two segments over one arc shows that they are one. -/
theorem IsNormal.eq_of_mem_uIoo_times {α : Tangle S.punctured}
    {β : ∀ k, Tangle (G.piece k).punctured} (hn : G.IsNormal Tp α β) {i : Fin α.numArcs}
    {k k' : Fin G.numPieces} {j : Fin (β k).numArcs} {j' : Fin (β k').numArcs} {c c' : Bool}
    {t u t' u' y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1)
    (et : (α.arc i t).proj.1 = G.proj k ((β k).endPoint (j, c)).proj.1)
    (eu : (α.arc i u).proj.1 = G.proj k ((β k).endPoint (j, !c)).proj.1)
    (et' : (α.arc i t').proj.1 = G.proj k' ((β k').endPoint (j', c')).proj.1)
    (eu' : (α.arc i u').proj.1 = G.proj k' ((β k').endPoint (j', !c')).proj.1)
    (hy : y ∈ uIoo t u) (hy' : y ∈ uIoo t' u') :
    (⟨k, j⟩ : Σ l, Fin (β l).numArcs) = ⟨k', j'⟩ := by
  have key : ∀ {l} {b : Fin (β l).numArcs} {d : Bool} {a a' : ℝ}, a ∈ Icc (0 : ℝ) 1 →
      a' ∈ Icc (0 : ℝ) 1 → (α.arc i a).proj.1 = G.proj l ((β l).endPoint (b, d)).proj.1 →
      (α.arc i a').proj.1 = G.proj l ((β l).endPoint (b, !d)).proj.1 → y ∈ uIoo a a' →
      ∃ v ∈ Ioo (0 : ℝ) 1, (α.arc i y).proj.1 = G.proj l ((β l).arc b v).proj.1 := by
    intro l b d a a' ha ha' ea ea' hy
    obtain ⟨ρ, hρc, hρ, -⟩ := hn.exists_segmentTimes (endTime_mem d) (j := b) ⟨a, ha, ea⟩
    have hinj : ∀ {e s}, s ∈ Icc (0 : ℝ) 1 →
        (α.arc i s).proj.1 = G.proj l ((β l).endPoint (b, e)).proj.1 → s = ρ (endTime e) :=
      fun {e s} hs h => (hn.isEmbeddedDiagram.2.2.2.2 i i s hs _ (hρ _ (endTime_mem e)).1
        (h.trans (hρ _ (endTime_mem e)).2.symm)).2
    rw [hinj ha ea, hinj ha' ea'] at hy
    have hy01 : y ∈ uIoo (ρ 0) (ρ 1) := by
      cases d
      · simpa [endTime] using hy
      · simpa [endTime, uIoo_comm] using hy
    obtain ⟨v, hv, rfl⟩ : ∃ v ∈ Ioo (0 : ℝ) 1, ρ v = y := by
      rcases le_total (ρ 0) (ρ 1) with h | h
      · exact intermediate_value_Ioo zero_le_one hρc (by rwa [uIoo_of_le h] at hy01)
      · exact intermediate_value_Ioo' zero_le_one hρc (by rwa [uIoo_of_ge h] at hy01)
    exact ⟨v, hv, (hρ v (Ioo_subset_Icc_self hv)).2⟩
  obtain ⟨v, hv, e⟩ := key ht hu et eu hy
  obtain ⟨v', hv', e'⟩ := key ht' hu' et' eu' hy'
  exact (hn.eq_of_proj_eq_of_mem_Ioo hv (Ioo_subset_Icc_self hv') (e.symm.trans e')).1

end SurfaceGluing

end Canon

end
