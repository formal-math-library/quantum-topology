import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.Skein.SkeinCategory
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The collars of a ribbon diagram

Near the two faces a ribbon diagram of a surface is vertical. So its circles and coupons lie
strictly between the collars, its arcs strictly between the faces apart from their free ends, and
a point on a face is a free end over a point of the object there.

## Main results

* `Canon.SkeinDiagram.IsCollarWidth.exists_isOverPoint`: a strand in a collar is vertical.
* `Canon.SkeinDiagram.IsCollarWidth.loop_mem`, `Canon.SkeinDiagram.IsCollarWidth.edge_mem`,
  `Canon.SkeinDiagram.IsCollarWidth.coupon_mem`: what lies off the collars and off the faces.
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
  {X Y : SkeinObject V I S}

/-- The strand `e` is at the parameter `t` vertical over the point `i` of `Z`, with its framing,
colour and direction. -/
def IsOverPoint (T : SkeinDiagram X Y) (Z : SkeinObject V I S) (i : Fin Z.size) (e : T.graph.Strand)
    (t : ℝ) : Prop :=
  (T.graph.curve e t).1 = (Z.point i).proj ∧
    ((T.graph.band e t).2 : E × ℝ) = ((Z.point i).2, 0) ∧ T.graph.strandColour e = Z.colour i ∧
    ∃ r : ℝ, 0 < r ∧ (T.graph.velocity e t : E × ℝ) = (0, if Z.upward i then r else -r)

/-- The numbers that a diagram is vertical up to. -/
def IsCollarWidth (T : SkeinDiagram X Y) (η : ℝ) : Prop :=
  0 < η ∧ η < 1 / 2 ∧ T.picture.restrict {z | z.2 ∉ Ioo η (1 - η)} =
    (X.column (CouponColour V) (Icc 0 η)).union (Y.column (CouponColour V) (Icc (1 - η) 1))

variable {T : SkeinDiagram X Y} {η : ℝ}

omit [FiniteDimensional ℝ E] in
/-- The height of the velocity is the derivative of the height. -/
lemma velocity_snd (e : T.graph.Strand) {t : ℝ} (ht : t ∈ T.graph.domain e) :
    (T.graph.velocity e t : E × ℝ).2 =
      derivWithin (fun u => (T.graph.curve e u).2) (T.graph.domain e) t := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (T.graph.domain e) t := by
    rcases e with i | i
    exacts [uniqueMDiffWithinAt_univ 𝓘(ℝ), (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht]
  have hd : MDifferentiableWithinAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) (T.graph.curve e) (T.graph.domain e) t := by
    rcases e with i | i
    · exact ((T.graph.isFramedLinkBand.contMDiff_proj i).mdifferentiable (by simp)
        t).mdifferentiableWithinAt
    · exact T.graph.mdifferentiableWithinAt_edge i ht
  have h := EmbeddedRibbonGraph.mfderivWithin_comp_curve (J := 𝓘(ℝ))
    (f := (Prod.snd : S × ℝ → ℝ)) (fun z => mdifferentiableAt_snd) hd hu
  rw [mfderiv_snd] at h
  show _ = fderivWithin ℝ (fun u => (T.graph.curve e u).2) (T.graph.domain e) t 1
  rw [← mfderivWithin_eq_fderivWithin]
  exact h.symm

omit [FiniteDimensional ℝ E] in
/-- In a collar every strand is vertical over a point of the object of its face. -/
lemma IsCollarWidth.exists_isOverPoint (h : T.IsCollarWidth η) (e : T.graph.Strand) {t : ℝ}
    (ht : t ∈ T.graph.domain e) (hh : (T.graph.curve e t).2 ∉ Ioo η (1 - η)) :
    ((T.graph.curve e t).2 ∈ Icc 0 η ∧ ∃ i, T.IsOverPoint X i e t) ∨
      ((T.graph.curve e t).2 ∈ Icc (1 - η) 1 ∧ ∃ i, T.IsOverPoint Y i e t) := by
  have hm : ((T.graph.band e t, ⟨T.graph.curve e t, (1 : ℝ) • T.graph.velocity e t⟩,
      T.graph.strandColour e) : RibbonPoint V (I.prod 𝓘(ℝ)) (S × ℝ)) ∈
        (T.picture.restrict {z | z.2 ∉ Ioo η (1 - η)}).ribbons :=
    ⟨⟨e, t, ht, 1, one_pos, rfl⟩, hh⟩
  rw [h.2.2] at hm
  rcases hm with ⟨i, a, ha, r, hr, he⟩ | ⟨i, a, ha, r, hr, he⟩ <;>
    [left; right] <;>
    · have hpt := congrArg (fun d : RibbonPoint V (I.prod 𝓘(ℝ)) (S × ℝ) => d.1.proj) he
      have hf := congrArg (fun d : RibbonPoint V (I.prod 𝓘(ℝ)) (S × ℝ) => (d.1.2 : E × ℝ)) he
      have hv := congrArg (fun d : RibbonPoint V (I.prod 𝓘(ℝ)) (S × ℝ) => (d.2.1.2 : E × ℝ)) he
      have hc := congrArg (fun d : RibbonPoint V (I.prod 𝓘(ℝ)) (S × ℝ) => d.2.2) he
      refine ⟨(show (T.graph.curve e t).2 = a from congrArg Prod.snd hpt) ▸ ha, i,
        congrArg Prod.fst hpt, hf, hc, r, hr, ?_⟩
      exact (one_smul ℝ (T.graph.velocity e t : E × ℝ)).symm.trans hv

omit [FiniteDimensional ℝ E] in
/-- A vertical strand has a nowhere stationary height. -/
lemma IsOverPoint.velocity_snd_ne_zero {Z : SkeinObject V I S} {i : Fin Z.size}
    {e : T.graph.Strand} {t : ℝ} (h : T.IsOverPoint Z i e t) :
    (T.graph.velocity e t : E × ℝ).2 ≠ 0 := by
  obtain ⟨-, -, -, r, hr, hv⟩ := h
  rw [hv]
  split_ifs <;> simp [hr.ne']

omit [FiniteDimensional ℝ E] in
/-- The height of a strand lies in `[0, 1]`. -/
lemma IsCollarWidth.height_mem (h : T.IsCollarWidth η) (e : T.graph.Strand) {t : ℝ}
    (ht : t ∈ T.graph.domain e) : (T.graph.curve e t).2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1, -⟩ := id h
  by_cases hh : (T.graph.curve e t).2 ∈ Ioo η (1 - η)
  · exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  rcases h.exists_isOverPoint e ht hh with ⟨hm, -⟩ | ⟨hm, -⟩
  · exact ⟨hm.1, by linarith [hm.2]⟩
  · exact ⟨by linarith [hm.1], hm.2⟩

omit [FiniteDimensional ℝ E] in
/-- Coupons lie strictly between the collars. -/
lemma IsCollarWidth.coupon_mem (h : T.IsCollarWidth η) (c : Fin T.graph.numCoupons) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) : (T.graph.coupon c p).2 ∈ Ioo η (1 - η) := by
  by_contra hn
  have hm : ((fun q : Icc (0 : ℝ × ℝ) 1 => T.graph.coupon c q, T.graph.label c) :
      (Icc (0 : ℝ × ℝ) 1 → S × ℝ) × CouponLabel V (CouponColour V)) ∈
        (T.picture.restrict {z | z.2 ∉ Ioo η (1 - η)}).coupons :=
    ⟨⟨c, rfl⟩, ⟨p, hp⟩, hn⟩
  rw [h.2.2] at hm
  exact hm.elim id id

omit [FiniteDimensional ℝ E] in
/-- Circles lie strictly between the collars: their heights are stationary at the extremes. -/
lemma IsCollarWidth.loop_mem (h : T.IsCollarWidth η) (i : Fin T.graph.numLoops) (t : ℝ) :
    (T.graph.loop i t).proj.2 ∈ Ioo η (1 - η) := by
  set f : ℝ → ℝ := fun u => (T.graph.loop i u).proj.2 with hf
  have hc : Continuous f :=
    continuous_snd.comp (T.graph.isFramedLinkBand.contMDiff_proj i).continuous
  have hper : Function.Periodic f 1 := fun u => congrArg (fun b => b.proj.2)
    (T.graph.isFramedLinkBand.periodic i u)
  have key : ∀ u, (∀ v, f u ≤ f v) ∨ (∀ v, f v ≤ f u) → f u ∈ Ioo η (1 - η) := by
    intro u hu
    by_contra hn
    have hd : deriv f u = 0 := by
      rcases hu with hu | hu
      exacts [IsLocalMin.deriv_eq_zero (Eventually.of_forall hu),
        IsLocalMax.deriv_eq_zero (Eventually.of_forall hu)]
    have hv : (T.graph.velocity (Sum.inl i) u : E × ℝ).2 ≠ 0 := by
      rcases h.exists_isOverPoint (Sum.inl i) (mem_univ u) hn with ⟨-, j, hj⟩ | ⟨-, j, hj⟩ <;>
        exact hj.velocity_snd_ne_zero
    rw [velocity_snd (Sum.inl i) (mem_univ u)] at hv
    exact hv ((congrFun derivWithin_univ u).trans hd)
  have hred : ∀ v, ∃ w ∈ Icc (0 : ℝ) 1, f v = f w := fun v => by
    obtain ⟨w, hw, e⟩ := hper.exists_mem_Ico₀ one_pos v
    exact ⟨w, Ico_subset_Icc_self hw, e⟩
  obtain ⟨a, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hc.continuousOn
  obtain ⟨b, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hc.continuousOn
  have ha : ∀ v, f a ≤ f v := fun v => by
    obtain ⟨w, hw, e⟩ := hred v
    exact e ▸ hmin hw
  have hb : ∀ v, f v ≤ f b := fun v => by
    obtain ⟨w, hw, e⟩ := hred v
    exact e ▸ hmax hw
  exact ⟨(key a (.inl ha)).1.trans_le (ha t), (hb t).trans_lt (key b (.inr hb)).2⟩

omit [FiniteDimensional ℝ E] in
/-- Inside, arcs lie strictly between the faces. -/
lemma IsCollarWidth.edge_mem (h : T.IsCollarWidth η) (i : Fin T.graph.numEdges) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : (T.graph.edge i t).proj.2 ∈ Ioo (0 : ℝ) 1 := by
  have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  obtain ⟨h0, h1⟩ : (T.graph.edge i t).proj.2 ∈ Icc (0 : ℝ) 1 := h.height_mem (Sum.inr i) htI
  by_contra hn
  have hcol : (T.graph.edge i t).proj.2 ∉ Ioo η (1 - η) := fun hm =>
    hn ⟨h.1.trans hm.1, hm.2.trans (by linarith [h.1])⟩
  have hext : IsLocalExtr (fun u => (T.graph.edge i u).proj.2) t := by
    rcases h0.eq_or_lt with e | e
    · refine .inl ?_
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
      exact e.symm.le.trans (h.height_mem (Sum.inr i) hu).1
    · have e' : (T.graph.edge i t).proj.2 = 1 := h1.eq_or_lt.resolve_right fun h' => hn ⟨e, h'⟩
      refine .inr ?_
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
      exact (h.height_mem (Sum.inr i) hu).2.trans e'.symm.le
  have hv : (T.graph.velocity (Sum.inr i) t : E × ℝ).2 ≠ 0 := by
    rcases h.exists_isOverPoint (Sum.inr i) htI hcol with ⟨-, j, hj⟩ | ⟨-, j, hj⟩ <;>
      exact hj.velocity_snd_ne_zero
  rw [velocity_snd (Sum.inr i) htI] at hv
  exact hv ((derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).trans hext.deriv_eq_zero)

omit [FiniteDimensional ℝ E] in
/-- A diagram that is vertical up to one height is vertical up to every smaller one. -/
lemma IsCollarWidth.mono (h : T.IsCollarWidth η) {η' : ℝ} (h0 : 0 < η') (hle : η' ≤ η) :
    T.IsCollarWidth η' := by
  obtain ⟨hη, hη2, heq⟩ := id h
  have hsub : ∀ y : ℝ, y ∉ Ioo η' (1 - η') → y ∉ Ioo η (1 - η) := fun y hy hm =>
    hy ⟨hle.trans_lt hm.1, hm.2.trans_le (by linarith)⟩
  refine ⟨h0, hle.trans_lt hη2, Prod.ext (Set.ext fun d => ⟨fun hd => ?_, fun hd => ?_⟩)
    (Set.ext fun c => ⟨?_, fun hc => (hc.elim id id : c ∈ (∅ : Set _)).elim⟩)⟩
  · have hm : d ∈ (T.picture.restrict {z | z.2 ∉ Ioo η (1 - η)}).ribbons := ⟨hd.1, hsub _ hd.2⟩
    rw [heq] at hm
    rcases hm with ⟨i, y, hy, r, hr, rfl⟩ | ⟨i, y, hy, r, hr, rfl⟩
    · exact .inl ⟨i, y, ⟨hy.1, not_lt.1 fun hlt => hd.2 ⟨hlt, by linarith [hy.2]⟩⟩, r, hr, rfl⟩
    · exact .inr ⟨i, y, ⟨not_lt.1 fun hlt => hd.2 ⟨by linarith [hy.1], hlt⟩, hy.2⟩, r, hr, rfl⟩
  · have hm : d ∈ (T.picture.restrict {z | z.2 ∉ Ioo η (1 - η)}).ribbons := by
      rw [heq]
      rcases hd with ⟨i, y, hy, r, hr, rfl⟩ | ⟨i, y, hy, r, hr, rfl⟩
      · exact .inl ⟨i, y, ⟨hy.1, hy.2.trans hle⟩, r, hr, rfl⟩
      · exact .inr ⟨i, y, ⟨by linarith [hy.1], hy.2⟩, r, hr, rfl⟩
    refine ⟨hm.1, ?_⟩
    rcases hd with ⟨i, y, hy, r, hr, rfl⟩ | ⟨i, y, hy, r, hr, rfl⟩
    · exact fun hlt => absurd hlt.1 (not_lt.2 hy.2)
    · exact fun hlt => absurd hlt.2 (not_lt.2 hy.1)
  · rintro ⟨⟨c₀, rfl⟩, p, hp⟩
    exact (hsub _ hp (h.coupon_mem c₀ p.2)).elim

end Canon.SkeinDiagram
