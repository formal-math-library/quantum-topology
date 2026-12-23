import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Compact
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Split
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.SpanArrangement
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture
import Canon.Other.Proofs.Manifold.RibbonGraphCover

/-!
# Ribbon graphs that meet at their free ends

Two ribbon graphs that meet only at free ends, where an arc of one goes on smoothly as an arc of
the other, make up one ribbon graph: it covers what the two cover, and its free ends are their
other free ends, with the same directions, colours and framings.

## Main definitions

* `Canon.EmbeddedRibbonGraph.freeEnd`, `Canon.EmbeddedRibbonGraph.freePoint`: the free ends and
  their points;
* `Canon.EmbeddedRibbonGraph.EndsAs`: two free ends with the same data;

## Main results

* `Canon.EmbeddedRibbonGraph.exists_graph_of_meeting`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open Skein

namespace EmbeddedRibbonGraph

variable (T T₁ T₂ : EmbeddedRibbonGraph κ Coupon I M)

/-- The end of an arc that is the free end `k`. -/
def freeEnd (k : Fin T.numEnds) : Fin T.numEdges × Fin 2 := T.endpoint.symm (Sum.inr k)

/-- The point of a free end. -/
def freePoint (k : Fin T.numEnds) : M :=
  (T.edge (T.freeEnd k).1 (((T.freeEnd k).2 : ℕ) : ℝ)).proj

lemma endpoint_freeEnd (k : Fin T.numEnds) :
    T.endpoint ((T.freeEnd k).1, (T.freeEnd k).2) = Sum.inr k :=
  T.endpoint.apply_symm_apply _

lemma freeEnd_eq {i : Fin T.numEdges} {b : Fin 2} {k : Fin T.numEnds}
    (h : T.endpoint (i, b) = Sum.inr k) : T.freeEnd k = (i, b) :=
  T.endpoint.symm_apply_eq.2 h.symm

lemma freePoint_mem_image (k : Fin T.numEnds) : T.freePoint k ∈ T.image :=
  T.edge_mem_image _ (arcEnd_mem_Icc _)

lemma freePoint_injective : Injective T.freePoint := fun k l h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (T.injOn_edge
    (x₁ := ((T.freeEnd k).1, (((T.freeEnd k).2 : ℕ) : ℝ)))
    (x₂ := ((T.freeEnd l).1, (((T.freeEnd l).2 : ℕ) : ℝ))) (arcEnd_mem_Icc _) (arcEnd_mem_Icc _) h)
  have e : T.freeEnd k = T.freeEnd l := Prod.ext h1 (Fin.ext (Nat.cast_injective h2))
  exact Sum.inr_injective (T.endpoint.symm.injective e)

/-- The free end `k'` of `T` is the free end `k` of `T'`: it has the same direction, colour, point
and framing, and a positive multiple of its velocity. -/
def EndsAs (T T' : EmbeddedRibbonGraph κ Coupon I M) (k' : Fin T.numEnds) (k : Fin T'.numEnds) :
    Prop :=
  (T.freeEnd k').2 = (T'.freeEnd k).2 ∧
    T.edgeColour (T.freeEnd k').1 = T'.edgeColour (T'.freeEnd k).1 ∧
    T.edge (T.freeEnd k').1 (((T.freeEnd k').2 : ℕ) : ℝ) =
      T'.edge (T'.freeEnd k).1 (((T'.freeEnd k).2 : ℕ) : ℝ) ∧
    ∃ s : ℝ, 0 < s ∧ (T.velocity (Sum.inr (T.freeEnd k').1) (((T.freeEnd k').2 : ℕ) : ℝ) : E) =
      s • (T'.velocity (Sum.inr (T'.freeEnd k).1) (((T'.freeEnd k).2 : ℕ) : ℝ) : E)

variable {T T₁ T₂}

lemma EndsAs.freePoint_eq {k' : Fin T.numEnds} {k : Fin T₁.numEnds} (h : T.EndsAs T₁ k' k) :
    T.freePoint k' = T₁.freePoint k :=
  congrArg Bundle.TotalSpace.proj h.2.2.1

/-- A function with positive derivative is above its value on the right and below on the left. -/
lemma eventually_same_side {g : ℝ → ℝ} {D : Set ℝ} {t d : ℝ} (h : HasDerivWithinAt g d D t)
    (hd : 0 < d) : ∀ᶠ u in 𝓝[D] t, u = t ∨ 0 < (g u - g t) * (u - t) := by
  have h' := (hasDerivWithinAt_iff_tendsto_slope.1 h).eventually (eventually_gt_nhds hd)
  rw [eventually_nhdsWithin_iff] at h' ⊢
  filter_upwards [h'] with u hu huD
  by_cases e : u = t
  · exact .inl e
  · refine .inr ?_
    have hp := hu ⟨huD, e⟩
    rw [slope_def_field] at hp
    have hne : u - t ≠ 0 := sub_ne_zero.2 e
    calc (0 : ℝ) < (g u - g t) / (u - t) * ((u - t) * (u - t)) :=
          mul_pos hp (mul_self_pos.2 hne)
      _ = (g u - g t) * (u - t) := by field_simp

/-- If one graph has the picture of two, a free end of the first of these off the second is a free
end of it. -/
theorem exists_end_of_picture [T2Space M]
    (hpic : RibbonPicture.ofGraph T =
      (RibbonPicture.ofGraph T₁).union (RibbonPicture.ofGraph T₂))
    (k : Fin T₁.numEnds) (hk : T₁.freePoint k ∉ T₂.image) : ∃ k', T.EndsAs T₁ k' k := by
  classical
  set i := (T₁.freeEnd k).1
  set b := (T₁.freeEnd k).2
  set x := T₁.freePoint k
  have himg : T.image = T₁.image ∪ T₂.image := by
    rw [← RibbonPicture.points_ofGraph, hpic, RibbonPicture.points_union,
      RibbonPicture.points_ofGraph, RibbonPicture.points_ofGraph]
  have hR : (RibbonPicture.ofGraph T).1 =
      (RibbonPicture.ofGraph T₁).1 ∪ (RibbonPicture.ofGraph T₂).1 := congrArg Prod.fst hpic
  have hbI := arcEnd_mem_Icc b
  -- the decorated point of the end
  obtain ⟨e, t, ht, s, hs, hd⟩ := hR.ge (Or.inl ⟨Sum.inr i, _, hbI, 1, one_pos, rfl⟩)
  have hband : T₁.edge i ((b : ℕ) : ℝ) = T.band e t := congrArg Prod.fst hd
  have hxt : x = T.curve e t := congrArg Bundle.TotalSpace.proj hband
  have hcol : T₁.edgeColour i = T.strandColour e := congrArg (fun d => d.2.2) hd
  set v₁ : E := T₁.velocity (Sum.inr i) ((b : ℕ) : ℝ)
  have hvel : (T.velocity e t : E) = s⁻¹ • v₁ := by
    have h : (1 : ℝ) • v₁ = s • (T.velocity e t : E) :=
      congrArg (fun d : RibbonPoint κ I M => (show E from d.2.1.2)) hd
    rw [one_smul] at h
    rw [h, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  -- a function that grows along the arc
  have hv0 : v₁ ≠ 0 := by
    simpa using (T₁.linearIndependent_band (Sum.inr i) hbI).ne_zero (0 : Fin 2)
  obtain ⟨D, hD⟩ := isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source (I := I) x)
  let w : E := D v₁
  have hDv : w ≠ 0 := fun h0 => hv0 (D.injective (h0.trans (map_zero _).symm))
  obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) (x := w) hDv
  let L : M → ℝ := fun y => l (extChartAt I x y)
  have hχ : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I x) x :=
    mdifferentiableAt_extChartAt (mem_chart_source H x)
  have hL : MDifferentiableAt I 𝓘(ℝ) L x :=
    l.mdifferentiableAt.comp x hχ
  have hLv : ∀ a : ℝ, (mfderiv I 𝓘(ℝ) L x : E →L[ℝ] ℝ) (a • v₁) = a := fun a => by
    have hc : ∀ y : E, (mfderiv I 𝓘(ℝ) L x : E →L[ℝ] ℝ) y = l (D y) := fun y => by
      refine (DFunLike.congr_fun
        (mfderiv_comp (I' := 𝓘(ℝ, E)) x l.mdifferentiableAt hχ) y).trans ?_
      show mfderiv 𝓘(ℝ, E) 𝓘(ℝ) l _ (mfderiv I 𝓘(ℝ, E) (extChartAt I x) x y) = _
      rw [mfderiv_eq_fderiv, l.fderiv, ← hD]
      rfl
    rw [hc]
    refine (congrArg l (D.map_smul a v₁)).trans ?_
    exact (l.map_smul a w).trans (by rw [hl, smul_eq_mul, mul_one])
  have hderiv : ∀ (S : EmbeddedRibbonGraph κ Coupon I M) (e : S.Strand) (u : ℝ),
      u ∈ S.domain e → S.curve e u = x → ∀ a : ℝ, (S.velocity e u : E) = a • v₁ →
      HasDerivWithinAt (L ∘ S.curve e) a (S.domain e) u := by
    intro S e u hu hx a ha
    have hγ := ((S.contMDiffOn_curve e) u hu).mdifferentiableWithinAt (by simp)
    let A : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) L (S.curve e u)
    let B : ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ) I (S.curve e) (S.domain e) u
    have hc : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ) (L ∘ S.curve e) (S.domain e) u (A.comp B) :=
      (hx ▸ hL).hasMFDerivAt.comp_hasMFDerivWithinAt u hγ.hasMFDerivWithinAt
    have h1 := (show HasFDerivWithinAt (𝕜 := ℝ) (E := ℝ) (F := ℝ) (L ∘ S.curve e)
      (A.comp B) (S.domain e) u from
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 hc).hasDerivWithinAt
    refine h1.congr_deriv ?_
    show (mfderiv I 𝓘(ℝ) L (S.curve e u) : E →L[ℝ] ℝ) (S.velocity e u : E) = a
    rw [hx, ha, hLv]
  -- the side on which the arc starts
  set ε : ℝ := if b = 0 then 1 else -1 with hε
  have hεu : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ε * (u - ((b : ℕ) : ℝ)) := fun u hu => by
    rcases end_eq_zero_or_one b with hb0 | hb0 <;> rw [hε, hb0] <;> simp <;>
      linarith [hu.1, hu.2]
  have hside : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ),
      0 ≤ ε * (L (T₁.curve (Sum.inr i) u) - L x) := by
    filter_upwards [eventually_same_side (hderiv T₁ (Sum.inr i) _ hbI rfl 1 (one_smul ℝ v₁).symm)
      one_pos, self_mem_nhdsWithin] with u hu huI
    rcases hu with rfl | hu
    · simp [show T₁.curve (Sum.inr i) ((b : ℕ) : ℝ) = x from rfl]
    · have h1 := hεu u huI
      have hεne : ε ≠ 0 := by rw [hε]; split_ifs <;> norm_num
      rcases mul_pos_iff.1 hu with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
      · have : 0 < ε := by
          rcases lt_or_gt_of_ne hεne with h | h
          · nlinarith
          · exact h
        exact mul_nonneg this.le ha.le
      · have : ε < 0 := by
          rcases lt_or_gt_of_ne hεne with h | h
          · exact h
          · nlinarith
        exact (mul_pos_of_neg_of_neg this ha).le
  obtain ⟨O, hO, hbO, hOsub⟩ := mem_nhdsWithin.1 hside
  -- near the point the graph runs along the arc, on that side
  let K : Set M := T₂.image ∪ ((⋃ l, T₁.curve (Sum.inl l) '' univ) ∪
    (⋃ c, T₁.coupon c '' Icc (0 : ℝ × ℝ) 1) ∪
    ⋃ j, T₁.curve (Sum.inr j) '' (Icc (0 : ℝ) 1 \ (if j = i then O else ∅)))
  have hK : IsClosed K := by
    refine T₂.isCompact_image.isClosed.union (IsCompact.isClosed ?_)
    refine ((isCompact_iUnion fun l => ?_).union (isCompact_iUnion fun c => ?_)).union
      (isCompact_iUnion fun j => ?_)
    · show IsCompact ((fun t => (T₁.loop l t).proj) '' univ)
      rw [image_univ, ← Periodic.image_Icc (fun t => congrArg (fun q => q.proj)
        (T₁.isFramedLinkBand.periodic l t)) one_pos 0]
      exact isCompact_Icc.image (T₁.isFramedLinkBand.contMDiff_proj l).continuous
    · exact isCompact_Icc.image (T₁.smooth_coupon c).continuous
    · refine IsCompact.image_of_continuousOn ?_
        ((T₁.contMDiffOn_curve (Sum.inr j)).continuousOn.mono sdiff_subset)
      split_ifs
      · exact isCompact_Icc.diff hO
      · exact isCompact_Icc.diff isOpen_empty
  have hxK : x ∉ K := by
    rintro (h | (h | h) | h)
    · exact hk h
    · obtain ⟨l, u, -, he⟩ := mem_iUnion.1 h
      exact T₁.loop_ne_edge l i u _ hbI he
    · obtain ⟨c, hc⟩ := mem_iUnion.1 h
      exact T₁.end_notMem_coupon i b k (T₁.endpoint_freeEnd k) c hc
    · obtain ⟨j, u, ⟨hu, hu'⟩, he⟩ := mem_iUnion.1 h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (T₁.injOn_edge (x₁ := (j, u))
        (x₂ := (i, ((b : ℕ) : ℝ))) hu hbI he)
      exact hu' (by simpa using hbO)
  have hcont := ((T.contMDiffOn_curve e) t ht).continuousWithinAt
  have hT : ∀ᶠ u in 𝓝[T.domain e] t, 0 ≤ ε * (L (T.curve e u) - L x) := by
    filter_upwards [hcont.eventually (hK.isOpen_compl.mem_nhds (hxt ▸ hxK)), self_mem_nhdsWithin]
      with u hu huD
    rcases himg.subset (Or.inl (mem_iUnion.2 ⟨e, u, huD, rfl⟩)) with h | h
    · rcases h with h | h
      · obtain ⟨e', u', hu', he'⟩ := mem_iUnion.1 h
        rcases e' with l | j
        · exact (hu (Or.inr (Or.inl (Or.inl
            (mem_iUnion.2 ⟨l, u', mem_univ _, he'⟩))))).elim
        · by_cases hj : j = i ∧ u' ∈ O
          · obtain ⟨rfl, hO'⟩ := hj
            rw [← he']
            exact hOsub ⟨hO', hu'⟩
          · refine (hu (Or.inr (Or.inr (mem_iUnion.2 ⟨j, u', ⟨hu', ?_⟩, he'⟩)))).elim
            split_ifs with h'
            · exact fun h'' => hj ⟨h', h''⟩
            · exact notMem_empty _
      · exact (hu (Or.inr (Or.inl (Or.inr h)))).elim
    · exact (hu (Or.inl h)).elim
  have hT' : ∀ᶠ u in 𝓝[T.domain e] t, 0 ≤ ε * (u - t) := by
    filter_upwards [hT, eventually_same_side (hderiv T e t ht hxt.symm s⁻¹ hvel)
      (inv_pos.2 hs)] with u hu hu'
    rcases hu' with rfl | hu'
    · simp
    · simp only [comp_apply, ← hxt] at hu'
      rcases mul_pos_iff.1 hu' with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
      · exact mul_nonneg (nonneg_of_mul_nonneg_left hu ha) hb'.le
      · exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) hb'.le
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hT')
  -- so the strand is an arc and the parameter is its end on that side
  obtain ⟨j, rfl, rfl⟩ : ∃ j, e = Sum.inr j ∧ t = ((b : ℕ) : ℝ) := by
    have hnear : ∀ u, |u - t| < δ → u ∈ T.domain e → 0 ≤ ε * (u - t) := fun u hu hu' =>
      hδ' (by rwa [Real.dist_eq]) hu'
    rcases e with l | j
    · exfalso
      have h1 := hnear (t + δ / 2) (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
        (mem_univ _)
      have h2 := hnear (t - δ / 2) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]
                                       linarith) (mem_univ _)
      rw [hε] at h1 h2
      split_ifs at h1 h2 <;> linarith
    refine ⟨j, rfl, ?_⟩
    obtain ⟨ht0, ht1⟩ : t ∈ Icc (0 : ℝ) 1 := ht
    rcases end_eq_zero_or_one b with hb0 | hb0 <;> simp only [hb0] at hε ⊢ <;>
      simp at hε ⊢ <;> by_contra hne
    · have h := hnear (max 0 (t - δ / 2))
        (by rw [abs_lt]; constructor <;> rcases max_cases 0 (t - δ / 2) with h | h <;>
          linarith [h.1, h.2, (lt_of_le_of_ne ht0 (Ne.symm hne))])
        ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩
      rw [hε] at h
      rcases max_cases 0 (t - δ / 2) with h' | h' <;>
        linarith [h'.1, lt_of_le_of_ne ht0 (Ne.symm hne)]
    · have h := hnear (min 1 (t + δ / 2))
        (by rw [abs_lt]; constructor <;> rcases min_cases 1 (t + δ / 2) with h | h <;>
          linarith [h.1, h.2, (lt_of_le_of_ne ht1 hne)])
        ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
      rw [hε] at h
      rcases min_cases 1 (t + δ / 2) with h' | h' <;> linarith [h'.1, lt_of_le_of_ne ht1 hne]
  -- and the end is free
  rcases hq : T.endpoint (j, b) with ⟨c, p⟩ | k'
  · exfalso
    obtain ⟨-, -, hat, -⟩ := T.attached j b c p hq
    have hx' : x = T.coupon c ((T.label c).portPoint p) := hxt.trans hat
    rcases (congrArg Prod.snd hpic).subset
        (⟨c, rfl⟩ : _ ∈ (RibbonPicture.ofGraph T).2) with ⟨c', hc'⟩ | ⟨c', hc'⟩
    all_goals
      have he := congrFun (congrArg Prod.fst hc') ⟨_, (T.label c).portPoint_mem p⟩
      dsimp only at he
    · exact T₁.end_notMem_coupon i b k (T₁.endpoint_freeEnd k) c'
        ⟨_, (T.label c).portPoint_mem p, he.trans hx'.symm⟩
    · exact hk ((he.trans hx'.symm) ▸ T₂.coupon_mem_image c' ((T.label c).portPoint_mem p))
  · refine ⟨k', ?_⟩
    rw [EndsAs, T.freeEnd_eq hq]
    exact ⟨rfl, hcol.symm, hband.symm, s⁻¹, inv_pos.2 hs, hvel⟩

/-- Two ribbon graphs that meet only at free ends, at each of which an arc of one goes on as an
arc of the other, make up one ribbon graph, whose free ends are the other free ends of the two. -/
theorem exists_graph_of_meeting [T2Space M] (T₁ T₂ : EmbeddedRibbonGraph κ Coupon I M)
    {X : Set M} (hmeet : T₁.image ∩ T₂.image ⊆ X)
    (hjoin : ∀ x ∈ X, (∃ k, T₁.freePoint k = x) ∧ (∃ k, T₂.freePoint k = x) ∧
      ∃ a b, (T₁.arrangement.sum T₂.arrangement).IsJunction a b ∧
        (T₁.arrangement.sum T₂.arrangement).endPoint (a, 1) = x) :
    ∃ T : EmbeddedRibbonGraph κ Coupon I M,
      RibbonPicture.ofGraph T =
        (RibbonPicture.ofGraph T₁).union (RibbonPicture.ofGraph T₂) ∧
      ∃ e : Fin T.numEnds ≃
          {q : Fin T₁.numEnds ⊕ Fin T₂.numEnds // Sum.elim T₁.freePoint T₂.freePoint q ∉ X},
        ∀ k, Sum.elim (T.EndsAs T₁ k) (T.EndsAs T₂ k) (e k).1 := by
  classical
  set A := T₁.arrangement.sum T₂.arrangement with hAdef
  have hnl : ∀ x ∈ X, ∀ i s, (T₁.loop i s).proj ≠ x := by
    intro x hx i s h
    obtain ⟨⟨k, rfl⟩, -⟩ := hjoin x hx
    exact T₁.loop_ne_edge _ _ _ _ (arcEnd_mem_Icc _) h
  have hnc : ∀ x ∈ X, (∀ c, x ∉ T₁.coupon c '' Icc (0 : ℝ × ℝ) 1) ∧
      ∀ c, x ∉ T₂.coupon c '' Icc (0 : ℝ × ℝ) 1 := by
    intro x hx
    obtain ⟨⟨k, rfl⟩, ⟨l, hl⟩, -⟩ := hjoin x hx
    exact ⟨T₁.end_notMem_coupon _ _ k (T₁.endpoint_freeEnd k),
      fun c => hl ▸ T₂.end_notMem_coupon _ _ l (T₂.endpoint_freeEnd l) c⟩
  have hnl₂ : ∀ x ∈ X, ∀ j u, (T₂.loop j u).proj ≠ x := by
    intro x hx j u h
    obtain ⟨-, ⟨l, hl⟩, -⟩ := hjoin x hx
    exact T₂.loop_ne_edge _ _ _ _ (arcEnd_mem_Icc _) (h.trans hl.symm)
  have hinj₁ : ∀ {i j : Fin T₁.numEdges} {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      (T₁.edge i s).proj = (T₁.edge j t).proj → i = j ∧ s = t := fun hs ht h =>
    Prod.ext_iff.1 (T₁.injOn_edge (x₁ := (_, _)) (x₂ := (_, _)) hs ht h)
  have hinj₂ : ∀ {i j : Fin T₂.numEdges} {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      (T₂.edge i s).proj = (T₂.edge j t).proj → i = j ∧ s = t := fun hs ht h =>
    Prod.ext_iff.1 (T₂.injOn_edge (x₁ := (_, _)) (x₂ := (_, _)) hs ht h)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hedge : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (T₁.edge i s).proj = (T₂.edge j t).proj →
      (s = 1 ∧ t = 0 ∧ A.IsJunction (.inl i) (.inr j)) ∨
        (s = 0 ∧ t = 1 ∧ A.IsJunction (.inr j) (.inl i)) := by
    intro i j s hs t ht h
    obtain ⟨-, -, a, b, hab, ha⟩ := hjoin _ (hmeet ⟨T₁.edge_mem_image i hs,
      h ▸ T₂.edge_mem_image j ht⟩)
    have hb : A.endPoint (b, 0) = (T₁.edge i s).proj := hab.endPoint_eq.symm.trans ha
    rcases a with a | a <;> rcases b with b | b
    all_goals
      simp [RibbonArrangement.endPoint, EmbeddedRibbonGraph.arrangement] at ha hb
    · obtain ⟨rfl, rfl⟩ := hinj₁ h1 hs ha
      exact absurd (hinj₁ h0 h1 hb).2 zero_ne_one
    · obtain ⟨rfl, rfl⟩ := hinj₁ h1 hs ha
      obtain ⟨rfl, rfl⟩ := hinj₂ h0 ht (hb.trans h)
      exact .inl ⟨rfl, rfl, hab⟩
    · obtain ⟨rfl, rfl⟩ := hinj₂ h1 ht (ha.trans h)
      obtain ⟨rfl, rfl⟩ := hinj₁ h0 hs hb
      exact .inr ⟨rfl, rfl, hab⟩
    · obtain ⟨rfl, rfl⟩ := hinj₂ h1 ht (ha.trans h)
      exact absurd (hinj₂ h0 h1 (hb.trans h)).2 zero_ne_one
  have hc₁ := T₁.isJoinable_arrangement
  have hc₂ := T₂.isJoinable_arrangement
  have hm : ∀ {y}, y ∈ T₁.image → y ∈ T₂.image → y ∈ X := fun ha hb => hmeet ⟨ha, hb⟩
  have hA : A.IsJoinable :=
    { loop_regular := by rintro (i | i); exacts [hc₁.loop_regular i, hc₂.loop_regular i]
      loop_periodic := by rintro (i | i); exacts [hc₁.loop_periodic i, hc₂.loop_periodic i]
      loop_injective := by
        rintro (i | i) (j | j) s t h
        · obtain ⟨h', hk⟩ := hc₁.loop_injective i j s t h
          exact ⟨congrArg Sum.inl h', hk⟩
        · exact absurd h.symm (hnl₂ _ (hm (T₁.loop_mem_image i s)
            ((show _ = (T₂.loop j t).proj from h) ▸ T₂.loop_mem_image j t)) j t)
        · exact absurd h (hnl₂ _ (hm (T₁.loop_mem_image j t)
            ((show (T₂.loop i s).proj = (T₁.loop j t).proj from h) ▸ T₂.loop_mem_image i s)) i s)
        · obtain ⟨h', hk⟩ := hc₂.loop_injective i j s t h
          exact ⟨congrArg Sum.inr h', hk⟩
      arc_regular := by rintro (i | i); exacts [hc₁.arc_regular i, hc₂.arc_regular i]
      arc_meet := by
        rintro (i | i) (j | j) s hs t ht h
        · obtain ⟨h', hk⟩ := hinj₁ hs ht h
          exact .inl ⟨congrArg Sum.inl h', hk⟩
        · exact .inr (hedge i j s hs t ht h)
        · rcases hedge j i t ht s hs h.symm with ⟨a, b, c⟩ | ⟨a, b, c⟩
          exacts [.inr (.inr ⟨b, a, c⟩), .inr (.inl ⟨b, a, c⟩)]
        · obtain ⟨h', hk⟩ := hinj₂ hs ht h
          exact .inl ⟨congrArg Sum.inr h', hk⟩
      loop_ne_arc := by
        rintro (i | i) (j | j) s t ht h
        · exact T₁.loop_ne_edge i j s t ht h
        · exact hnl _ (hm (T₁.loop_mem_image i s)
            ((show _ = (T₂.edge j t).proj from h) ▸ T₂.edge_mem_image j ht)) i s rfl
        · exact hnl₂ _ (hm (T₁.edge_mem_image j ht)
            ((show (T₂.loop i s).proj = (T₁.edge j t).proj from h) ▸ T₂.loop_mem_image i s)) i s h
        · exact T₂.loop_ne_edge i j s t ht h
      smooth_square := by rintro (c | c); exacts [hc₁.smooth_square c, hc₂.smooth_square c]
      immersed_square := by rintro (c | c); exacts [hc₁.immersed_square c, hc₂.immersed_square c]
      injOn_square := by
        rintro (c | c) (d | d) p hp q hq h
        · obtain ⟨h', hk⟩ := hc₁.injOn_square c d p hp q hq h
          exact ⟨congrArg Sum.inl h', hk⟩
        · exact absurd ⟨p, hp, rfl⟩ ((hnc _ (hm (T₁.coupon_mem_image c hp)
            ((show T₁.coupon c p = T₂.coupon d q from h) ▸ T₂.coupon_mem_image d hq))).1 c)
        · exact absurd ⟨p, hp, rfl⟩ ((hnc _ (hm
            ((show T₂.coupon c p = T₁.coupon d q from h) ▸ T₁.coupon_mem_image d hq)
            (T₂.coupon_mem_image c hp))).2 c)
        · obtain ⟨h', hk⟩ := hc₂.injOn_square c d p hp q hq h
          exact ⟨congrArg Sum.inr h', hk⟩
      loop_notMem_square := by
        rintro (i | i) s (c | c) ⟨p, hp, h⟩
        · exact T₁.loop_notMem_coupon i s c ⟨p, hp, h⟩
        · exact (hnc _ (hm (T₁.loop_mem_image i s)
            ((show T₂.coupon c p = _ from h) ▸ T₂.coupon_mem_image c hp))).2 c ⟨p, hp, h⟩
        · exact (hnc _ (hm ((show T₁.coupon c p = _ from h) ▸ T₁.coupon_mem_image c hp)
            (T₂.loop_mem_image i s))).1 c ⟨p, hp, h⟩
        · exact T₂.loop_notMem_coupon i s c ⟨p, hp, h⟩
      arc_notMem_square := by
        rintro (i | i) t ht (c | c) ⟨p, hp, h⟩
        · exact T₁.edge_notMem_coupon i t ht c ⟨p, hp, h⟩
        · exact (hnc _ (hm (T₁.edge_mem_image i (Ioo_subset_Icc_self ht))
            ((show T₂.coupon c p = _ from h) ▸ T₂.coupon_mem_image c hp))).2 c ⟨p, hp, h⟩
        · exact (hnc _ (hm ((show T₁.coupon c p = _ from h) ▸ T₁.coupon_mem_image c hp)
            (T₂.edge_mem_image i (Ioo_subset_Icc_self ht)))).1 c ⟨p, hp, h⟩
        · exact T₂.edge_notMem_coupon i t ht c ⟨p, hp, h⟩
      end_notMem_square := by
        rintro ⟨i | i, b⟩ hq (c | c) ⟨p, hp, h⟩
        · exact hc₁.end_notMem_square (i, b) (fun ⟨x, hx⟩ => hq ⟨⟨.inl x.1, x.2⟩, hx⟩) c
            ⟨p, hp, h⟩
        · exact (hnc _ (hm (T₁.edge_mem_image i (arcEnd_mem_Icc b))
            ((show T₂.coupon c p = (T₁.edge i ((b : ℕ) : ℝ)).proj from h) ▸ T₂.coupon_mem_image c
                hp))).2 c ⟨p, hp, h⟩
        · exact (hnc _ (hm ((show T₁.coupon c p = (T₂.edge i ((b : ℕ) : ℝ)).proj from h) ▸
              T₁.coupon_mem_image c hp)
            (T₂.edge_mem_image i (arcEnd_mem_Icc b)))).1 c ⟨p, hp, h⟩
        · exact hc₂.end_notMem_square (i, b) (fun ⟨x, hx⟩ => hq ⟨⟨.inr x.1, x.2⟩, hx⟩) c
            ⟨p, hp, h⟩
      port_used := by
        rintro ⟨c | c, p⟩
        · obtain ⟨⟨i, b⟩, hq⟩ := hc₁.port_used ⟨c, p⟩
          exact ⟨(.inl i, b), hq⟩
        · obtain ⟨⟨i, b⟩, hq⟩ := hc₂.port_used ⟨c, p⟩
          exact ⟨(.inr i, b), hq⟩
      attached := by
        rintro (i | i) b (c | c) p h
        · exact hc₁.attached i b c p h
        · exact absurd ⟨_, (T₂.label c).portPoint_mem p, h.symm⟩
            ((hnc _ (hm (T₁.edge_mem_image i (arcEnd_mem_Icc b))
              ((show (T₁.edge i _).proj = T₂.coupon c _ from h) ▸
                T₂.coupon_mem_image c ((T₂.label c).portPoint_mem p)))).2 c)
        · exact absurd ⟨_, (T₁.label c).portPoint_mem p, h.symm⟩
            ((hnc _ (hm ((show (T₂.edge i _).proj = T₁.coupon c _ from h) ▸
                T₁.coupon_mem_image c ((T₁.label c).portPoint_mem p))
              (T₂.edge_mem_image i (arcEnd_mem_Icc b)))).1 c)
        · exact hc₂.attached i b c p h }
  let P : Fin T₁.numEnds ⊕ Fin T₂.numEnds → M := Sum.elim T₁.freePoint T₂.freePoint
  have hp : A.IsPairedIn (range fun q : {q // P q ∉ X} => P q)ᶜ := by
    have key : ∀ a bb, ¬A.IsAttached (a, bb) → A.endPoint (a, bb) ∉
        range (fun q : {q // P q ∉ X} => P q) → A.endPoint (a, bb) ∈ X := by
      rintro (i | i) bb hn hS <;> by_contra hX
      · rcases hq : T₁.endpoint (i, bb) with x | k
        · obtain ⟨x', hx'⟩ := T₁.isAttached_arrangement hq
          exact hn ⟨⟨.inl x'.1, x'.2⟩, hx'⟩
        · have e : T₁.freePoint k = A.endPoint (.inl i, bb) := by
            rw [freePoint, T₁.freeEnd_eq hq]; rfl
          exact hS ⟨⟨.inl k, by show T₁.freePoint k ∉ X; rwa [e]⟩, e⟩
      · rcases hq : T₂.endpoint (i, bb) with x | k
        · obtain ⟨x', hx'⟩ := T₂.isAttached_arrangement hq
          exact hn ⟨⟨.inr x'.1, x'.2⟩, hx'⟩
        · have e : T₂.freePoint k = A.endPoint (.inr i, bb) := by
            rw [freePoint, T₂.freeEnd_eq hq]; rfl
          exact hS ⟨⟨.inr k, by show T₂.freePoint k ∉ X; rwa [e]⟩, e⟩
    refine fun a => ⟨fun hn hS => ?_, fun hn hS => ?_⟩
    · obtain ⟨-, -, a', b', hab, ha⟩ := hjoin _ (key a 1 hn hS)
      have h : (A.arc a' 1).proj = (A.arc a 1).proj :=
          by simpa [RibbonArrangement.endPoint] using ha
      rcases hA.arc_meet a' a 1 h1 1 h1 h with ⟨rfl, -⟩ | ⟨-, e, -⟩ | ⟨e, -, -⟩
      exacts [⟨b', hab⟩, absurd e one_ne_zero, absurd e one_ne_zero]
    · obtain ⟨-, -, a', b', hab, ha⟩ := hjoin _ (key a 0 hn hS)
      have h : (A.arc b' 0).proj = (A.arc a 0).proj := by
        simpa [RibbonArrangement.endPoint] using hab.endPoint_eq.symm.trans ha
      rcases hA.arc_meet b' a 0 h0 0 h0 h with ⟨rfl, -⟩ | ⟨e, -, -⟩ | ⟨-, e, -⟩
      exacts [⟨a', hab⟩, absurd e zero_ne_one, absurd e zero_ne_one]
  obtain ⟨T, hT, hfree⟩ := hA.exists_graph hp
  have hpic : RibbonPicture.ofGraph T =
      (RibbonPicture.ofGraph T₁).union (RibbonPicture.ofGraph T₂) := by
    rw [hT, hAdef, RibbonArrangement.picture_sum, picture_arrangement, picture_arrangement]
  have hpic' : RibbonPicture.ofGraph T =
      (RibbonPicture.ofGraph T₂).union (RibbonPicture.ofGraph T₁) :=
    hpic.trans (Prod.ext (union_comm _ _) (union_comm _ _))
  have hψ : ∀ q : {q // P q ∉ X}, ∃ k,
      Sum.elim (T.EndsAs T₁ k) (T.EndsAs T₂ k) q.1 ∧ T.freePoint k = P q := by
    rintro ⟨k | k, hk⟩
    · obtain ⟨k', hk'⟩ := exists_end_of_picture hpic k
        fun h => hk (hm (T₁.freePoint_mem_image k) h)
      exact ⟨k', hk', hk'.freePoint_eq⟩
    · obtain ⟨k', hk'⟩ := exists_end_of_picture hpic' k
        fun h => hk (hm h (T₂.freePoint_mem_image k))
      exact ⟨k', hk', hk'.freePoint_eq⟩
  choose ψ hψ₁ hψ₂ using hψ
  have hbij : Bijective ψ := by
    refine ⟨fun q q' h => ?_, fun k => ?_⟩
    · have h' : P q = P q' := by rw [← hψ₂, ← hψ₂, h]
      obtain ⟨q, hq⟩ := q
      obtain ⟨q', hq'⟩ := q'
      rcases q with k | k <;> rcases q' with k' | k' <;> simp only [P, Sum.elim_inl, Sum.elim_inr]
        at h' hq hq'
      · obtain rfl := T₁.freePoint_injective h'
        rfl
      · exact absurd (hm (T₁.freePoint_mem_image k) (h' ▸ T₂.freePoint_mem_image k')) hq
      · exact absurd (hm (T₁.freePoint_mem_image k') (h' ▸ T₂.freePoint_mem_image k)) hq'
      · obtain rfl := T₂.freePoint_injective h'
        rfl
    · obtain ⟨q, hq⟩ := not_not.1 (hfree _ _ k (T.endpoint_freeEnd k))
      exact ⟨q, T.freePoint_injective ((hψ₂ q).trans hq)⟩
  refine ⟨T, hpic, (Equiv.ofBijective ψ hbij).symm, fun k => ?_⟩
  obtain ⟨q, rfl⟩ := hbij.2 k
  rw [show (Equiv.ofBijective ψ hbij).symm (ψ q) = q from
    (Equiv.ofBijective ψ hbij).symm_apply_apply q]
  exact hψ₁ q

end EmbeddedRibbonGraph

end Canon

end
