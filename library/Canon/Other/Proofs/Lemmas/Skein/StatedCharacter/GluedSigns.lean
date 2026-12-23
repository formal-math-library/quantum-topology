import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.ChoiceParity
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.Column
import Canon.Other.Proofs.Lemmas.Skein.StateSumComposition

/-!
# Opposite signs on a glued tangle

The value modulo two that detects opposite signs and no loops is compatible with gluing: if at
each point over the cut one of the two ends of the pieces is made positive and the other negative,
then the number of these choices for which every piece has the value one is the value of the glued
tangle.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.SurfaceGluing

open Skein

variable {S : MarkedSurface} (G : SurfaceGluing S)

/-- A boundary point of a piece lies over the boundary or over the cut. -/
def BoundaryOverCutOrBoundary : Prop :=
  ∀ k (z : (G.piece k).punctured), (𝓡∂ 2).IsBoundaryPoint z →
    (𝓡∂ 2).IsBoundaryPoint (G.proj k z) ∨ ∃ c, (G.proj k z : S.carrier) ∈ (G.cutArc c).inner

variable {G}

/-- Over every framed point lies a framed point at each point over its base point. -/
lemma exists_framedProj_eq_over (w : FramedPoint S.punctured) (k : Fin G.numPieces)
    (z : (G.piece k).punctured) (hz : G.proj k z = w.proj.1) :
    ∃ q : FramedPoint (G.piece k).punctured,
      q.proj = (z, w.proj.2) ∧ G.framedProj k q = w := by
  have hd : mfderiv thickeningModel thickeningModel (G.thickProj k) (z, w.proj.2) =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (G.proj k) z).prodMap
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) w.proj.2) :=
    mfderiv_prodMap ((G.proj_contMDiff k).mdifferentiableAt (by simp)) mdifferentiableAt_id
  have hsurj : Surjective
      (mfderiv thickeningModel thickeningModel (G.thickProj k) (z, w.proj.2)) := by
    rw [hd, mfderiv_id]
    exact (G.proj_orientation k z).bijective.surjective.prodMap Function.surjective_id
  obtain ⟨v, hv⟩ := hsurj w.2
  refine ⟨⟨(z, w.proj.2), v⟩, rfl, ?_⟩
  obtain ⟨⟨y, h⟩, x⟩ := w
  subst hz
  exact congrArg (Bundle.TotalSpace.mk (G.thickProj k (z, h))) hv

variable (α : StatedTangle S.punctured) (β : ∀ k, Tangle (G.piece k).punctured)

/-- The position in the glued surface of an end of a piece. -/
def endPosition (e : Σ k, (β k).End) : S.punctured × ℝ :=
  G.thickProj e.1 ((β e.1).endPoint e.2).proj

open scoped Classical in
/-- The positions over the cut: those of ends of pieces that are no ends of the tangle. -/
def crossings : Finset (S.punctured × ℝ) :=
  (Finset.univ.image (endPosition β)).filter fun y => y ∉ range fun q => (α.endPoint q).proj

variable {α β} (h : G.IsPreimage α.toTangle β)

include h in
/-- Over an end of the tangle lies exactly one end of a piece. -/
lemma existsUnique_end_over (q : α.End) :
    ∃! e : Σ k, (β k).End, endPosition β e = (α.endPoint q).proj := by
  obtain ⟨k, p, hp⟩ := exists_end_over h q
  refine ⟨⟨k, p⟩, hp, fun e he => ?_⟩
  obtain ⟨k', p'⟩ := e
  have hz := G.injective_off_cut ⟨k', ((β k').endPoint p').proj.1⟩ ⟨k, ((β k).endPoint p).proj.1⟩
    (congrArg Prod.fst (he.trans hp.symm)) fun c hc => by
      rw [show G.proj k' ((β k').endPoint p').proj.1 = (α.endPoint q).proj.1 from
        congrArg Prod.fst he] at hc
      exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (G.cutArc_isInterior c hc)
        (((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val).1 (α.isTangleBand.end_boundary q.1 q.2))
  obtain rfl : k' = k := congrArg Sigma.fst hz
  refine congrArg (Sigma.mk k') ((β k').endPoint_injective (Prod.ext ?_ ?_))
  · simpa using hz
  · exact (congrArg (fun w : S.punctured × ℝ => w.2) (he.trans hp.symm) :)

variable (hG : G.BoundaryOverCutOrBoundary)

include h hG in
/-- Over a crossing lie two ends of pieces. -/
lemma exists_two_ends_over {y : S.punctured × ℝ} (hy : y ∈ crossings α β) :
    ∃ e₀ e₁ : Σ k, (β k).End, e₀ ≠ e₁ ∧ endPosition β e₀ = y ∧ endPosition β e₁ = y ∧
      ∀ e, endPosition β e = y → e = e₀ ∨ e = e₁ := by
  classical
  obtain ⟨he, hn⟩ := Finset.mem_filter.1 hy
  obtain ⟨⟨k, p⟩, -, rfl⟩ := Finset.mem_image.1 he
  have hmem : G.framedProj k ((β k).endPoint p) ∈ α.support :=
    (h k).subset ((β k).endPoint_mem_support p)
  have hcut : ∃ c, ((endPosition β ⟨k, p⟩).1 : S.carrier) ∈ (G.cutArc c).inner := by
    refine (hG k _ ((β k).isTangleBand.end_boundary p.1 p.2)).resolve_left fun hb => hn ?_
    obtain ⟨q, hq⟩ := α.exists_endPoint_of_mem_support hmem hb
    exact ⟨q, congrArg (·.proj) hq⟩
  obtain ⟨hcard, hbd⟩ := G.fibre_cut (endPosition β ⟨k, p⟩).1 hcut
  obtain ⟨z₀, z₁, hne, hzs⟩ := Set.ncard_eq_two.1 hcard
  have hover : ∀ z : (Σ j, (G.piece j).punctured), G.proj z.1 z.2 = (endPosition β ⟨k, p⟩).1 →
      ∃ r : (β z.1).End, ((β z.1).endPoint r).proj = (z.2, (endPosition β ⟨k, p⟩).2) := by
    intro z hz
    obtain ⟨w, hw, hwp⟩ := exists_framedProj_eq_over (G.framedProj k ((β k).endPoint p)) z.1 z.2 hz
    have hws : w ∈ (β z.1).support := by rw [h z.1, mem_preimage, hwp]; exact hmem
    obtain ⟨r, rfl⟩ := (β z.1).exists_endPoint_of_mem_support hws (by
      rw [hw]
      exact (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (hbd z hz))
    exact ⟨r, hw⟩
  have hz₀ := hzs.symm.subset (mem_insert z₀ {z₁})
  have hz₁ := hzs.symm.subset (mem_insert_of_mem z₀ (mem_singleton z₁))
  obtain ⟨r₀, hr₀⟩ := hover z₀ hz₀
  obtain ⟨r₁, hr₁⟩ := hover z₁ hz₁
  have hpos : ∀ z : (Σ j, (G.piece j).punctured), G.proj z.1 z.2 = (endPosition β ⟨k, p⟩).1 →
      ∀ r : (β z.1).End, ((β z.1).endPoint r).proj = (z.2, (endPosition β ⟨k, p⟩).2) →
        endPosition β ⟨z.1, r⟩ = endPosition β ⟨k, p⟩ := fun z hz r hr => by
    show G.thickProj z.1 ((β z.1).endPoint r).proj = _
    rw [hr]
    exact Prod.ext hz rfl
  refine ⟨⟨z₀.1, r₀⟩, ⟨z₁.1, r₁⟩, fun e => hne ?_, hpos z₀ hz₀ r₀ hr₀, hpos z₁ hz₁ r₁ hr₁,
    fun e he' => ?_⟩
  · calc z₀ = (⟨z₀.1, ((β z₀.1).endPoint r₀).proj.1⟩ : Σ j, (G.piece j).punctured) := by rw [hr₀]
      _ = ⟨z₁.1, ((β z₁.1).endPoint r₁).proj.1⟩ :=
        congrArg (fun e : Σ j, (β j).End => (⟨e.1, ((β e.1).endPoint e.2).proj.1⟩ :
          Σ j, (G.piece j).punctured)) e
      _ = z₁ := by rw [hr₁]
  · obtain ⟨j, r⟩ := e
    have hjr : (⟨j, ((β j).endPoint r).proj.1⟩ : Σ j, (G.piece j).punctured) ∈
        ({z₀, z₁} : Set (Σ j, (G.piece j).punctured)) := hzs.subset (congrArg Prod.fst he' :)
    have h2 : ((β j).endPoint r).proj.2 = (endPosition β ⟨k, p⟩).2 :=
      (congrArg Prod.snd he' :)
    rcases hjr with rfl | rfl
    · exact .inl (congrArg (Sigma.mk j) ((β j).endPoint_injective (hr₀.symm ▸
        Prod.ext rfl h2)))
    · exact .inr (congrArg (Sigma.mk j) ((β j).endPoint_injective (hr₁.symm ▸
        Prod.ext rfl h2)))

/-- The end of a piece over an end of the tangle. -/
def endOver (q : α.End) : Σ k, (β k).End := (existsUnique_end_over h q).choose

lemma endPosition_endOver (q : α.End) : endPosition β (endOver h q) = (α.endPoint q).proj :=
  (existsUnique_end_over h q).choose_spec.1

lemma eq_endOver {q : α.End} {e : Σ k, (β k).End}
    (he : endPosition β e = (α.endPoint q).proj) : e = endOver h q :=
  (existsUnique_end_over h q).choose_spec.2 e he

/-- The two ends of pieces over a crossing. -/
def crossingEnd (x : crossings α β) : Bool → Σ k, (β k).End := fun j =>
  cond j (exists_two_ends_over h hG x.2).choose_spec.choose (exists_two_ends_over h hG x.2).choose

lemma endPosition_crossingEnd (x : crossings α β) (j : Bool) :
    endPosition β (crossingEnd h hG x j) = x.1 := by
  obtain ⟨-, h0, h1, -⟩ := (exists_two_ends_over h hG x.2).choose_spec.choose_spec
  cases j
  exacts [h0, h1]

/-- The ends of the pieces are one over each end of the tangle and two over each crossing. -/
def endEquiv : α.End ⊕ crossings α β × Bool ≃ Σ k, (β k).End :=
  Equiv.ofBijective (Sum.elim (endOver h) fun x => crossingEnd h hG x.1 x.2) <| by
    classical
    have hcross : ∀ (x : crossings α β) q, x.1 ≠ (α.endPoint q).proj := fun x q e =>
      (Finset.mem_filter.1 x.2).2 ⟨q, e.symm⟩
    constructor
    · rintro (q | ⟨x, i⟩) (q' | ⟨x', i'⟩) e
      · exact congrArg Sum.inl (α.endPoint_proj_inj ((endPosition_endOver h q).symm.trans
          ((congrArg (endPosition β) e).trans (endPosition_endOver h q'))))
      · exact absurd ((endPosition_crossingEnd h hG x' i').symm.trans
          ((congrArg (endPosition β) e).symm.trans (endPosition_endOver h q))) (hcross x' q)
      · exact absurd ((endPosition_crossingEnd h hG x i).symm.trans
          ((congrArg (endPosition β) e).trans (endPosition_endOver h q'))) (hcross x q')
      · obtain rfl : x = x' := Subtype.ext ((endPosition_crossingEnd h hG x i).symm.trans
          ((congrArg (endPosition β) e).trans (endPosition_crossingEnd h hG x' i')))
        have hne := (exists_two_ends_over h hG x.2).choose_spec.choose_spec.1
        cases i <;> cases i' <;> first | rfl | exact absurd e hne | exact absurd e.symm hne
    · intro e
      by_cases he : ∃ q, (α.endPoint q).proj = endPosition β e
      · obtain ⟨q, hq⟩ := he
        exact ⟨.inl q, (eq_endOver h hq.symm).symm⟩
      · have hx : endPosition β e ∈ crossings α β :=
          Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ e), he⟩
        rcases (exists_two_ends_over h hG hx).choose_spec.choose_spec.2.2.2 e rfl with r | r
        exacts [⟨.inr (⟨_, hx⟩, false), r.symm⟩, ⟨.inr (⟨_, hx⟩, true), r.symm⟩]

/-- The signs on the ends of the pieces that agree with `τ` over the ends of the tangle and are
positive at the end `c x` over a crossing `x` and negative at the other. -/
def choiceState (τ : α.End → ℤˣ) (c : crossings α β → Bool) (k : Fin G.numPieces)
    (p : (β k).End) : ℤˣ :=
  Sum.elim τ (fun x => if x.2 = c x.1 then 1 else -1) ((endEquiv h hG).symm ⟨k, p⟩)

/-- The arc of a piece through one of its ends. -/
abbrev arcOf (e : Σ k, (β k).End) : Σ k, Fin (β k).numArcs := ⟨e.1, e.2.1⟩

/-- The arc through the end over an end of the tangle that `τ` makes positive. -/
abbrev plusArc (τ : α.End → ℤˣ) (q : {q : α.End // τ q = 1}) : Σ k, Fin (β k).numArcs :=
  arcOf (endOver h q.1)

/-- The arc through one of the two ends over a crossing. -/
abbrev crossingArc (x : crossings α β) (j : Bool) : Σ k, Fin (β k).numArcs :=
  arcOf (crossingEnd h hG x j)

open scoped Classical in
/-- A choice makes every piece of value one exactly when no piece has a loop and every arc of a
piece gets exactly one positive end. -/
lemma prod_signValue_choiceState (τ : α.End → ℤˣ) (c : crossings α β → Bool) :
    ∏ k, (⟨β k, choiceState h hG τ c k⟩ : StatedTangle (G.piece k).punctured).signValue =
      if (∀ k, (β k).numLoops = 0) ∧ Bijective (StatedCharacter.choiceMap (plusArc h τ)
        (crossingArc h hG) c) then 1 else 0 := by
  let X := crossings α β
  let P := {q : α.End // τ q = 1}
  let arcOf : (Σ k, (β k).End) → Σ k, Fin (β k).numArcs := fun e => ⟨e.1, e.2.1⟩
  let a : P → Σ k, Fin (β k).numArcs := plusArc h τ
  let b : X → Bool → Σ k, Fin (β k).numArcs := crossingArc h hG
  let pos : P ⊕ X → Σ k, (β k).End := fun z =>
    endEquiv h hG (Sum.map Subtype.val (fun x => (x, c x)) z)
  have hpos : Injective pos := (endEquiv h hG).injective.comp (Sum.map_injective.2
    ⟨Subtype.val_injective, fun x y e => congrArg Prod.fst e⟩)
  have hst : ∀ e : Σ k, (β k).End, choiceState h hG τ c e.1 e.2 = 1 ↔ e ∈ range pos := by
    intro e
    obtain ⟨z, rfl⟩ := (endEquiv h hG).surjective e
    show Sum.elim _ _ ((endEquiv h hG).symm (endEquiv h hG z)) = 1 ↔ _
    rw [Equiv.symm_apply_apply]
    rcases z with q | ⟨x, j⟩
    · refine ⟨fun hq => ⟨.inl ⟨q, hq⟩, rfl⟩, ?_⟩
      rintro ⟨(r | r), e⟩ <;> have e' := (endEquiv h hG).injective e
      · exact (Sum.inl.inj e') ▸ r.2
      · simp at e'
    · constructor
      · intro hj
        by_cases hc : j = c x
        · exact ⟨.inr x, congrArg (endEquiv h hG) (by simp [hc])⟩
        · simp [hc] at hj
      · rintro ⟨(r | r), e⟩ <;> have e' := (endEquiv h hG).injective e
        · simp at e'
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj e')
          simp
  have hφ : StatedCharacter.choiceMap a b c = arcOf ∘ pos := funext fun z => by
    rcases z with q | x <;> rfl
  simp only [StatedTangle.signValue]
  rw [Finset.prod_boole (M₀ := ZMod 2)]
  suffices hiff : (∀ k ∈ (Finset.univ : Finset (Fin G.numPieces)),
      (⟨β k, choiceState h hG τ c k⟩ : StatedTangle (G.piece k).punctured).HasOppositeSigns) ↔
      (∀ k, (β k).numLoops = 0) ∧ Bijective (StatedCharacter.choiceMap a b c) by
    by_cases hp : (∀ k, (β k).numLoops = 0) ∧ Bijective (StatedCharacter.choiceMap a b c)
    · rw [if_pos hp, if_pos (hiff.2 hp)]
    · rw [if_neg hp, if_neg (mt hiff.1 hp)]
  refine ⟨fun hk => ⟨fun k => (hk k (Finset.mem_univ k)).1, ?_⟩,
    fun ⟨hl, hb⟩ k _ => ⟨hl k, fun i e => ?_⟩⟩
  · rw [hφ]
    refine ⟨fun z w e => hpos ?_, fun i => ?_⟩
    · have hz := (hst (pos z)).2 ⟨z, rfl⟩
      have hw := (hst (pos w)).2 ⟨w, rfl⟩
      replace e : arcOf (pos z) = arcOf (pos w) := e
      revert e hz hw
      generalize pos z = u
      generalize pos w = v
      intro hz hw e
      obtain ⟨k, i, d⟩ := u
      obtain ⟨k', i', d'⟩ := v
      obtain ⟨rfl, e⟩ := Sigma.mk.inj e
      obtain rfl : i = i' := eq_of_heq e
      have := (hk k (Finset.mem_univ k)).2 i
      cases d <;> cases d' <;> first | rfl | exact absurd (hz.trans hw.symm) this |
        exact absurd (hw.trans hz.symm) this
    · rcases Int.units_eq_one_or (choiceState h hG τ c i.1 (i.2, false)) with hs | hs
      · obtain ⟨z, hz⟩ := (hst ⟨i.1, (i.2, false)⟩).1 hs
        exact ⟨z, congrArg arcOf hz⟩
      · obtain ⟨z, hz⟩ := (hst ⟨i.1, (i.2, true)⟩).1
          ((Int.units_eq_one_or _).resolve_right fun e =>
          (hk i.1 (Finset.mem_univ _)).2 i.2 (hs.trans e.symm))
        exact ⟨z, congrArg arcOf hz⟩
  · change choiceState h hG τ c k (i, false) = choiceState h hG τ c k (i, true) at e
    rw [hφ] at hb
    obtain ⟨z, hz⟩ := hb.2 ⟨k, i⟩
    replace hz : arcOf (pos z) = ⟨k, i⟩ := hz
    have hone := (hst (pos z)).2 ⟨z, rfl⟩
    generalize hw : pos z = u at hz hone
    obtain ⟨k', i', d⟩ := u
    obtain ⟨rfl, hi⟩ := Sigma.mk.inj hz
    obtain rfl : i' = i := eq_of_heq hi
    obtain ⟨w, hw'⟩ := (hst ⟨k', (i', !d)⟩).1 (by
      rw [← hone]; cases d
      exacts [e.symm, e])
    obtain rfl : w = z := hb.1 (show arcOf (pos w) = arcOf (pos z) by rw [hw, hw'])
    have := hw.symm.trans hw'
    simp at this

include h in
/-- The image of a point of an inverse image is a point of the tangle. -/
lemma thickProj_mem_image {k : Fin G.numPieces} {z : (G.piece k).punctured × ℝ}
    (hz : z ∈ (β k).image) : G.thickProj k z ∈ α.image := by
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨_, (h k).subset hw, rfl⟩

include h in
/-- Every point of the tangle is the image of a point of an inverse image. -/
lemma exists_thickProj_eq {y : S.punctured × ℝ} (hy : y ∈ α.image) :
    ∃ k, ∃ z ∈ (β k).image, G.thickProj k z = y := by
  obtain ⟨w, hw, rfl⟩ := hy
  obtain ⟨k, q, rfl⟩ := G.exists_framedProj_eq w
  exact ⟨k, q.proj, ⟨q, by rw [h k]; exact hw, rfl⟩, rfl⟩

include h in
/-- If a piece has a loop, the glued tangle does not have opposite signs on arcs only. -/
lemma not_hasOppositeSigns_of_loop (τ : α.End → ℤˣ) {k₀ : Fin G.numPieces}
    (hk₀ : (β k₀).numLoops ≠ 0) :
    ¬(⟨α.toTangle, τ⟩ : StatedTangle S.punctured).HasOppositeSigns := fun hA => by
  let αT : StatedTangle S.punctured := ⟨α.toTangle, τ⟩
  let βT : ∀ k, StatedTangle (G.piece k).punctured := fun k => ⟨β k, fun _ => 1⟩
  have hcov := fun y (hy : y ∈ α.image) => exists_thickProj_eq h hy
  have himg := fun k z (hz : z ∈ (β k).image) => thickProj_mem_image h hz
  let l : Fin (β k₀).numLoops := ⟨0, Nat.pos_of_ne_zero hk₀⟩
  -- the indicator of the image of a loop of a piece
  let L : Set (S.punctured × ℝ) := G.thickProj k₀ '' (βT k₀).component (.inl l)
  let Rest : Set (S.punctured × ℝ) := ⋃ e : {e : Σ k, Fin (β k).numLoops ⊕ Fin (β k).numArcs //
    e ≠ ⟨k₀, .inl l⟩}, G.thickProj e.1.1 '' (βT e.1.1).component e.1.2
  have hcl : ∀ (k) (j : Fin (β k).numLoops ⊕ Fin (β k).numArcs),
      IsClosed (G.thickProj k '' (βT k).component j) := fun k j =>
    (((βT k).isCompact_component j).image_of_continuousOn
      ((Continuous.prodMk ((G.proj_contMDiff k).continuous.comp continuous_fst)
        continuous_snd).continuousOn)).isClosed
  have hdisj : Disjoint L Rest := Set.disjoint_left.2 fun y ⟨z, hz, hzy⟩ hy => by
    obtain ⟨⟨⟨k, j⟩, hne⟩, w, hw, hwy⟩ := mem_iUnion.1 hy
    obtain ⟨t, rfl⟩ := hz
    have hzi : (𝓡∂ 2).IsInteriorPoint ((β k₀).loop l t).proj.1 :=
      (β k₀).isTangleBand.loop_interior l t
    have he : (⟨k₀, ((β k₀).loop l t).proj.1⟩ : Σ j, (G.piece j).punctured) = ⟨k, w.1⟩ := by
      refine G.injective_off_cut _ _ (congrArg Prod.fst (hzy.trans hwy.symm) :) fun c hc => ?_
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hzi
        ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2
          ((G.fibre_cut _ ⟨c, hc⟩).2 ⟨k₀, ((β k₀).loop l t).proj.1⟩ rfl))
    obtain rfl : k₀ = k := congrArg Sigma.fst he
    have hw' : ((β k₀).loop l t).proj = w :=
      Prod.ext (by simpa using he) ((congrArg Prod.snd (hzy.trans hwy.symm)) :)
    refine Set.disjoint_left.1 ((βT k₀).pairwise_disjoint_component
      (i := .inl l) (fun e => hne ?_)) ⟨t, rfl⟩ (hw' ▸ hw)
    exact congrArg (Sigma.mk k₀) e.symm
  obtain ⟨g, hg, hgc⟩ := StatedCharacter.exists_continuousOn_eqOn_const
    (fun j : Bool => cond j L Rest)
    (fun j => by cases j
                 exacts [isClosed_iUnion_of_finite fun e => hcl _ _, hcl _ _])
    (fun i j hij => by
      cases i <;> cases j <;> first | exact absurd rfl hij | exact hdisj | exact hdisj.symm)
    (fun j => cond j 1 0)
  have hsub : α.image ⊆ ⋃ j : Bool, cond j L Rest := fun y hy => by
    obtain ⟨k, z, hz, rfl⟩ := hcov y hy
    rw [← (βT k).iUnion_component] at hz
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    by_cases he : (⟨k, j⟩ : Σ k, Fin (β k).numLoops ⊕ Fin (β k).numArcs) = ⟨k₀, .inl l⟩
    · refine mem_iUnion.2 ⟨true, ?_⟩
      obtain ⟨rfl, e⟩ := Sigma.mk.inj he
      exact ⟨z, eq_of_heq e ▸ hj, rfl⟩
    · exact mem_iUnion.2 ⟨false, mem_iUnion.2 ⟨⟨_, he⟩, z, hj, rfl⟩⟩
  have h0 : G.thickProj k₀ ((β k₀).loop l 0).proj ∈ L := ⟨_, ⟨0, rfl⟩, rfl⟩
  have hzero := ((StatedTangle.hasOppositeSigns_iff_determines αT).1 hA).1 g (hg.mono hsub)
    fun y hy => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub (αT.plusPoints_subset_image hy))
      cases j
      · exact hgc false hj
      · exfalso
        obtain ⟨z, ⟨t, rfl⟩, e⟩ := hj
        have := G.isInteriorPoint_proj ((β k₀).isTangleBand.loop_interior l t)
        rw [show G.proj k₀ ((β k₀).loop l t).proj.1 = y.1 from congrArg Prod.fst e] at this
        exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 this
          (αT.isBoundaryPoint_of_mem_plusPoints hy)
  exact one_ne_zero ((hgc true h0).symm.trans
    (hzero (himg k₀ _ ⟨_, .inl (mem_iUnion.2 ⟨l, 0, rfl⟩), rfl⟩)))

/-- The part of the tangle under an arc of a piece. -/
def arcShadow (β : ∀ k, Tangle (G.piece k).punctured) (i : Σ k, Fin (β k).numArcs) :
    Set (S.punctured × ℝ) :=
  G.thickProj i.1 '' (⟨β i.1, fun _ => 1⟩ : StatedTangle (G.piece i.1).punctured).component
    (.inr i.2)

include h in
/-- Without loops in the pieces the tangle is covered by the parts under their arcs. -/
lemma exists_mem_arcShadow (hl : ∀ k, (β k).numLoops = 0) {y : S.punctured × ℝ}
    (hy : y ∈ α.image) : ∃ i, y ∈ arcShadow β i := by
  obtain ⟨k, z, hz, rfl⟩ := exists_thickProj_eq h hy
  rw [← (⟨β k, fun _ => 1⟩ : StatedTangle (G.piece k).punctured).iUnion_component] at hz
  obtain ⟨(j | j), hj⟩ := mem_iUnion.1 hz
  · exact absurd j.isLt (by have := hl k; dsimp only at j ⊢; omega)
  · exact ⟨⟨k, j⟩, z, hj, rfl⟩

include h in
lemma arcShadow_subset (i : Σ k, Fin (β k).numArcs) : arcShadow β i ⊆ α.image := by
  rintro _ ⟨z, hz, rfl⟩
  exact thickProj_mem_image h
    ((⟨β i.1, fun _ => 1⟩ : StatedTangle (G.piece i.1).punctured).component_subset_image _ hz)

lemma endPosition_mem_arcShadow (e : Σ k, (β k).End) :
    endPosition β e ∈ arcShadow β (arcOf e) :=
  ⟨_, (⟨β e.1, fun _ => 1⟩ : StatedTangle (G.piece e.1).punctured).endPoint_mem_component e.2, rfl⟩

include h hG in
/-- Values on the arcs of the pieces without jumps over the crossings form a continuous function
on the tangle. -/
lemma exists_glued_function (hl : ∀ k, (β k).numLoops = 0)
    (f : (Σ k, Fin (β k).numArcs) → ZMod 2)
    (hf : ∀ x, f (crossingArc h hG x false) + f (crossingArc h hG x true) = 0) :
    ∃ g, ContinuousOn g α.image ∧ ∀ i, EqOn g (fun _ => f i) (arcShadow β i) := by
  classical
  let ι := Σ k, Fin (β k).numArcs
  let arcOf : (Σ k, (β k).End) → ι := fun e => ⟨e.1, e.2.1⟩
  let b : crossings α β → Bool → ι := crossingArc h hG
  let βT : ∀ k, StatedTangle (G.piece k).punctured := fun k => ⟨β k, fun _ => 1⟩
  let comp : ι → Set (S.punctured × ℝ) := arcShadow β
  have hcomp := fun y (hy : y ∈ α.image) => exists_mem_arcShadow h hl hy
  have hagree : ∀ i i' y, y ∈ comp i → y ∈ comp i' → f i = f i' := by
    rintro ⟨k, i⟩ ⟨k', i'⟩ y ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
    by_cases hzz : (⟨k, z.1⟩ : Σ j, (G.piece j).punctured) = ⟨k', z'.1⟩
    · obtain rfl : k = k' := congrArg Sigma.fst hzz
      obtain rfl : z = z' := Prod.ext (by simpa using hzz) (congrArg Prod.snd e.symm :)
      by_contra hne
      exact Set.disjoint_left.1 ((βT k).pairwise_disjoint_component
        (fun hh => hne (congrArg (fun i => f ⟨k, i⟩) (Sum.inr.inj hh)))) hz hz'
    · obtain ⟨c, hc⟩ : ∃ c, (G.proj k z.1 : S.carrier) ∈ (G.cutArc c).inner := by
        by_contra hn
        push Not at hn
        exact hzz (G.injective_off_cut ⟨k, z.1⟩ ⟨k', z'.1⟩ (congrArg Prod.fst e).symm hn)
      have hbd := (G.fibre_cut _ ⟨c, hc⟩).2
      obtain ⟨w, hw, rfl⟩ := (βT k).component_subset_image _ hz
      obtain ⟨r, rfl⟩ := (β k).exists_endPoint_of_mem_support hw
        ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (hbd ⟨k, w.proj.1⟩ rfl))
      obtain ⟨w', hw', rfl⟩ := (βT k').component_subset_image _ hz'
      obtain ⟨r', rfl⟩ := (β k').exists_endPoint_of_mem_support hw'
        ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2
          (hbd ⟨k', w'.proj.1⟩ (congrArg Prod.fst e)))
      have hr : ∀ {j} (r : (β j).End) {i}, ((β j).endPoint r).proj ∈ (βT j).component (.inr i) →
          r.1 = i := fun {j} r {i} hm => by
        by_contra hne
        exact Set.disjoint_left.1 ((βT j).pairwise_disjoint_component
          (fun hh => hne (Sum.inr.inj hh))) ((βT j).endPoint_mem_component r) hm
      obtain rfl := hr r hz
      obtain rfl := hr r' hz'
      show f (arcOf ⟨k, r⟩) = f (arcOf ⟨k', r'⟩)
      obtain ⟨u, hu⟩ := (endEquiv h hG).surjective ⟨k, r⟩
      obtain ⟨v, hv⟩ := (endEquiv h hG).surjective ⟨k', r'⟩
      have hp : endPosition β ⟨k, r⟩ = endPosition β ⟨k', r'⟩ := e.symm
      rcases u with q | ⟨x, j⟩
      · exact congrArg (fun e => f (arcOf e)) ((hu.symm.trans rfl).trans
          (eq_endOver h (hp.symm.trans (by rw [← hu]; exact endPosition_endOver h q))).symm)
      rcases v with q | ⟨x', j'⟩
      · exact congrArg (fun e => f (arcOf e)) ((eq_endOver h (hp.trans
          (by rw [← hv]; exact endPosition_endOver h q))).trans hv)
      obtain rfl : x = x' := Subtype.ext (by
        rw [← endPosition_crossingEnd h hG x j, ← endPosition_crossingEnd h hG x' j']
        exact (congrArg (endPosition β) hu).trans (hp.trans (congrArg (endPosition β) hv).symm))
      rw [← hu, ← hv]
      show f (b x j) = f (b x j')
      have := CharTwo.add_eq_zero.1 (hf x)
      cases j <;> cases j' <;> first | rfl | exact this | exact this.symm
  refine ⟨fun y => if hy : ∃ i, y ∈ comp i then f hy.choose else 0, ?_, fun i y hy => ?_⟩
  · refine ((locallyFinite_of_finite comp).continuousOn_iUnion
      (fun i => (((βT i.1).isCompact_component _).image_of_continuousOn
        ((Continuous.prodMk ((G.proj_contMDiff i.1).continuous.comp continuous_fst)
          continuous_snd).continuousOn)).isClosed) fun i => ?_).mono
      fun y hy => mem_iUnion.2 (hcomp y hy)
    refine (continuousOn_const (c := f i)).congr fun y hy => ?_
    simp only [dif_pos (show ∃ i, y ∈ comp i from ⟨i, hy⟩)]
    exact hagree _ _ y (Exists.choose_spec (⟨i, hy⟩ : ∃ i, y ∈ comp i)) hy
  · simp only [dif_pos (show ∃ i, y ∈ comp i from ⟨i, hy⟩)]
    exact hagree _ _ y (Exists.choose_spec (⟨i, hy⟩ : ∃ i, y ∈ comp i)) hy

/-- With opposite signs on each arc there is one positive end for each arc. -/
lemma card_plusEnds {τ : α.End → ℤˣ}
    (hA : (⟨α.toTangle, τ⟩ : StatedTangle S.punctured).HasOppositeSigns) :
    Fintype.card {q : α.End // τ q = 1} = α.numArcs := by
  let P := {q : α.End // τ q = 1}
  let pick : Fin α.numArcs → Bool := fun i => decide (τ (i, false) ≠ 1)
  have hp : ∀ i, τ (i, pick i) = 1 := fun i => by
    by_cases h0 : τ (i, false) = 1
    · simp [pick, h0]
    · simp only [pick, ne_eq, h0, not_false_eq_true, decide_true]
      exact (Int.units_eq_one_or _).resolve_right fun h1 =>
        hA.2 i (((Int.units_eq_one_or _).resolve_left h0).trans h1.symm)
  refine Eq.trans ?_ (Fintype.card_fin α.numArcs)
  refine (Fintype.card_of_bijective (f := fun i => (⟨(i, pick i), hp i⟩ : P))
    ⟨fun i j e => congrArg (fun q : P => q.1.1) e, fun ⟨⟨i, d⟩, hd⟩ =>
      ⟨i, Subtype.ext (Prod.ext rfl ?_)⟩⟩).symm
  by_contra hne
  have := hp i
  have hne' : pick i = !d := by cases d <;> cases hb : pick i <;> simp_all
  rw [hne'] at this
  cases d
  exacts [hA.2 i (hd.trans this.symm), hA.2 i (this.trans hd.symm)]

include h hG in
open scoped Classical in
/-- The value one is attained by as many choices over the crossings, modulo two, as the value of
the glued tangle. -/
theorem sum_prod_signValue (τ : α.End → ℤˣ) :
    ∑ c : crossings α β → Bool,
        ∏ k, (⟨β k, choiceState h hG τ c k⟩ : StatedTangle (G.piece k).punctured).signValue =
      (⟨α.toTangle, τ⟩ : StatedTangle S.punctured).signValue := by
  let X := crossings α β
  let P := {q : α.End // τ q = 1}
  let ι := Σ k, Fin (β k).numArcs
  let a : P → ι := plusArc h τ
  let b : X → Bool → ι := crossingArc h hG
  let αT : StatedTangle S.punctured := ⟨α.toTangle, τ⟩
  let βT : ∀ k, StatedTangle (G.piece k).punctured := fun k => ⟨β k, fun _ => 1⟩
  simp only [prod_signValue_choiceState h hG]
  by_cases hl : ∀ k, (β k).numLoops = 0
  swap
  · rw [Finset.sum_eq_zero fun c _ => if_neg fun hc => hl hc.1, eq_comm]
    obtain ⟨k₀, hk₀⟩ := not_forall.1 hl
    exact if_neg (not_hasOppositeSigns_of_loop h τ hk₀)
  simp only [and_iff_right hl]
  rw [StatedCharacter.sum_bijective_choices]
  let comp : ι → Set (S.punctured × ℝ) := arcShadow β
  have hsubi : ∀ i, comp i ⊆ α.image := arcShadow_subset h
  have hend := endPosition_mem_arcShadow (β := β)
  have hcomp := fun y (hy : y ∈ α.image) => exists_mem_arcShadow h hl hy
  have glue := exists_glued_function h hG hl
  have hPpos : ∀ q : P, (α.endPoint q.1).proj ∈ comp (a q) := fun q => by
    rw [← endPosition_endOver h q.1]; exact hend _
  have hplus : ∀ y ∈ αT.plusPoints, ∃ q : P, y = (α.endPoint q.1).proj := by
    rintro y ⟨q, hq⟩
    exact ⟨⟨q, congrArg Prod.snd hq⟩, (congrArg Prod.fst hq).symm⟩
  refine if_congr ⟨fun ⟨hcard, hker⟩ => ?_, fun hA => ?_⟩ rfl rfl
  · refine (StatedTangle.hasOppositeSigns_iff_determines αT).2
      ⟨fun g hg hg0 y hy => ?_, fun φ => ?_⟩
    · let f : ι → ZMod 2 := fun i => g (endPosition β ⟨i.1, (i.2, false)⟩)
      have hf : ∀ i, ∀ y ∈ comp i, g y = f i := fun i y hy =>
        (((βT i.1).isPreconnected_component (.inr i.2)).image _
          ((Continuous.prodMk ((G.proj_contMDiff i.1).continuous.comp continuous_fst)
            continuous_snd).continuousOn)).constant (hg.mono (hsubi i)) hy
          (hend ⟨i.1, (i.2, false)⟩)
      have hf0 := hker f
        (fun q => (hf _ _ (hPpos q)).symm.trans (hg0 ⟨q.1, Prod.ext rfl q.2⟩))
        (fun x => by
          rw [← hf (b x false) _ (endPosition_crossingEnd h hG x false ▸ hend _),
            ← hf (b x true) _ (endPosition_crossingEnd h hG x true ▸ hend _)]
          exact CharTwo.add_self_eq_zero _)
      obtain ⟨i, hi⟩ := hcomp y hy
      rw [hf i y hi, hf0]
      rfl
    · let row : P ⊕ X → (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        Sum.elim (fun q => LinearMap.proj (a q)) fun x =>
          (LinearMap.proj (b x false) : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2) + LinearMap.proj (b x true)
      let Φ : (ι → ZMod 2) →ₗ[ZMod 2] (P ⊕ X → ZMod 2) := LinearMap.pi row
      have hinj : Injective Φ := LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun f hf =>
        hker f (fun q => congrFun hf (.inl q)) fun x => congrFun hf (.inr x))
      obtain ⟨f, hf⟩ := ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simpa [ι, P, X] using hcard.symm)).1 hinj)
          (Sum.elim (fun q => φ (α.endPoint q.1).proj) 0)
      obtain ⟨g, hg, hgc⟩ := glue f fun x => congrFun hf (.inr x)
      refine ⟨g, hg, fun y hy => ?_⟩
      obtain ⟨q, rfl⟩ := hplus y hy
      exact (hgc _ (hPpos q)).trans (congrFun hf (.inl q))
  · refine ⟨?_, fun f hfa hfb => ?_⟩
    · have h1 := Fintype.card_congr (endEquiv h hG)
      have h2 : Fintype.card P = α.numArcs := card_plusEnds hA
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma,
        Fintype.card_fin, ← Finset.sum_mul] at h1
      refine Eq.trans ?_ (Fintype.card_sigma.trans
        (Finset.sum_congr rfl fun k _ => Fintype.card_fin _)).symm
      change Fintype.card P + Fintype.card X = _
      rw [h2]
      have h3 : (α.numArcs + Fintype.card X) * 2 = (∑ k, (β k).numArcs) * 2 := by
        rw [← h1]; ring
      omega
    · obtain ⟨g, hg, hgc⟩ := glue f hfb
      have hzero := ((StatedTangle.hasOppositeSigns_iff_determines αT).1 hA).1 g hg fun y hy => by
        obtain ⟨q, rfl⟩ := hplus y hy
        exact (hgc _ (hPpos q)).trans (hfa q)
      funext i
      have hy := hend ⟨i.1, (i.2, false)⟩
      exact (hgc i hy).symm.trans (hzero (hsubi i hy))

end Canon.SurfaceGluing

end
