/-
The labels of a traced word and the components of the points of its trace.
-/
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ColourTrace
import Canon.Other.Proofs.Lemmas.Knot.Tangle.LabelledNumbering
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedConnected
import Canon.Other.Proofs.Lemmas.Knot.Tangle.TracedProjection

/-!
# The numbered diagram of a traced word

A word traced along a link can be coloured by the components of the points of the trace.  When
its labels are those of its components, this colouring is a function of the labels, and the word
so renamed is a numbered diagram of the blackboard framed link.

## Main results

* `HandleCalculus.ChainMail.exists_componentColours`: the colouring by components.
* `HandleCalculus.ChainMail.exists_isNumberedDiagram_of_traced`
-/

open Set
open Canon (Link TangleEnd SlicedTangle)
open Canon.SlicedTangle

noncomputable section

namespace HandleCalculus.ChainMail

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {κ : Type} {κ' : Type} {L : Link}

/-- Both ends of a run lie on one component. -/
theorem mem_range_of_dirLeads {d : Bool} {p q : E} (h : L.DirLeads d p q)
    {i : Fin L.numComponents} (hp : p ∈ range (L.curve i)) : q ∈ range (L.curve i) := by
  obtain ⟨u, rfl⟩ := hp
  cases d <;> obtain ⟨j, s, t, -, hs, ht, -⟩ := h
  · obtain ⟨rfl, -⟩ := L.eq_imp _ _ _ _ ht
    exact ⟨s, hs⟩
  · obtain ⟨rfl, -⟩ := L.eq_imp _ _ _ _ hs
    exact ⟨t, ht⟩

/-- The points of a line lie on the components with which its ends are paired. -/
abbrev OnComponents (S : List (TangleEnd (κ × Fin L.numComponents))) (P : List E) : Prop :=
  List.Forall₂ (fun a p => p ∈ range (L.curve a.1.2)) S P

theorem TracedStrands.onComponents {l : List (TangleEnd κ)} {P Q : List E}
    (h : TracedStrands L l P Q) {S : List (TangleEnd (κ × Fin L.numComponents))}
    (hP : OnComponents S P) : OnComponents S Q := by
  induction h generalizing S with
  | nil => exact hP
  | cons hm _ ih =>
    cases hP with
    | cons ha hS =>
      refine .cons ?_ (ih hS)
      rcases hm with rfl | hm
      exacts [ha, mem_range_of_dirLeads hm ha]

/-- A pairing of ends with components splits along the line. -/
theorem exists_split_onComponents {S : List (TangleEnd (κ × Fin L.numComponents))} {P P' : List E}
    (h : OnComponents S (P ++ P')) :
    ∃ S₁ S₂, S = S₁ ++ S₂ ∧ OnComponents S₁ P ∧ OnComponents S₂ P' := by
  refine ⟨S.take P.length, S.drop P.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
  · have := List.forall₂_take P.length h
    rwa [List.take_left] at this
  · have := List.forall₂_drop P.length h
    rwa [List.drop_left] at this

/-- Pairings of two parts make one of the line. -/
theorem OnComponents.append {S S' : List (TangleEnd (κ × Fin L.numComponents))} {P P' : List E}
    (h : OnComponents S P) (h' : OnComponents S' P') : OnComponents (S ++ S') (P ++ P') := by
  induction h with
  | nil => exact h'
  | cons ha _ ih => exact .cons ha ih

/-- Two parts of a line are told apart by the length of the first. -/
theorem map_fst_split {S₁ S₂ : List (TangleEnd (κ × κ'))} {l l' : List (TangleEnd κ)}
    (h : (S₁ ++ S₂).map (Prod.map Prod.fst id) = l ++ l') (hl : S₁.length = l.length) :
    S₁.map (Prod.map Prod.fst id) = l ∧ S₂.map (Prod.map Prod.fst id) = l' := by
  rw [List.map_append] at h
  exact List.append_inj h (by simpa using hl)

/-- The pairs of labels of two points of a crossing. -/
abbrev CrossingOn (l : (κ × Fin L.numComponents) × (κ × Fin L.numComponents)) (x : E × E) : Prop :=
  x.1 ∈ range (L.curve l.1.2) ∧ x.2 ∈ range (L.curve l.2.2)

/-- A slice coloured by the components of the points of its trace. -/
theorem exists_componentColours_slice {x : Slice κ (NoCoupon κ)} {P Q : List E}
    {X : List (E × E)} (h : TracedSlice L x P Q X)
    {S : List (TangleEnd (κ × Fin L.numComponents))} (hS : S.map (Prod.map Prod.fst id) = x.src)
    (hP : OnComponents S P) :
    ∃ y : Slice (κ × Fin L.numComponents) (NoCoupon _), y.src = S ∧
      (y.colourStrands Prod.fst : Slice κ (NoCoupon κ)) = x ∧ OnComponents y.tgt Q ∧
      List.Forall₂ CrossingOn y.crossingLabels.toList X := by
  obtain ⟨-, Pl, Pm, Pr, Ql, Qm, Qr, rfl, rfl, hl, hr, hg⟩ := h
  obtain ⟨Sl, S', rfl, hPl, hP'⟩ := exists_split_onComponents hP
  obtain ⟨Sm, Sr, rfl, hPm, hPr⟩ := exists_split_onComponents hP'
  obtain ⟨hSl, hS'⟩ := map_fst_split hS (hPl.length_eq.trans hl.length.1)
  obtain ⟨l, g, r⟩ := x
  dsimp only at hl hr hg hSl hS'
  have hmid : Sm.length = g.src.length := by
    have h₁ := congrArg List.length hS'
    have h₂ := hPr.length_eq.trans hr.length.1
    simp only [List.length_map, List.length_append] at h₁
    omega
  obtain ⟨hSm, hSr⟩ := map_fst_split hS' hmid
  have hQl := TracedStrands.onComponents hl hPl
  have hQr := TracedStrands.onComponents hr hPr
  subst hSl hSr
  cases g with
  | coupon box => exact nomatch box
  | crossing a b o =>
    obtain ⟨pa, pb, qa, qb, xa, xb, rfl, rfl, rfl, ⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩, -⟩ := hg
    match Sm, hPm, hSm with
    | [a', b'], .cons ha (.cons hb .nil), hSm =>
      simp only [List.map_cons, List.map_nil, Generator.src, List.cons.injEq] at hSm
      obtain ⟨rfl, rfl, -⟩ := hSm
      refine ⟨⟨Sl, .crossing a' b' o, Sr⟩, rfl, rfl, ?_, ?_⟩
      · exact OnComponents.append hQl (OnComponents.append
          (.cons (mem_range_of_dirLeads hb₂ (mem_range_of_dirLeads hb₁ hb))
            (.cons (mem_range_of_dirLeads ha₂ (mem_range_of_dirLeads ha₁ ha)) .nil)) hQr)
      · cases o <;>
          exact .cons
            (by first
              | exact ⟨mem_range_of_dirLeads ha₁ ha, mem_range_of_dirLeads hb₁ hb⟩
              | exact ⟨mem_range_of_dirLeads hb₁ hb, mem_range_of_dirLeads ha₁ ha⟩) .nil
  | cup a =>
    obtain ⟨qa, qb, rfl, rfl, rfl, -, hqq⟩ := hg
    match Sm, hPm with
    | [], _ =>
      obtain ⟨i, hi⟩ := mem_iUnion.1 (Canon.Link.DirLeads.mem_image hqq).2
      refine ⟨⟨Sl, .cup ((a.1, i), a.2), Sr⟩, ?_, rfl, ?_, .nil⟩
      · simp [Slice.src, Generator.src]
      · exact OnComponents.append hQl (OnComponents.append
          (.cons hi (.cons (mem_range_of_dirLeads hqq.symm hi) .nil)) hQr)
  | cap a =>
    obtain ⟨pa, pb, rfl, rfl, rfl, -, hpp⟩ := hg
    match Sm, hPm, hSm with
    | [a', b'], .cons ha (.cons hb .nil), hSm =>
      simp only [List.map_cons, List.map_nil, Generator.src, List.cons.injEq] at hSm
      obtain ⟨rfl, hb', -⟩ := hSm
      have hbb : b' = TangleEnd.flip a' := by
        obtain ⟨⟨u, i⟩, d⟩ := a'
        obtain ⟨⟨u', i'⟩, d'⟩ := b'
        obtain ⟨v, hv⟩ := mem_range_of_dirLeads hpp ha
        obtain ⟨w, hw⟩ := hb
        obtain ⟨rfl, -⟩ := L.eq_imp _ _ _ _ (hv.trans hw.symm)
        simp only [TangleEnd.flip, Prod.map, Prod.mk.injEq, id_eq] at hb' ⊢
        exact ⟨⟨hb'.1, trivial⟩, hb'.2⟩
      subst hbb
      refine ⟨⟨Sl, .cap a', Sr⟩, rfl, rfl, ?_, .nil⟩
      exact OnComponents.append hQl hQr

/-- **The colours by components**: a traced word and a pairing of its lower line with components
give a word of pairs over it, whose crossings have the components of the points of the trace. -/
theorem exists_componentColours {w : List (Slice κ (NoCoupon κ))} {P Q : List E}
    {X : List (E × E)} (h : Traced L w P Q X) :
    ∀ {s t : List (TangleEnd κ)}, IsPath s w t →
    ∀ {S : List (TangleEnd (κ × Fin L.numComponents))}, S.map (Prod.map Prod.fst id) = s →
      OnComponents S P →
      ∃ (v : List (Slice (κ × Fin L.numComponents) (NoCoupon _))) (T : List _),
        IsPath S v T ∧ recolour Prod.fst v = w ∧ OnComponents T Q ∧
        List.Forall₂ CrossingOn (v.filterMap Slice.crossingLabels) X := by
  induction h with
  | nil P =>
    intro s t _ S _ hP
    exact ⟨[], S, rfl, rfl, hP, .nil⟩
  | cons hx _ ih =>
    intro s t hp S hS hP
    obtain ⟨y, hy, hyx, hQ, hX⟩ := exists_componentColours_slice hx (hS.trans hp.1.symm) hP
    obtain ⟨v, T, hv, hvw, hT, hY⟩ := ih hp.2
      (show y.tgt.map (Prod.map Prod.fst id) = _ by rw [← hyx, Slice.tgt_colourStrands]) hQ
    refine ⟨y :: v, T, ⟨hy, hv⟩, by rw [recolour, List.map_cons, hyx]; exact congrArg _ hvw, hT, ?_⟩
    cases hc : y.crossingLabels with
    | none =>
      rw [hc] at hX
      cases hX
      simpa [hc] using hY
    | some l =>
      rw [hc] at hX
      cases hX with
      | cons h₁ h₂ =>
        cases h₂
        simpa [hc] using List.Forall₂.cons h₁ hY

/-- A trace does not look at the labels. -/
theorem Traced.recolour {w : List (Slice κ (NoCoupon κ))} {P Q : List E}
    {X : List (E × E)} (f : κ → κ') (h : Traced L w P Q X) :
    Traced L (SlicedTangle.recolour f w) P Q X := by
  have hstr : ∀ {l : List (TangleEnd κ)} {P Q : List E}, TracedStrands L l P Q →
      TracedStrands L (l.map (Prod.map f id)) P Q := by
    intro l P Q h
    induction h with
    | nil => exact .nil
    | cons hm _ ih => exact .cons hm ih
  induction h with
  | nil P => exact .nil P
  | @cons x w P Q R X Y hx _ ih =>
    refine Traced.cons ?_ ih
    obtain ⟨hs, Pl, Pm, Pr, Ql, Qm, Qr, hP, hQ, hl, hr, hg⟩ := hx
    refine ⟨hs, Pl, Pm, Pr, Ql, Qm, Qr, hP, hQ, hstr hl, hstr hr, ?_⟩
    obtain ⟨l, g, r⟩ := x
    cases g with
    | coupon box => exact nomatch box
    | _ => exact hg

/-- The pairs of crossing labels of a word renamed. -/
theorem crossingLabels_recolour (f : κ → κ') (v : List (Slice κ (NoCoupon κ))) :
    (SlicedTangle.recolour f v).filterMap Slice.crossingLabels =
      (v.filterMap Slice.crossingLabels).map (Prod.map f f) := by
  rw [List.filterMap_map, List.map_filterMap]
  refine List.filterMap_congr fun x _ => ?_
  obtain ⟨l, g, r⟩ := x
  cases g with
  | coupon box => exact nomatch box
  | crossing a b o => cases o <;> rfl
  | _ => rfl

variable {m : ℕ} {X : List (E × E)}

/-- **The numbered diagram of a traced word** whose labels are those of its components: the
labels are renamed by the components of the points at the crossings. -/
theorem exists_isNumberedDiagram_of_traced (d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] [])
    (hd : d.IsComponentLabelled) (hT : Traced L d.slices [] [] X)
    (himm : ∀ i t, deriv (L.shadow i) t ≠ 0)
    (hnodup : (X.map fun x => Canon.groundPoint x.1).Nodup)
    (hcover : ∀ i u, L.IsDoublePoint (i, u) → ∃ x ∈ X, L.curve i u = x.1 ∨ L.curve i u = x.2)
    (hex : ∀ i, ∃ u, L.IsDoublePoint (i, u)) :
    ∃ σ : Fin m ≃ Fin L.numComponents,
      IsNumberedDiagram (F := L.blackboard himm)
        (d.colourStrands σ :
          SlicedTangle (Fin L.numComponents) (NoCoupon (Fin L.numComponents)) [] []) ∧
      List.Forall₂ (fun l x => x.1 ∈ range (L.curve (σ l.1)) ∧ x.2 ∈ range (L.curve (σ l.2)))
        d.crossingLabels X := by
  obtain ⟨v, T, hv, hvw, hTQ, hX⟩ := exists_componentColours hT d.isPath (S := []) rfl .nil
  cases hTQ
  have tgt : ∀ x ∈ v, ∀ a ∈ x.src ++ x.tgt, ∃ y ∈ v, a ∈ y.tgt := fun x hx a ha =>
    (exists_mem_tgt hv x hx a ha).resolve_left List.not_mem_nil
  have occ : ∀ i, ∃ x ∈ v, ∃ a ∈ x.src ++ x.tgt, a.1.1 = i := fun i => by
    obtain ⟨x, hx, a, ha, rfl⟩ := hd.2 i
    rw [← hvw] at hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    rw [Slice.src_colourStrands, Slice.tgt_colourStrands, ← List.map_append] at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact ⟨z, hz, b, hb, rfl⟩
  choose xo hxo ao hao hfst using occ
  let σ : Fin m → Fin L.numComponents := fun i => (ao i).1.2
  have hσ : ∀ x ∈ v, ∀ a ∈ x.src ++ x.tgt, σ a.1.1 = a.1.2 := fun x hx a ha => by
    obtain ⟨y, hy, h⟩ := tgt x hx a ha
    obtain ⟨y', hy', h'⟩ := tgt _ (hxo a.1.1) _ (hao a.1.1)
    exact congrArg Prod.snd
      (hd.colourConnected Prod.fst v hv hvw y' hy' _ h' y hy a h (hfst a.1.1))
  have hlab : List.Forall₂ (fun l x => x.1 ∈ range (L.curve (σ l.1)) ∧
      x.2 ∈ range (L.curve (σ l.2))) d.crossingLabels X := by
    show List.Forall₂ _ (d.slices.filterMap Slice.crossingLabels) X
    rw [← hvw, crossingLabels_recolour, List.forall₂_map_left_iff]
    refine List.forall₂_iff_get.2 ⟨hX.length_eq, fun i h₁ h₂ => ?_⟩
    obtain ⟨y, hy, hyl⟩ := List.mem_filterMap.1 (List.get_mem _ ⟨i, h₁⟩)
    have key := (List.forall₂_iff_get.1 hX).2 i h₁ h₂
    generalize List.get _ (⟨i, h₁⟩ : Fin _) = l at hyl key ⊢
    have hσy := hσ y hy
    obtain ⟨yl, g, yr⟩ := y
    cases g with
    | coupon box => exact nomatch box
    | cup a | cap a => cases hyl
    | crossing a b o =>
      have ha := hσy a (by simp [Slice.src, Generator.src])
      have hb := hσy b (by simp [Slice.src, Generator.src])
      simp only [Slice.crossingLabels, Option.some.injEq] at hyl
      subst hyl
      cases o <;>
        simp only [Prod.map, ha, hb, if_true, Bool.false_eq_true, if_false] at key ⊢ <;> exact key
  obtain ⟨hgen, st, hP, -⟩ := Traced.exists_isProjectionVia d hT himm hnodup hcover (.inl hex)
  have hm : m = L.numComponents := hd.1.symm.trans
    (Canon.LinkDiagram.IsProjectionOf.numComponents_eq ⟨hgen, st, hP⟩)
  have hsurj : Function.Surjective σ := fun j => by
    obtain ⟨u, hu⟩ := hex j
    obtain ⟨x, hx, hxu⟩ := hcover j u hu
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨h₁, h₂⟩ := (List.forall₂_iff_get.1 hlab).2 k (hlab.length_eq ▸ hk) hk
    rcases hxu with e | e
    · obtain ⟨w, hw⟩ := h₁
      exact ⟨_, (L.eq_imp _ _ _ _ (hw.trans e.symm)).1⟩
    · obtain ⟨w, hw⟩ := h₂
      exact ⟨_, (L.eq_imp _ _ _ _ (hw.trans e.symm)).1⟩
  let e : Fin m ≃ Fin L.numComponents := Equiv.ofBijective σ
    ((Fintype.bijective_iff_surjective_and_card σ).2 ⟨hsurj, by simp [hm]⟩)
  refine ⟨e, ?_, hlab⟩
  let d' : SlicedTangle (Fin L.numComponents) (NoCoupon (Fin L.numComponents)) [] [] :=
    d.colourStrands e
  obtain ⟨hgen', strand, hvia, hpt⟩ := Traced.exists_isProjectionVia d'
    (HandleCalculus.ChainMail.Traced.recolour e hT) himm hnodup hcover (.inl hex)
  refine ⟨L, hgen', strand, Equiv.refl _, hvia,
    Canon.SpatialFramedLink.isIsotopicVia_refl _, fun c => ?_, fun i => ?_⟩
  · have hl : d'.crossingLabels = d.crossingLabels.map (Prod.map σ σ) :=
      crossingLabels_recolour σ d.slices
    have hc : c.1 < d.crossingLabels.length := by
      have := c.2.trans_eq (SlicedTangle.length_crossingLabels d').symm
      rwa [hl, List.length_map] at this
    obtain ⟨h₁, h₂⟩ := (List.forall₂_iff_get.1 hlab).2 c.1 hc (hlab.length_eq ▸ hc)
    have eT := hpt c true
    have eF := hpt c false
    rw [if_pos rfl, List.getD_eq_getElem X 0 (hlab.length_eq ▸ hc)] at eT
    rw [if_neg Bool.false_ne_true, List.getD_eq_getElem X 0 (hlab.length_eq ▸ hc)] at eF
    obtain ⟨w₁, hw₁⟩ := h₁
    obtain ⟨w₂, hw₂⟩ := h₂
    show d'.crossingLabels[c.1]? = _
    rw [hl, List.getElem?_map, List.getElem?_eq_getElem hc]
    exact congrArg some (Prod.ext (L.eq_imp _ _ _ _ (hw₁.trans eT.symm)).1
      (L.eq_imp _ _ _ _ (hw₂.trans eF.symm)).1)
  · obtain ⟨x, hx, a, ha, hai⟩ := hd.2 (e.symm i)
    refine ⟨_, List.mem_map_of_mem hx, (e a.1, a.2), ?_,
      (congrArg e hai).trans (e.apply_symm_apply i)⟩
    erw [Slice.src_colourStrands, Slice.tgt_colourStrands, ← List.map_append]
    exact List.mem_map.2 ⟨a, ha, rfl⟩

end HandleCalculus.ChainMail
