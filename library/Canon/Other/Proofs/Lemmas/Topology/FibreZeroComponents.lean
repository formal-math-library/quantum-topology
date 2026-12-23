import Mathlib.Data.Finite.Sum
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Components of the level of a function monotone on the fibres of a band

A level of a continuous function that is monotone on each fibre of a band and at least the value
at the upper end meets each fibre in an interval, and it meets it exactly when the function is at
most the value at the lower end. So each of its components either reaches the part beyond the
lower end or is all of the level over a component of the base.

## Main results

* `Canon.card_components_le_of_fibrewise_monotone`
-/

noncomputable section

open Set Function Topology

namespace Canon

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {δ : ℝ}

/-- The level over a closed connected set of the base, on all of which it is not empty, is
connected. -/
private theorem isPreconnected_levelOver [T2Space S] [CompactSpace S] {F : S × ℝ → ℝ} {c : ℝ}
    (hF : ContinuousOn F (univ ×ˢ Icc (-δ) δ))
    (hmono : ∀ x, MonotoneOn (fun t => F (x, t)) (Icc (-δ) δ))
    (htop : ∀ x, c ≤ F (x, δ)) (hδ : 0 ≤ δ) {T : Set S} (hT : IsClosed T) (hTc : IsPreconnected T)
    (hbot : ∀ x ∈ T, F (x, -δ) ≤ c) :
    IsPreconnected {p : S × ℝ | p.1 ∈ T ∧ p.2 ∈ Icc (-δ) δ ∧ F p = c} := by
  set Q := {p : S × ℝ | p.1 ∈ T ∧ p.2 ∈ Icc (-δ) δ ∧ F p = c}
  have hB : IsCompact (univ ×ˢ Icc (-δ) δ : Set (S × ℝ)) := isCompact_univ.prod isCompact_Icc
  have hQ : IsCompact Q := by
    refine hB.of_isClosed_subset ?_ fun p hp => ⟨mem_univ _, hp.2.1⟩
    have : Q = (T ×ˢ univ) ∩ ((univ ×ˢ Icc (-δ) δ) ∩ F ⁻¹' {c}) := by ext p; simp [Q]
    rw [this]
    exact (hT.prod isClosed_univ).inter
      (hF.preimage_isClosed_of_isClosed (isClosed_univ.prod isClosed_Icc) isClosed_singleton)
  have hne : ∀ x ∈ T, ∃ t, (x, t) ∈ Q := fun x hx => by
    have hc : ContinuousOn (fun t => F (x, t)) (Icc (-δ) δ) :=
      hF.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht => ⟨mem_univ _, ht⟩
    obtain ⟨t, ht, h⟩ := intermediate_value_Icc (by linarith) hc ⟨hbot x hx, htop x⟩
    exact ⟨t, hx, ht, h⟩
  have hfib : ∀ x, IsPreconnected {t | (x, t) ∈ Q} := fun x => by
    refine OrdConnected.isPreconnected ⟨fun a ha b hb t ht => ?_⟩
    have htI : t ∈ Icc (-δ) δ := ⟨ha.2.1.1.trans ht.1, ht.2.trans hb.2.1.2⟩
    exact ⟨ha.1, htI, le_antisymm ((hmono x htI hb.2.1 ht.2).trans_eq hb.2.2)
      (ha.2.2.symm.trans_le (hmono x ha.2.1 htI ht.1))⟩
  rw [isPreconnected_closed_iff]
  intro u v hu hv hcov hQu hQv
  by_contra hdisj
  have hsep : ∀ p ∈ Q, p ∈ u → p ∉ v := fun p hp h h' => hdisj ⟨p, hp, h, h'⟩
  have himg : ∀ w : Set (S × ℝ), IsClosed w → IsClosed (Prod.fst '' (Q ∩ w)) := fun w hw =>
    ((hQ.inter_right hw).image continuous_fst).isClosed
  obtain ⟨x, hxT, ⟨p, ⟨hp, hpu⟩, rfl⟩, q, ⟨hq, hqv⟩, hqp⟩ :=
    isPreconnected_closed_iff.1 hTc _ _ (himg u hu) (himg v hv)
      (fun x hx => by
        obtain ⟨t, ht⟩ := hne x hx
        exact (hcov ht).imp (fun h => ⟨_, ⟨ht, h⟩, rfl⟩) fun h => ⟨_, ⟨ht, h⟩, rfl⟩)
      (hQu.imp' Prod.fst fun p ⟨hp, h⟩ => ⟨hp.1, p, ⟨hp, h⟩, rfl⟩)
      (hQv.imp' Prod.fst fun p ⟨hp, h⟩ => ⟨hp.1, p, ⟨hp, h⟩, rfl⟩)
  have hpre := (hfib p.1).image (fun t => (p.1, t))
    (continuous_const.prodMk continuous_id).continuousOn
  have hsub : (fun t => (p.1, t)) '' {t | (p.1, t) ∈ Q} ⊆ Q := by
    rintro _ ⟨t, ht, rfl⟩
    exact ht
  obtain ⟨r, hr, hru, hrv⟩ := isPreconnected_closed_iff.1 hpre u v hu hv (hsub.trans hcov)
    ⟨p, ⟨p.2, hp, rfl⟩, hpu⟩ ⟨q, ⟨q.2, hqp ▸ hq, by rw [← hqp]⟩, hqv⟩
  exact hsep r (hsub hr) hru hrv

/-- The components of a set that near a band is the level of a function monotone on the fibres are
at most those of its part beyond the lower end and those of the base together. -/
theorem card_components_le_of_fibrewise_monotone [T2Space S] [CompactSpace S]
    (hδ : 0 ≤ δ) {Z A : Set X} {e : S × ℝ → X} {F : S × ℝ → ℝ} {c : ℝ}
    (he : ContinuousOn e (univ ×ˢ Icc (-δ) δ)) (hF : ContinuousOn F (univ ×ˢ Icc (-δ) δ))
    (hmono : ∀ x, MonotoneOn (fun t => F (x, t)) (Icc (-δ) δ))
    (htop : ∀ x, c ≤ F (x, δ))
    (hmem : ∀ x, ∀ t ∈ Icc (-δ) δ, e (x, t) ∈ Z ↔ F (x, t) = c)
    (hbot : ∀ x, e (x, -δ) ∈ A) (hcov : Z ⊆ A ∪ e '' (univ ×ˢ Icc (-δ) δ))
    (hA : (range (connectedComponent : ↥(Z ∩ A) → Set ↥(Z ∩ A))).Finite)
    (hS : (range (connectedComponent : S → Set S)).Finite) :
    ∃ hfin : (range (connectedComponent : Z → Set Z)).Finite,
      hfin.toFinset.card ≤ hA.toFinset.card + hS.toFinset.card := by
  classical
  let CA := range (connectedComponent : ↥(Z ∩ A) → Set ↥(Z ∩ A))
  let CS := range (connectedComponent : S → Set S)
  let CZ := range (connectedComponent : Z → Set Z)
  have : Finite CA := hA.to_subtype
  have : Finite CS := hS.to_subtype
  -- every component of the level is reached from one of the two kinds
  have key : ∀ z : Z, (∃ y : ↥(Z ∩ A), (⟨y.1, y.2.1⟩ : Z) ∈ connectedComponent z) ∨
      ∃ x : S, (∀ x' ∈ connectedComponent x, F (x', -δ) ≤ c) ∧
        ∃ t ∈ Icc (-δ) δ, e (x, t) = z.1 := by
    intro z
    rcases hcov z.2 with hzA | ⟨⟨x, t⟩, ⟨-, ht⟩, hz⟩
    · exact .inl ⟨⟨z.1, z.2, hzA⟩, mem_connectedComponent⟩
    have hxt : F (x, t) = c := (hmem x t ht).1 (hz ▸ z.2)
    have hbotc : Continuous fun x' => F (x', -δ) :=
      hF.comp_continuous (continuous_id.prodMk continuous_const) fun x' =>
        ⟨mem_univ _, le_rfl, by linarith⟩
    -- a closed connected set over which the level is not empty joins its points
    have hjoin : ∀ T : Set S, IsClosed T → IsPreconnected T → (∀ x' ∈ T, F (x', -δ) ≤ c) → x ∈ T →
        ∀ x' ∈ T, F (x', -δ) = c →
          ∃ y : ↥(Z ∩ A), (⟨y.1, y.2.1⟩ : Z) ∈ connectedComponent z := by
      intro T hT hTc hTb hxT x' hx' hx'c
      have hx'Z : e (x', -δ) ∈ Z := (hmem x' _ ⟨le_rfl, by linarith⟩).2 hx'c
      refine ⟨⟨e (x', -δ), hx'Z, hbot x'⟩, ?_⟩
      set Q := {p : S × ℝ | p.1 ∈ T ∧ p.2 ∈ Icc (-δ) δ ∧ F p = c}
      have hpre : IsPreconnected (e '' Q) := (isPreconnected_levelOver hF hmono htop hδ hT hTc
        hTb).image e (he.mono fun p hp => ⟨mem_univ _, hp.2.1⟩)
      have hQZ : e '' Q ⊆ range (Subtype.val : Z → X) := by
        rintro _ ⟨p, hp, rfl⟩
        exact ⟨⟨e p, (hmem p.1 p.2 hp.2.1).2 hp.2.2⟩, rfl⟩
      have hpre' : IsPreconnected (Subtype.val ⁻¹' (e '' Q) : Set Z) :=
        IsInducing.subtypeVal.isPreconnected_image.1 (by
          rwa [image_preimage_eq_iff.2 hQZ])
      exact hpre'.subset_connectedComponent (x := z) ⟨(x, t), ⟨hxT, ht, hxt⟩, hz⟩
        ⟨(x', -δ), ⟨hx', ⟨le_rfl, by linarith⟩, hx'c⟩, rfl⟩
    have hxb : F (x, -δ) ≤ c := (hmono x ⟨le_rfl, by linarith⟩ ht ht.1).trans_eq hxt
    by_cases hx0 : F (x, -δ) = c
    · exact .inl (hjoin {x} isClosed_singleton isPreconnected_singleton
        (fun x' hx' => by rw [mem_singleton_iff.1 hx']; exact hxb) rfl x rfl hx0)
    by_cases hall : ∀ y ∈ connectedComponent x, F (y, -δ) ≤ c
    · exact .inr ⟨x, hall, t, ht, hz⟩
    push Not at hall
    obtain ⟨y, hy, hyc⟩ := hall
    -- otherwise the component of the point among the low points reaches the value
    set E := {x' | F (x', -δ) ≤ c} ∩ connectedComponent x
    have hEc : IsClosed E := (isClosed_le hbotc continuous_const).inter isClosed_connectedComponent
    have : CompactSpace E := isCompact_iff_compactSpace.1 hEc.isCompact
    set xE : E := ⟨x, hxb, mem_connectedComponent⟩
    by_cases hout : ∃ q ∈ connectedComponent xE, F (q.1, -δ) = c
    · obtain ⟨q, hq, hqc⟩ := hout
      refine .inl (hjoin (Subtype.val '' connectedComponent xE)
        ((isClosed_connectedComponent.isCompact.image continuous_subtype_val).isClosed)
        (isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn)
        ?_ ⟨xE, mem_connectedComponent, rfl⟩ q.1 ⟨q, hq, rfl⟩ hqc)
      rintro _ ⟨q', -, rfl⟩
      exact q'.2.1
    push Not at hout
    have hUo : IsOpen {q : E | F (q.1, -δ) < c} :=
      isOpen_lt (hbotc.comp continuous_subtype_val) continuous_const
    have : Nonempty { D : Set E // IsClopen D ∧ xE ∈ D } := ⟨⟨univ, isClopen_univ, mem_univ _⟩⟩
    obtain ⟨D, hD⟩ := exists_subset_nhds_of_isCompact'
      (V := fun D : { D : Set E // IsClopen D ∧ xE ∈ D } => (D : Set E))
      (fun D₁ D₂ => ⟨⟨D₁.1 ∩ D₂.1, D₁.2.1.inter D₂.2.1, D₁.2.2, D₂.2.2⟩,
        inter_subset_left, inter_subset_right⟩)
      (fun D => D.2.1.1.isCompact) (fun D => D.2.1.1)
      (U := {q : E | F (q.1, -δ) < c}) (fun q hq => hUo.mem_nhds (by
        rw [← connectedComponent_eq_iInter_isClopen] at hq
        exact lt_of_le_of_ne q.2.1 (hout q hq)))
    obtain ⟨W, hW, hWD⟩ := isOpen_induced_iff.1 D.2.1.2
    -- that clopen set of low points would be clopen in the component
    have hclosed : IsClosed (Subtype.val '' D.1) :=
      (D.2.1.1.isCompact.image continuous_subtype_val).isClosed
    obtain ⟨q, -, ⟨q', hq', rfl⟩, hq⟩ := isPreconnected_closed_iff.1
      (isPreconnected_connectedComponent (x := x)) (Subtype.val '' D.1)
      (W ∩ {x' | F (x', -δ) < c})ᶜ hclosed
      (hW.inter (isOpen_lt hbotc continuous_const)).isClosed_compl
      (fun x' hx' => (em (x' ∈ W ∧ F (x', -δ) < c)).imp
        (fun h => ⟨⟨x', h.2.le, hx'⟩, by
          rw [← hWD]
          exact h.1, rfl⟩) id)
      ⟨x, mem_connectedComponent, xE, D.2.2, rfl⟩ ⟨y, hy, fun h => hyc.not_gt h.2⟩
    exact absurd ⟨hWD.ge hq', hD hq'⟩ hq
  -- the counting
  let f : CA ⊕ CS → Set Z := Sum.elim
    (fun C => connectedComponent (⟨(Classical.choose C.2).1, (Classical.choose C.2).2.1⟩ : Z))
    (fun T => if h : ∃ p : S × ℝ, p.1 ∈ T.1 ∧ p.2 ∈ Icc (-δ) δ ∧ F p = c then
      connectedComponent (⟨e h.choose, (hmem _ _ h.choose_spec.2.1).2 h.choose_spec.2.2⟩ : Z)
      else ∅)
  have hsub : CZ ⊆ range f := by
    rintro _ ⟨z, rfl⟩
    rcases key z with ⟨y, hy⟩ | ⟨x, hx, t, ht, hz⟩
    · refine ⟨.inl ⟨_, y, rfl⟩, ?_⟩
      simp only [f, Sum.elim_inl]
      set y' := Classical.choose (⟨y, rfl⟩ : connectedComponent y ∈ CA)
      have hy' : connectedComponent y' = connectedComponent y :=
        Classical.choose_spec (⟨y, rfl⟩ : connectedComponent y ∈ CA)
      have : (⟨y'.1, y'.2.1⟩ : Z) ∈ connectedComponent (⟨y.1, y.2.1⟩ : Z) :=
        (isPreconnected_connectedComponent.image
          (fun q : ↥(Z ∩ A) => (⟨q.1, q.2.1⟩ : Z))
          (continuous_subtype_val.subtype_mk _).continuousOn).subset_connectedComponent
          ⟨y, mem_connectedComponent, rfl⟩ ⟨y', hy' ▸ mem_connectedComponent, rfl⟩
      exact ((connectedComponent_eq this).symm.trans (connectedComponent_eq hy).symm)
    · refine ⟨.inr ⟨_, x, rfl⟩, ?_⟩
      have h : ∃ p : S × ℝ, p.1 ∈ connectedComponent x ∧ p.2 ∈ Icc (-δ) δ ∧ F p = c :=
        ⟨(x, t), mem_connectedComponent, ht, (hmem x t ht).1 (hz ▸ z.2)⟩
      simp only [f, Sum.elim_inr, dif_pos h]
      refine (connectedComponent_eq ?_).symm
      set Q := {p : S × ℝ | p.1 ∈ connectedComponent x ∧ p.2 ∈ Icc (-δ) δ ∧ F p = c}
      have hQZ : e '' Q ⊆ range (Subtype.val : Z → X) := by
        rintro _ ⟨p, hp, rfl⟩
        exact ⟨⟨e p, (hmem p.1 p.2 hp.2.1).2 hp.2.2⟩, rfl⟩
      have hpre : IsPreconnected (Subtype.val ⁻¹' (e '' Q) : Set Z) :=
        IsInducing.subtypeVal.isPreconnected_image.1 (by
          rw [image_preimage_eq_iff.2 hQZ]
          exact (isPreconnected_levelOver hF hmono htop hδ isClosed_connectedComponent
            isPreconnected_connectedComponent hx).image e
              (he.mono fun p hp => ⟨mem_univ _, hp.2.1⟩))
      exact hpre.subset_connectedComponent (x := z)
        ⟨(x, t), ⟨mem_connectedComponent, ht, (hmem x t ht).1 (hz ▸ z.2)⟩, hz⟩
        ⟨h.choose, h.choose_spec, rfl⟩
  refine ⟨(finite_range f).subset hsub, ?_⟩
  rw [← Set.ncard_eq_toFinset_card CZ ((finite_range f).subset hsub),
    ← Set.ncard_eq_toFinset_card CA hA,
    ← Set.ncard_eq_toFinset_card CS hS, ← Nat.card_coe_set_eq CA, ← Nat.card_coe_set_eq CS,
    ← Nat.card_sum]
  calc CZ.ncard ≤ (range f).ncard := Set.ncard_le_ncard hsub (finite_range f)
    _ ≤ (univ : Set (CA ⊕ CS)).ncard := by
        rw [← image_univ]
        exact Set.ncard_image_le finite_univ
    _ = Nat.card (CA ⊕ CS) := Set.ncard_univ _

end Canon
