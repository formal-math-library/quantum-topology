import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.SphereMotion
import Canon.Other.Proofs.Lemmas.Topology.Shrinking

/-!
# Uniqueness of bicollars of a compact space

An open embedding of `C × ℝ` into itself that fixes the middle and keeps the two sides is carried
to the identity near the middle by an isotopy with compact support that fixes the middle: glued to
the identity of the other half, one side is pushed across the middle, where the embedding is the
identity, and pulled back.

## Main results

* `Canon.exists_isotopy_bicollar`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Canon

variable {C : Type*} [TopologicalSpace C] [CompactSpace C] [T2Space C] {w : C × ℝ → C × ℝ}

/-- One side of a bicollar is isotopic to the identity near the middle, rel the other half. -/
theorem exists_isotopy_halfCollar (hw : IsOpenEmbedding w) (h0 : ∀ x, w (x, 0) = (x, 0))
    (hpos : ∀ x t, 0 < t → 0 < (w (x, t)).2) (hneg : ∀ x t, t < 0 → (w (x, t)).2 < 0) :
    ∃ J : I × C × ℝ ≃ₜ I × C × ℝ, (∀ p, (J p).1 = p.1) ∧ (∀ z, J (0, z) = (0, z)) ∧
      (∃ K : Set (C × ℝ), IsCompact K ∧ ∀ s, ∀ z ∉ K, J (s, z) = (s, z)) ∧
      (∀ s (z : C × ℝ), z.2 ≤ 0 → J (s, z) = (s, z)) ∧
      ∀ x t, 0 ≤ t → t ≤ 1 / 8 → J (1, w (x, t)) = (1, (x, t)) := by
  classical
  let g : C × ℝ → C × ℝ := fun z => if z.2 ≤ 0 then z else w z
  have hgc : Continuous g := Continuous.if_le continuous_id hw.continuous continuous_snd
    continuous_const fun z hz => by rw [← show (z.1, (0 : ℝ)) = z from Prod.ext rfl hz.symm, h0]
  have hgn : ∀ z : C × ℝ, z.2 ≤ 0 → g z = z := fun z hz => if_pos hz
  have hgp : ∀ z : C × ℝ, 0 < z.2 → g z = w z := fun z hz => if_neg hz.not_ge
  have hg : IsOpenEmbedding g := by
    refine .of_continuous_injective_isOpenMap hgc (fun a b h => ?_) fun U hU => ?_
    · rcases le_or_gt a.2 0 with ha | ha <;> rcases le_or_gt b.2 0 with hb | hb
      · rwa [hgn a ha, hgn b hb] at h
      · rw [hgn a ha, hgp b hb] at h
        exact absurd (hpos b.1 b.2 hb) (h ▸ ha.not_gt)
      · rw [hgp a ha, hgn b hb] at h
        exact absurd (hpos a.1 a.2 ha) (h ▸ hb.not_gt)
      · rw [hgp a ha, hgp b hb] at h
        exact hw.injective h
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    rcases lt_trichotomy z.2 0 with hz2 | hz2 | hz2
    · refine Filter.mem_of_superset ((hU.inter (isOpen_lt continuous_snd continuous_const)).mem_nhds
        (show g z ∈ U ∩ {q : C × ℝ | q.2 < 0} by rw [hgn z hz2.le]; exact ⟨hz, hz2⟩))
        fun q hq => ⟨q, hq.1, hgn q (le_of_lt hq.2)⟩
    · have hzz : g z = z := hgn z hz2.le
      refine Filter.mem_of_superset ((hU.inter (hw.isOpenMap _ hU)).mem_nhds
        ⟨hzz.symm ▸ hz, ⟨z, hz, hzz.symm ▸ ?_⟩⟩) fun q ⟨hqU, r, hr, hrq⟩ => ?_
      · conv_lhs => rw [show z = (z.1, (0 : ℝ)) from Prod.ext rfl hz2]
        rw [h0]
        exact Prod.ext rfl hz2.symm
      · rcases le_or_gt q.2 0 with hq | hq
        · exact ⟨q, hqU, hgn q hq⟩
        · refine ⟨r, hr, (hgp r ?_).trans hrq⟩
          rcases lt_trichotomy r.2 0 with h | h | h
          · linarith [hrq ▸ hneg r.1 r.2 h]
          · rw [show r = (r.1, (0 : ℝ)) from Prod.ext rfl h, h0] at hrq
            simp [← hrq] at hq
          · exact h
    · refine Filter.mem_of_superset ((hw.isOpenMap _
        (hU.inter (isOpen_lt continuous_const continuous_snd))).mem_nhds
          (show g z ∈ w '' (U ∩ {q : C × ℝ | 0 < q.2}) from
            ⟨z, ⟨hz, hz2⟩, (hgp z hz2).symm⟩)) ?_
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨r, hr.1, hgp r hr.2⟩
  -- a push that carries `[0, 1/8]` below the middle
  let β : ℝ → ℝ := fun t => max 0 (1 - 4 * (max (t - 1 / 8) 0 + max (-t) 0))
  let p : I → ℝ → ℝ := fun s t => t - (s : ℝ) / 8 * β t
  have hple : ∀ s t, p s t ≤ t := fun s t => by
    have : 0 ≤ (s : ℝ) / 8 * β t := mul_nonneg (by linarith [s.2.1]) (le_max_left _ _)
    simp only [p]
    linarith
  have hβ : ∀ t, t ∉ Icc (-1 : ℝ) 1 → β t = 0 := fun t ht => max_eq_left (by
    rcases lt_or_ge t (-1) with h | h
    · linarith [le_max_left (-t) 0, le_max_right (t - 1 / 8) (0 : ℝ)]
    · have : 1 < t := not_le.1 fun h' => ht ⟨h, h'⟩
      linarith [le_max_left (t - 1 / 8) (0 : ℝ), le_max_right (-t) (0 : ℝ)])
  have hlip : ∀ a b, a ≤ b → β b - β a ≤ 4 * (b - a) := fun a b hab => by
    have h1 : max (a - 1 / 8) 0 ≤ max (b - 1 / 8) 0 := max_le_max (by linarith) le_rfl
    have h2 : max (-a) 0 ≤ max (-b) 0 + (b - a) :=
      max_le (by linarith [le_max_left (-b) 0]) (by linarith [le_max_right (-b) 0])
    have h3 : β b ≤ β a + 4 * (b - a) :=
      max_le (add_nonneg (le_max_left _ _) (by linarith))
        (le_trans (by linarith) (add_le_add (le_max_right 0 _) le_rfl))
    linarith
  have hmono : ∀ s, StrictMono (p s) := fun s a b hab => by
    have h1 := hlip a b hab.le
    have h2 : (s : ℝ) / 8 * (β b - β a) ≤ (s : ℝ) / 8 * (4 * (b - a)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith [s.2.1])
    have h3 : (s : ℝ) / 8 * (4 * (b - a)) ≤ 1 / 2 * (b - a) := by nlinarith [s.2.1, s.2.2]
    simp only [p]
    linarith [mul_sub ((s : ℝ) / 8) (β b) (β a)]
  have hpc : Continuous fun q : I × ℝ => p q.1 q.2 := by fun_prop
  have hsurj : ∀ s, Surjective (p s) := fun s y => by
    have hup : y ≤ p s (y + 1) := by
      have h1 : β (y + 1) ≤ 1 := max_le zero_le_one (by
        linarith [le_max_right (y + 1 - 1 / 8) (0 : ℝ), le_max_right (-(y + 1)) (0 : ℝ)])
      have h2 : (s : ℝ) / 8 * β (y + 1) ≤ 1 := by
        nlinarith [s.2.1, s.2.2, le_max_left (0 : ℝ)
          (1 - 4 * (max (y + 1 - 1 / 8) 0 + max (-(y + 1)) 0))]
      simp only [p]
      linarith
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show y ≤ y + 1 by linarith)
      (hpc.comp (continuous_const.prodMk continuous_id) : Continuous (p s)).continuousOn
      (show y ∈ Icc (p s y) (p s (y + 1)) from ⟨hple s y, hup⟩)
    exact ⟨t, ht⟩
  set K₀ : Set (C × ℝ) := univ ×ˢ Icc (-1) 1 with hK₀
  have hK₀c : IsCompact K₀ := isCompact_univ.prod isCompact_Icc
  obtain ⟨P, hP⟩ := exists_homeomorph_of_eqOn_compl
    (f := fun q : I × C × ℝ => (q.1, (q.2.1, p q.1 q.2.2))) (by fun_prop)
    ⟨fun a b h => by
      simp only [Prod.ext_iff] at h
      obtain ⟨h1, h2, h3⟩ := h
      rw [h1] at h3
      exact Prod.ext h1 (Prod.ext h2 ((hmono _).injective h3)), fun q => by
      obtain ⟨t, ht⟩ := hsurj q.1 q.2.2
      exact ⟨(q.1, (q.2.1, t)), by simp only [ht]⟩⟩
    (isCompact_univ.prod hK₀c) (fun q hq => by
      have : β q.2.2 = 0 := hβ _ fun h => hq ⟨mem_univ _, mem_univ _, h⟩
      simp [p, this])
  have hPfix : ∀ q ∉ (univ : Set I) ×ˢ K₀, P q = q := fun q hq => by
    rw [hP]
    have : β q.2.2 = 0 := hβ _ fun h => hq ⟨mem_univ _, mem_univ _, h⟩
    simp [p, this]
  have hPs : ∀ q, (P.symm q).1 = q.1 := fun q => by
    conv_rhs => rw [← P.apply_symm_apply q, hP]
  obtain ⟨Q, hQ, hQfix⟩ := exists_homeomorph_extend (IsOpenEmbedding.id.prodMap hg) P
    (isCompact_univ.prod hK₀c) hPfix
  have hQ₁ : ∀ q, (Q q).1 = q.1 := fun q => by
    by_cases hq : q ∈ range (Prod.map id g)
    · obtain ⟨r, rfl⟩ := hq
      rw [hQ, hP]
      rfl
    · rw [hQfix q fun h => hq (image_subset_range _ _ h)]
  refine ⟨Q.trans P.symm, fun q => (hPs _).trans (hQ₁ q), fun z => ?_,
    ⟨g '' K₀ ∪ K₀, (hK₀c.image hgc).union hK₀c, fun s z hz => ?_⟩, fun s z hz => ?_,
    fun x t ht ht' => ?_⟩
  · refine P.symm_apply_eq.2 ?_
    rw [hP]
    simp only [p, Set.Icc.coe_zero, zero_div, zero_mul, sub_zero]
    by_cases hq : z ∈ range g
    · obtain ⟨r, rfl⟩ := hq
      have := hQ (0, r)
      simp only [Prod.map_apply, id_eq, hP, p, Set.Icc.coe_zero, zero_div, zero_mul, sub_zero]
        at this
      exact this
    · exact hQfix _ fun ⟨r, _, hr⟩ => hq ⟨r.2, congrArg Prod.snd hr⟩
  · refine P.symm_apply_eq.2 ?_
    show Q (s, z) = _
    rw [hPfix _ fun h => hz (Or.inr h.2), hQfix]
    rintro ⟨r, hr, he⟩
    exact hz (Or.inl ⟨r.2, hr.2, congrArg Prod.snd he⟩)
  · refine P.symm_apply_eq.2 ?_
    have := hQ (s, z)
    simp only [Prod.map_apply, id_eq, hgn z hz, hP] at this
    show Q (s, z) = _
    rw [this, hgn _ ((hple s z.2).trans hz), hP]
  · refine P.symm_apply_eq.2 ?_
    have hwg : g (x, t) = w (x, t) := by
      rcases ht.eq_or_lt with rfl | h
      · rw [hgn _ le_rfl, h0]
      · exact hgp _ h
    have hb : β t = 1 := by
      simp only [β, max_eq_right (by linarith : t - 1 / 8 ≤ 0), max_eq_right (by linarith : -t ≤ 0)]
      norm_num
    have := hQ (1, (x, t))
    simp only [Prod.map_apply, id_eq, hwg, hP, p, hb, Set.Icc.coe_one] at this
    show Q (1, w (x, t)) = _
    rw [this, hP, hgn _ (show t - 1 / 8 * 1 ≤ 0 by linarith)]
    simp only [p, hb, Set.Icc.coe_one]

/-- A bicollar of a compact space is isotopic, with compact support and rel the middle, to the
identity near the middle. -/
theorem exists_isotopy_bicollar (hw : IsOpenEmbedding w) (h0 : ∀ x, w (x, 0) = (x, 0))
    (hpos : ∀ x t, 0 < t → 0 < (w (x, t)).2) (hneg : ∀ x t, t < 0 → (w (x, t)).2 < 0) :
    ∃ J : I × C × ℝ ≃ₜ I × C × ℝ, (∀ p, (J p).1 = p.1) ∧ (∀ z, J (0, z) = (0, z)) ∧
      (∃ K : Set (C × ℝ), IsCompact K ∧ ∀ s, ∀ z ∉ K, J (s, z) = (s, z)) ∧
      (∀ s x, J (s, (x, 0)) = (s, (x, 0))) ∧
      ∀ x t, |t| ≤ 1 / 8 → J (1, w (x, t)) = (1, (x, t)) := by
  let R : C × ℝ ≃ₜ C × ℝ := (Homeomorph.refl C).prodCongr (Homeomorph.neg ℝ)
  have hR : ∀ x t, R (x, t) = (x, -t) := fun _ _ => rfl
  have hRR : ∀ z, R (R z) = z := fun z => Prod.ext rfl (neg_neg z.2)
  obtain ⟨J₁, h₁, h₁₀, ⟨K₁, hK₁, hK₁f⟩, h₁n, h₁w⟩ := exists_isotopy_halfCollar hw h0 hpos hneg
  obtain ⟨J₂, h₂, h₂₀, ⟨K₂, hK₂, hK₂f⟩, h₂n, h₂w⟩ :=
    exists_isotopy_halfCollar (w := R ∘ w ∘ R) (R.isOpenEmbedding.comp (hw.comp R.isOpenEmbedding))
      (fun x => by simp [hR, h0])
      (fun x t ht => neg_pos.2 (hneg x (-t) (neg_neg_iff_pos.2 ht)))
      (fun x t ht => neg_neg_iff_pos.2 (hpos x (-t) (neg_pos.2 ht)))
  let RI : I × C × ℝ ≃ₜ I × C × ℝ := (Homeomorph.refl I).prodCongr R
  let J₂' := RI.trans (J₂.trans RI.symm)
  have hid : ∀ {s : I} {z : C × ℝ}, J₂ (s, R z) = (s, R z) → J₂' (s, z) = (s, z) := fun {s z} h =>
    (congrArg RI.symm h).trans (RI.symm_apply_apply (s, z))
  have h₂'n : ∀ (s : I) (z : C × ℝ), 0 ≤ z.2 → J₂' (s, z) = (s, z) := fun s z hz =>
    hid (h₂n s (R z) (neg_nonpos.2 hz))
  refine ⟨J₁.trans J₂', fun q => ?_, fun z => ?_, ⟨K₁ ∪ R '' K₂,
    hK₁.union (hK₂.image R.continuous), fun s z hz => ?_⟩, fun s x => ?_, fun x t ht => ?_⟩
  · show (J₂ (RI (J₁ q))).1 = q.1
    rw [h₂]
    exact h₁ q
  · show J₂' (J₁ (0, z)) = _
    rw [h₁₀]
    exact hid (h₂₀ _)
  · show J₂' (J₁ (s, z)) = _
    rw [hK₁f s z fun h => hz (Or.inl h)]
    exact hid (hK₂f s _ fun h => hz (Or.inr ⟨R z, h, hRR z⟩))
  · show J₂' (J₁ (s, (x, 0))) = _
    rw [h₁n s _ le_rfl]
    exact h₂'n s _ le_rfl
  · show J₂' (J₁ (1, w (x, t))) = _
    rcases le_or_gt 0 t with h | h
    · rw [h₁w x t h ((le_abs_self t).trans ht)]
      exact h₂'n 1 _ h
    · rw [h₁n 1 _ (hneg x t h).le]
      have := h₂w x (-t) (neg_nonneg.2 h.le) ((neg_le_abs t).trans ht)
      simp only [comp_apply, show R (x, -t) = (x, t) from hRR (x, t)] at this
      show RI.symm (J₂ (1, R (w (x, t)))) = _
      rw [this]
      exact RI.symm_apply_eq.2 (Prod.ext rfl (hR x t).symm)

end Canon

end
