import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerGluing
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerLines

/-!
# Taking away collars of the core of a product neighbourhood

Let `e` be a product neighbourhood `L × (-1, 1)` of a compact core and `Y` a set that contains each
half line it meets, and the point of the core of a line exactly when it meets the line off it.
Taking the open band of width `r` away from `Y` does not change its Euler characteristic when the
clopen parts of the core have Euler characteristic zero, and leaves it connected when it is
connected off the core.

## Main results

* `Canon.hasEulerChar_of_sdiff_band`
* `Canon.isPreconnected_sdiff_band`
-/

noncomputable section

open Set Function Topology

namespace Canon

variable {T L : Type} [TopologicalSpace T] [T2Space T] [TopologicalSpace L] [CompactSpace L]
  {e : L × Ioo (-1 : ℝ) 1 → T} {Y : Set T} {r : ℝ}

/-- Taking an open band about the core away keeps the Euler characteristic. -/
theorem hasEulerChar_of_sdiff_band (he : IsOpenEmbedding e) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hside : ∀ (l : L) (s s' : Ioo (-1 : ℝ) 1), 0 < s.1 * s'.1 → e (l, s) ∈ Y → e (l, s') ∈ Y)
    (hcore : ∀ l : L, e (l, ⟨0, by norm_num⟩) ∈ Y ↔ ∃ s, s.1 ≠ 0 ∧ e (l, s) ∈ Y)
    (hclo : ∀ s : Ioo (-1 : ℝ) 1, s.1 ≠ 0 → IsClopen {l | e (l, s) ∈ Y})
    (hL : ∀ S : Set L, IsClopen S → HasEulerChar S 0) {χ : ℤ}
    (h : HasEulerChar ↥(Y \ e '' {p | |p.2.1| < r}) χ) : HasEulerChar Y χ := by
  set U := Y \ e '' {p | |p.2.1| ≤ r / 2}
  set V := Y ∩ e '' {p | |p.2.1| < r}
  set sp : Ioo (-1 : ℝ) 1 := ⟨r, by linarith [hr.1], hr.2⟩
  set sn : Ioo (-1 : ℝ) 1 := ⟨-r, by linarith [hr.2], by linarith [hr.1]⟩
  set D : Bool → Set L := fun b => {l | e (l, cond b sp sn) ∈ Y}
  have hD : ∀ b, IsClopen (D b) := fun b => hclo _ (by cases b <;> simp [sp, sn, hr.1.ne'])
  have hDiff : ∀ (l : L) (s : Ioo (-1 : ℝ) 1), s.1 ≠ 0 →
      (e (l, s) ∈ Y ↔ l ∈ D (decide (0 < s.1))) := fun l s hs => by
    rcases lt_or_gt_of_ne hs with hs' | hs'
    · rw [decide_eq_false hs'.not_gt]
      exact ⟨hside l s sn (by simp only [sn]; nlinarith [hr.1]),
        hside l sn s (by simp only [sn]; nlinarith [hr.1])⟩
    · rw [decide_eq_true hs']
      exact ⟨hside l s sp (by simp only [sp]; nlinarith [hr.1]),
        hside l sp s (by simp only [sp]; nlinarith [hr.1])⟩
  -- the part off the thin band shrinks onto the part off the wide one
  have hU : HasEulerChar U χ := by
    have hh : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ η : L × Ioo (-1 : ℝ) 1 → L × Ioo (-1 : ℝ) 1,
        IsOpenEmbedding η ∧ ∀ p, (η p).1 = p.1 ∧ (η p).2.1 = σ * ((p.2.1 + 1) / 2) := fun σ hσ => by
      have hm : ∀ t : Ioo (-1 : ℝ) 1, σ * ((t.1 + 1) / 2) ∈ Ioo (-1 : ℝ) 1 := fun t => by
        rcases hσ with rfl | rfl <;> exact ⟨by linarith [t.2.1, t.2.2], by linarith [t.2.1, t.2.2]⟩
      let A : ℝ ≃ₜ ℝ := ((Homeomorph.addRight (1 : ℝ)).trans (Homeomorph.mulRight₀ (1 / 2)
        (by norm_num))).trans (Homeomorph.mulLeft₀ σ (by rcases hσ with rfl | rfl <;> norm_num))
      have hk : IsOpenEmbedding (fun t : Ioo (-1 : ℝ) 1 => (⟨_, hm t⟩ : Ioo (-1 : ℝ) 1)) := by
        refine IsOpenEmbedding.of_comp _ isOpen_Ioo.isOpenEmbedding_subtypeVal ?_
        convert A.isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal using 1
        funext t
        simp [A, div_eq_mul_inv]
      exact ⟨fun p => (p.1, ⟨_, hm p.2⟩), IsOpenEmbedding.id.prodMap hk, fun p => ⟨rfl, rfl⟩⟩
    obtain ⟨η, hη, hη'⟩ := hh 1 (Or.inl rfl)
    obtain ⟨μ, hμ, hμ'⟩ := hh (-1) (Or.inr rfl)
    set a : Ioo (-1 : ℝ) 1 := ⟨2 * r - 1, by linarith [hr.1], by linarith [hr.2]⟩
    set b : Ioo (-1 : ℝ) 1 := ⟨r - 1, by linarith [hr.1], by linarith [hr.2]⟩
    have hhalf : ∀ {ν : L × Ioo (-1 : ℝ) 1 → L × Ioo (-1 : ℝ) 1} {σ : ℝ}, |σ| = 1 →
        (∀ p, (ν p).1 = p.1 ∧ (ν p).2.1 = σ * ((p.2.1 + 1) / 2)) →
        (∀ p, e (ν p) ∈ U ↔ e (ν p) ∈ Y ∧ r - 1 < p.2.1) ∧
          ∀ l s s', s ≤ s' → e (ν (l, s)) ∈ U → e (ν (l, s')) ∈ U := fun {ν σ} hσ hν => by
      have habs : ∀ p, |(ν p).2.1| = (p.2.1 + 1) / 2 := fun p => by
        rw [(hν p).2, abs_mul, hσ, one_mul, abs_of_nonneg (by linarith [p.2.2.1])]
      have h1 : ∀ p, e (ν p) ∈ U ↔ e (ν p) ∈ Y ∧ r - 1 < p.2.1 := fun p => by
        simp only [U, mem_sdiff, he.injective.mem_set_image, mem_ofPred_eq, habs, not_le,
          and_congr_right_iff]
        intro _
        constructor <;> intro <;> linarith
      refine ⟨h1, fun l s s' (hss : s.1 ≤ s'.1) hmem => (h1 _).2 ⟨?_, ?_⟩⟩
      · rw [show ν (l, s') = ((ν (l, s)).1, (ν (l, s')).2) from
          Prod.ext (by rw [(hν _).1, (hν _).1]) rfl]
        refine hside _ _ _ ?_ ((h1 _).1 hmem).1
        rw [(hν _).2, (hν _).2, mul_mul_mul_comm, ← abs_mul_abs_self σ, hσ, one_mul, one_mul]
        exact mul_pos (by linarith [s.2.1]) (by linarith [s'.2.1])
      · exact (((h1 _).1 hmem).2).trans_le hss
    obtain ⟨hU₁, hU₂⟩ := hhalf (σ := 1) (abs_one) hη'
    obtain ⟨hV₁, hV₂⟩ := hhalf (σ := -1) (by norm_num) hμ'
    have hne : ∀ p q, e (η p) ≠ e (μ q) := fun p q h => by
      have h' := congrArg (fun p => p.2.1) (he.injective h)
      rw [(hη' p).2, (hμ' q).2] at h'
      linarith [p.2.2.1, q.2.2.1]
    refine (hasEulerChar_push_iff (he.comp hη) a b (fun p hp _ => ((hU₁ p).1 hp).2.le)
      (fun l s s' hs _ hss _ => hU₂ l s s' hss hs)).1 ?_
    refine (hasEulerChar_push_iff (he.comp hμ) a b (fun p hp _ => ((hV₁ p).1 hp.1).2.le)
      (fun l s s' hs _ hss _ => And.intro (hV₂ l s s' hss hs.1)
        fun ⟨q, _, hq⟩ => hne q _ hq)).1 ?_
    refine h.of_homeomorph (Homeomorph.setCongr (Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩))
    · refine ⟨⟨⟨hx.1, ?_⟩, ?_⟩, ?_⟩
      · rintro ⟨p, hp : |p.2.1| ≤ r / 2, rfl⟩
        exact hx.2 ⟨p, show |p.2.1| < r by linarith [hr.1], rfl⟩
      · rintro ⟨p, hp : p.2.1 < 2 * r - 1, rfl⟩
        refine hx.2 ⟨η p, show |(η p).2.1| < r from ?_, rfl⟩
        rw [(hη' p).2, one_mul, abs_of_pos (by linarith [p.2.2.1])]
        linarith
      · rintro ⟨p, hp : p.2.1 < 2 * r - 1, rfl⟩
        refine hx.2 ⟨μ p, show |(μ p).2.1| < r from ?_, rfl⟩
        rw [(hμ' p).2, neg_one_mul, abs_neg, abs_of_pos (by linarith [p.2.2.1])]
        linarith
    · refine ⟨hx.1.1.1, ?_⟩
      rintro ⟨⟨l, s⟩, hs : |s.1| < r, rfl⟩
      obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
      rcases lt_trichotomy s.1 0 with hneg | h0 | hpos
      · refine hx.2 ⟨(l, ⟨-2 * s.1 - 1, by linarith, by linarith [hr.2]⟩),
          show -2 * s.1 - 1 < 2 * r - 1 by linarith, ?_⟩
        exact congrArg e (Prod.ext (hμ' _).1 (Subtype.ext (by rw [(hμ' _).2]; ring)))
      · exact hx.1.1.2 ⟨(l, s), show |s.1| ≤ r / 2 by rw [h0, abs_zero]; linarith [hr.1], rfl⟩
      · refine hx.1.2 ⟨(l, ⟨2 * s.1 - 1, by linarith, by linarith [hr.2]⟩),
          show 2 * s.1 - 1 < 2 * r - 1 by linarith, ?_⟩
        exact congrArg e (Prod.ext (hη' _).1 (Subtype.ext (by rw [(hη' _).2]; ring)))
  -- the band part is star shaped about the core, the common part is two open products
  have hV : HasEulerChar V 0 := by
    let C : Set L := {l | e (l, ⟨0, by norm_num⟩) ∈ Y}
    have hC : IsClopen C := by
      rw [show C = D true ∪ D false from Set.ext fun l => ?_]
      · exact (hD true).union (hD false)
      refine ⟨fun hl => ?_, fun hl => (hcore l).2 ?_⟩
      · obtain ⟨s, hs, hmem⟩ := (hcore l).1 hl
        have := (hDiff l s hs).1 hmem
        by_cases hpos : 0 < s.1
        · exact Or.inl (by rwa [decide_eq_true hpos] at this)
        · exact Or.inr (by rwa [decide_eq_false hpos] at this)
      · rcases hl with hl | hl
        · exact ⟨sp, hr.1.ne', hl⟩
        · exact ⟨sn, neg_ne_zero.2 hr.1.ne', hl⟩
    have h' := hasEulerChar_of_star (e := fun p : C × Ioo (-1 : ℝ) 1 => e (p.1.1, p.2))
      (he.isEmbedding.comp (IsEmbedding.subtypeVal.prodMap IsEmbedding.id))
      (F := {p | e (p.1.1, p.2) ∈ Y ∧ |p.2.1| < r}) ⟨0, by norm_num⟩
      (fun l => ⟨l.2, show |(0 : ℝ)| < r by simpa using hr.1⟩)
      (fun l s s' hs hs' => ?_) (hL C hC)
    · refine h'.of_homeomorph (Homeomorph.setCongr (Set.ext fun x => ?_))
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨hp.1, _, hp.2, rfl⟩
      · rintro ⟨hx, ⟨l, s⟩, hs, rfl⟩
        refine ⟨(⟨l, ?_⟩, s), ⟨hx, hs⟩, rfl⟩
        by_cases h0 : s.1 = 0
        · obtain rfl : s = ⟨0, by norm_num⟩ := Subtype.ext h0
          exact hx
        · exact (hcore l).2 ⟨s, h0, hx⟩
    · obtain ⟨h1, h2⟩ : min s.1 0 ≤ s'.1 ∧ s'.1 ≤ max s.1 0 := hs'
      refine ⟨?_, show |s'.1| < r from ?_⟩
      · by_cases h0 : s'.1 = 0
        · obtain rfl : s' = ⟨0, by norm_num⟩ := Subtype.ext h0
          exact l.2
        · refine hside _ s s' ?_ hs.1
          rcases le_total s.1 0 with hs0 | hs0
          · rw [max_eq_right hs0] at h2
            rw [min_eq_left hs0] at h1
            have := lt_of_le_of_ne h2 h0
            nlinarith
          · rw [max_eq_left hs0] at h2
            rw [min_eq_right hs0] at h1
            have := lt_of_le_of_ne h1 (Ne.symm h0)
            nlinarith
      · have hs2 : |s.1| < r := hs.2
        rw [abs_lt] at hs2 ⊢
        exact ⟨(lt_min hs2.1 (by linarith [hr.1])).trans_le h1,
          h2.trans_lt (max_lt hs2.2 hr.1)⟩
  have hI : HasEulerChar ↥(U ∩ V) 0 := by
    set Jp : Set (Ioo (-1 : ℝ) 1) := {s | r / 2 < s.1 ∧ s.1 < r}
    set Jn : Set (Ioo (-1 : ℝ) 1) := {s | -r < s.1 ∧ s.1 < -(r / 2)}
    have hJ : ∀ {a b : ℝ}, OrdConnected {s : Ioo (-1 : ℝ) 1 | a < s.1 ∧ s.1 < b} :=
      ⟨fun x hx y hy z hz => ⟨hx.1.trans_le hz.1, lt_of_le_of_lt hz.2 hy.2⟩⟩
    have hp := (hL _ (hD true)).image_prod he.isEmbedding (J := Jp) hJ
      ⟨⟨3 * r / 4, by linarith [hr.1], by linarith [hr.2]⟩,
        show r / 2 < 3 * r / 4 ∧ 3 * r / 4 < r from ⟨by linarith [hr.1], by linarith [hr.1]⟩⟩
    have hn := (hL _ (hD false)).image_prod he.isEmbedding (J := Jn) hJ
      ⟨⟨-(3 * r / 4), by linarith [hr.2], by linarith [hr.1]⟩,
        show -r < -(3 * r / 4) ∧ -(3 * r / 4) < -(r / 2) from
          ⟨by linarith [hr.1], by linarith [hr.1]⟩⟩
    have ho : ∀ (b : Bool) {a c : ℝ},
        IsOpen (e '' D b ×ˢ {s : Ioo (-1 : ℝ) 1 | a < s.1 ∧ s.1 < c}) := fun b a c =>
      he.isOpenMap _ ((hD b).isOpen.prod (isOpen_Ioo.preimage continuous_subtype_val))
    have h' := hp.union (ho true) (ho false) ((disjoint_image_iff he.injective).2
      (disjoint_left.2 fun p hp hn => by linarith [hp.2.1, hn.2.2, hr.1])) hn
    rw [add_zero] at h'
    refine h'.of_homeomorph (Homeomorph.setCongr (Set.ext fun x => ⟨?_, ?_⟩))
    · rintro (⟨⟨l, s⟩, ⟨hl, hs1, hs2⟩, rfl⟩ | ⟨⟨l, s⟩, ⟨hl, hs1, hs2⟩, rfl⟩)
      all_goals
        have hne : s.1 ≠ 0 := by intro h0; rw [h0] at hs1 hs2; linarith [hr.1]
        have hY : e (l, s) ∈ Y := by
          refine (hDiff l s hne).2 ?_
          first
            | rwa [decide_eq_true (by linarith [hr.1] : 0 < s.1)]
            | rwa [decide_eq_false (by linarith [hr.1] : ¬ 0 < s.1)]
        refine ⟨⟨hY, ?_⟩, hY, (l, s), show |s.1| < r from ?_, rfl⟩
      all_goals
        first
          | (rintro ⟨q, hq, hqe⟩
             obtain rfl := he.injective hqe
             have : |s.1| ≤ r / 2 := hq
             rw [abs_le] at this
             linarith)
          | (rw [abs_lt]; exact ⟨by linarith [hr.1], by linarith [hr.1]⟩)
    · rintro ⟨hx, -, ⟨l, s⟩, hs, rfl⟩
      have h2 : r / 2 < |s.1| := not_le.1 fun hle => hx.2 ⟨(l, s), hle, rfl⟩
      obtain ⟨h3, h4⟩ : -r < s.1 ∧ s.1 < r := by
        rw [← abs_lt]
        exact hs
      have hne : s.1 ≠ 0 := fun h0 => by rw [h0, abs_zero] at h2; linarith [hr.1]
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · rw [abs_of_neg hneg] at h2
        exact Or.inr ⟨(l, s), ⟨(decide_eq_false hneg.not_gt ▸ (hDiff l s hne).1 hx.1 :),
          h3, by linarith⟩, rfl⟩
      · rw [abs_of_pos hpos] at h2
        exact Or.inl ⟨(l, s), ⟨(decide_eq_true hpos ▸ (hDiff l s hne).1 hx.1 :), h2, h4⟩, rfl⟩
  -- the cover
  have hK : IsClosed (e '' {p | |p.2.1| ≤ r / 2}) := by
    have hI : IsCompact {s : Ioo (-1 : ℝ) 1 | |s.1| ≤ r / 2} := Subtype.isCompact_iff.2 <| by
      rw [show Subtype.val '' {s : Ioo (-1 : ℝ) 1 | |s.1| ≤ r / 2} = Icc (-(r / 2)) (r / 2) from
        Set.ext fun t => ⟨fun ⟨s, hs, hst⟩ => hst ▸ abs_le.1 hs, fun ht =>
          ⟨⟨t, by linarith [hr.2, ht.1], by linarith [hr.2, ht.2]⟩, abs_le.2 ht, rfl⟩⟩]
      exact isCompact_Icc
    refine (IsCompact.image ?_ he.continuous).isClosed
    rw [show {p : L × Ioo (-1 : ℝ) 1 | |p.2.1| ≤ r / 2} =
      univ ×ˢ {s : Ioo (-1 : ℝ) 1 | |s.1| ≤ r / 2} from Set.ext fun p => by simp]
    exact isCompact_univ.prod hI
  have hUo : IsOpen (Subtype.val ⁻¹' U : Set Y) := by
    rw [show (Subtype.val ⁻¹' U : Set Y) = Subtype.val ⁻¹' (e '' {p | |p.2.1| ≤ r / 2})ᶜ from
      Set.ext fun x => and_iff_right x.2]
    exact hK.isOpen_compl.preimage continuous_subtype_val
  have hVo : IsOpen (Subtype.val ⁻¹' V : Set Y) := by
    rw [show (Subtype.val ⁻¹' V : Set Y) = Subtype.val ⁻¹' (e '' {p | |p.2.1| < r}) from
      Set.ext fun x => and_iff_right x.2]
    exact (he.isOpenMap _ (isOpen_lt (continuous_subtype_val.comp continuous_snd).abs
      continuous_const)).preimage continuous_subtype_val
  have hcov : (Subtype.val ⁻¹' U ∪ Subtype.val ⁻¹' V : Set Y) = univ :=
    eq_univ_of_forall fun x => by
      by_cases hx : x.1 ∈ e '' {p | |p.2.1| ≤ r / 2}
      · obtain ⟨p, hp, hpx⟩ := hx
        exact Or.inr ⟨x.2, p, show |p.2.1| < r by
          have : |p.2.1| ≤ r / 2 := hp
          linarith [hr.1], hpx⟩
      · exact Or.inl ⟨x.2, hx⟩
  have := (hU.of_homeomorph (subsetHomeomorph sdiff_subset)).of_cover hUo hVo hcov
    (hV.of_homeomorph (subsetHomeomorph inter_subset_left))
    (hI.of_homeomorph (subsetHomeomorph (inter_subset_left.trans sdiff_subset)))
  simpa using this

/-- A closed set that is connected off the core stays so without an open band about it. -/
theorem isPreconnected_sdiff_band (he : IsOpenEmbedding e) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hY : IsClosed Y)
    (hside : ∀ (l : L) (s s' : Ioo (-1 : ℝ) 1), 0 < s.1 * s'.1 → e (l, s) ∈ Y → e (l, s') ∈ Y)
    (h : IsPreconnected (Y \ e '' {p | p.2.1 = 0})) :
    IsPreconnected (Y \ e '' {p | |p.2.1| < r}) := by
  classical
  rcases isEmpty_or_nonempty L with hE | hne
  · simpa [eq_empty_of_isEmpty] using h
  have : Nonempty (L × Ioo (-1 : ℝ) 1) := ⟨(Classical.arbitrary L, ⟨0, by norm_num⟩)⟩
  set E := he.toOpenPartialHomeomorph e
  have hEl : ∀ p, E.symm (e p) = p := fun p => he.toOpenPartialHomeomorph_left_inv
  set Y₀ := Y \ e '' {p | p.2.1 = 0}
  set sp : Ioo (-1 : ℝ) 1 := ⟨r, by linarith [hr.1], hr.2⟩
  set sn : Ioo (-1 : ℝ) 1 := ⟨-r, by linarith [hr.2], by linarith [hr.1]⟩
  set K : Ioo (-1 : ℝ) 1 → Set T :=
    fun s => e '' univ ×ˢ (Subtype.val ⁻¹' uIcc 0 s.1)
  have hK : ∀ s, IsClosed (K s) := fun s => by
    refine (IsCompact.image (isCompact_univ.prod ?_) he.continuous).isClosed
    refine Subtype.isCompact_iff.2 ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2 (ordConnected_Ioo.uIcc_subset
      (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num) s.2)]
    exact isCompact_uIcc
  set ρ : Ioo (-1 : ℝ) 1 → T → T := fun s x => e ((E.symm x).1, s)
  have hρc : ∀ s, ContinuousOn (ρ s) (range e) := fun s => by
    refine he.continuous.comp_continuousOn (((continuous_fst.comp_continuousOn
      (E.continuousOn_symm.mono ?_))).prodMk continuousOn_const)
    exact (IsOpenEmbedding.toOpenPartialHomeomorph_target e he).symm.le
  set f : T → T := (K sp).piecewise (ρ sp) ((K sn).piecewise (ρ sn) id)
  have hmemK : ∀ {s : Ioo (-1 : ℝ) 1} {p}, e p ∈ K s ↔ p.2.1 ∈ uIcc 0 s.1 := fun {s p} => by
    simp only [K, he.injective.mem_set_image, mem_prod, mem_univ, true_and, mem_preimage]
  have hup : uIcc 0 sp.1 = Icc 0 r := uIcc_of_le hr.1.le
  have hun : uIcc 0 sn.1 = Icc (-r) 0 := uIcc_of_ge (neg_nonpos.2 hr.1.le)
  set X := Y \ e '' {p | |p.2.1| < r}
  have hfp : ∀ x ∈ Y₀ ∩ K sp, f x = ρ sp x := fun x hx => piecewise_eq_of_mem _ _ _ hx.2
  have hfn : ∀ x ∈ Y₀ ∩ K sn, f x = ρ sn x := fun x hx => by
    have hnot : x ∉ K sp := by
      obtain ⟨p, -, rfl⟩ := hx.2
      intro hp
      have h1 := hmemK.1 hx.2
      have h2 := hmemK.1 hp
      rw [hun] at h1
      rw [hup] at h2
      exact hx.1.2 ⟨p, le_antisymm h1.2 h2.1, rfl⟩
    exact (piecewise_eq_of_notMem _ _ _ hnot).trans (piecewise_eq_of_mem _ _ _ hx.2)
  have hfX : ∀ x ∈ X, f x = x := fun x hx => by
    by_cases hp : x ∈ K sp
    · obtain ⟨p, -, rfl⟩ := id hp
      have h1 := hmemK.1 hp
      rw [hup] at h1
      have h2 : r ≤ |p.2.1| := not_lt.1 fun hlt => hx.2 ⟨p, hlt, rfl⟩
      rw [abs_of_nonneg h1.1] at h2
      rw [show f (e p) = ρ sp (e p) from piecewise_eq_of_mem _ _ _ hp]
      show e ((E.symm (e p)).1, sp) = e p
      rw [hEl]
      exact congrArg e (Prod.ext rfl (Subtype.ext (le_antisymm h2 h1.2)))
    rw [show f x = (K sn).piecewise (ρ sn) id x from piecewise_eq_of_notMem _ _ _ hp]
    by_cases hn : x ∈ K sn
    · obtain ⟨p, -, rfl⟩ := id hn
      have h1 := hmemK.1 hn
      rw [hun] at h1
      have h2 : r ≤ |p.2.1| := not_lt.1 fun hlt => hx.2 ⟨p, hlt, rfl⟩
      rw [abs_of_nonpos h1.2] at h2
      rw [piecewise_eq_of_mem _ _ _ hn]
      show e ((E.symm (e p)).1, sn) = e p
      rw [hEl]
      exact congrArg e (Prod.ext rfl (Subtype.ext (le_antisymm h1.1 (by linarith))))
    · exact piecewise_eq_of_notMem _ _ _ hn
  have hmaps : MapsTo f Y₀ X := fun x hx => by
    have aux : ∀ s : Ioo (-1 : ℝ) 1, |s.1| = r → x ∈ K s → ρ s x ∈ X := fun s hs hxs => by
      obtain ⟨p, -, rfl⟩ := id hxs
      have h1 : p.2.1 ∈ uIcc 0 s.1 := hmemK.1 hxs
      have hp0 : p.2.1 ≠ 0 := fun h0 => hx.2 ⟨p, h0, rfl⟩
      show e ((E.symm (e p)).1, s) ∈ X
      rw [hEl]
      refine ⟨hside p.1 p.2 s ?_ hx.1, ?_⟩
      · rcases le_total 0 s.1 with h0 | h0
        · rw [uIcc_of_le h0] at h1
          have := lt_of_le_of_ne h1.1 (Ne.symm hp0)
          nlinarith [h1.2]
        · rw [uIcc_of_ge h0] at h1
          have := lt_of_le_of_ne h1.2 hp0
          nlinarith [h1.1]
      · rintro ⟨q, hq : |q.2.1| < r, hqe⟩
        rw [he.injective hqe] at hq
        exact hq.ne hs
    by_cases hp : x ∈ K sp
    · rw [hfp x ⟨hx, hp⟩]
      exact aux sp (abs_of_pos hr.1) hp
    by_cases hn : x ∈ K sn
    · rw [hfn x ⟨hx, hn⟩]
      exact aux sn (by rw [abs_neg, abs_of_pos hr.1]) hn
    have hxX : x ∈ X := by
      refine ⟨hx.1, ?_⟩
      rintro ⟨p, hlt : |p.2.1| < r, rfl⟩
      obtain ⟨h1, h2⟩ := abs_lt.1 hlt
      rcases le_total 0 p.2.1 with h0 | h0
      · exact hp (hmemK.2 (hup ▸ ⟨h0, h2.le⟩))
      · exact hn (hmemK.2 (hun ▸ ⟨h1.le, h0⟩))
    rwa [hfX x hxX]
  have hsub : X ⊆ Y₀ := fun x hx => ⟨hx.1, fun ⟨p, hp, hpx⟩ =>
    hx.2 ⟨p, show |p.2.1| < r by rw [show p.2.1 = 0 from hp, abs_zero]; exact hr.1, hpx⟩⟩
  have hXc : IsClosed X := hY.sdiff (he.isOpenMap _ (isOpen_lt
    (continuous_subtype_val.comp continuous_snd).abs continuous_const))
  have hfc : ContinuousOn f Y₀ := by
    rw [continuousOn_iff_continuous_domRestrict, ← continuousOn_univ]
    have hcl : ∀ {Z : Set T}, IsClosed Z → IsClosed (Subtype.val ⁻¹' Z : Set Y₀) :=
      fun hZ => hZ.preimage continuous_subtype_val
    have h1 : ∀ (s : Ioo (-1 : ℝ) 1), (∀ x ∈ Y₀ ∩ K s, f x = ρ s x) →
        ContinuousOn (Y₀.domRestrict f) (Subtype.val ⁻¹' K s) := fun s hs =>
      ((hρc s).comp continuous_subtype_val.continuousOn fun x hx =>
        image_subset_range _ _ hx).congr fun x hx => hs x.1 ⟨x.2, hx⟩
    refine (((h1 sp hfp).union_of_isClosed (h1 sn hfn) (hcl (hK _)) (hcl (hK _))).union_of_isClosed
      (continuous_subtype_val.continuousOn.congr fun x hx => hfX x.1 hx)
      ((hcl (hK _)).union (hcl (hK _))) (hcl hXc)).mono fun x _ => ?_
    by_cases hx : x.1 ∈ X
    · exact Or.inr hx
    obtain ⟨p, hlt, hpe⟩ : x.1 ∈ e '' {p | |p.2.1| < r} := by_contra fun h' => hx ⟨x.2.1, h'⟩
    obtain ⟨h1, h2⟩ : -r < p.2.1 ∧ p.2.1 < r := by
      rw [← abs_lt]
      exact hlt
    refine Or.inl ?_
    rw [mem_union, mem_preimage, mem_preimage, ← hpe, hmemK, hmemK, hup, hun]
    rcases le_total 0 p.2.1 with h0 | h0
    · exact Or.inl ⟨h0, h2.le⟩
    · exact Or.inr ⟨h1.le, h0⟩
  rw [show X = f '' Y₀ from Subset.antisymm (fun x hx => ⟨x, hsub hx, hfX x hx⟩)
    hmaps.image_subset]
  exact h.image f hfc

end Canon

end
