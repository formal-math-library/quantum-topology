import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Mathlib.Topology.Order.IntermediateValue

/-!
# A two-sided subspace that is not π₁-injective has a side that is not

Let `T × (-1, 1)` be an open subset of a space with small simply connected neighbourhoods, its
middle third closed. If the core is not injective on fundamental groups, then for one of the two
sides a copy `T × {t}` is not injective into the complement of the slab between it and its mirror
image, for every small `t` on that side.

## Main results

* `Canon.exists_side_not_injective`.
-/

open Set Filter Topology
open scoped unitInterval

noncomputable section

namespace Canon

universe u

variable {X T : Type u} [TopologicalSpace X] [TopologicalSpace T]
  {c : T × Ioo (-1 : ℝ) 1 → X}

/-- A level of absolute value above `1/2` keeps its sign along a path of such levels. -/
theorem mul_pos_of_half_lt_abs {g : I → ℝ} (hg : Continuous g) (h : ∀ t, 1 / 2 < |g t|) (t : I) :
    0 < g 0 * g t := by
  rcases lt_trichotomy (g 0 * g t) 0 with h' | h' | h'
  · rcases mul_neg_iff.1 h' with ⟨h0, ht⟩ | ⟨h0, ht⟩
    · obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hg ⟨ht.le, h0.le⟩
      have := h s
      rw [hs, abs_zero] at this
      linarith
    · obtain ⟨s, hs⟩ := intermediate_value_univ 0 t hg ⟨h0.le, ht.le⟩
      have := h s
      rw [hs, abs_zero] at this
      linarith
  · rcases mul_eq_zero.1 h' with h0 | h0
    · linarith [h 0, abs_eq_zero.2 h0]
    · linarith [h t, abs_eq_zero.2 h0]
  · exact h'

/-- Between two numbers of the same sign every number has at least the smaller absolute value. -/
theorem min_abs_le_abs_convexComb {a b : ℝ} (h : 0 < a * b) (u : I) :
    min |a| |b| ≤ |(1 - (u : ℝ)) * a + u * b| := by
  rcases mul_pos_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [abs_of_pos ha, abs_of_pos hb]
    refine le_trans ?_ (le_abs_self _)
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left a b) (sub_nonneg.2 u.2.2),
      mul_le_mul_of_nonneg_left (min_le_right a b) u.2.1]
  · rw [abs_of_neg ha, abs_of_neg hb]
    refine le_trans ?_ (neg_le_abs _)
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left (-a) (-b)) (sub_nonneg.2 u.2.2),
      mul_le_mul_of_nonneg_left (min_le_right (-a) (-b)) u.2.1]

/-- If the core of a thickened subspace is not injective on fundamental groups, then a copy of it
on one side is not injective into the complement of the slab between it and its mirror image. -/
theorem exists_side_not_injective (hc : IsOpenEmbedding c)
    (hcl : IsClosed (c '' {p | |(p.2 : ℝ)| ≤ 1 / 2}))
    (hnice : ∀ x : X, ∀ O ∈ 𝓝 x,
      ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (f : C(T, X)) (hf : ∀ z, f z = c (z, ⟨0, by norm_num⟩)) {x : T}
    (hx : ¬ Function.Injective (FundamentalGroup.map f x)) :
    ∃ (y : T) (ε : ℝ), |ε| = 1 ∧ ∀ t : Ioo (-1 : ℝ) 1, 0 < ε * t → ε * t ≤ 1 / 2 →
      ∀ P : C(T, ↥(c '' {p | |(p.2 : ℝ)| < |(t : ℝ)|})ᶜ), (∀ z, (P z : X) = c (z, t)) →
        ¬ Function.Injective (FundamentalGroup.map P y) := by
  classical
  set B : Set X := (c '' {p | |(p.2 : ℝ)| ≤ 1 / 2})ᶜ
  have hAB : range c ∪ B = univ := eq_univ_of_forall fun z => by
    by_cases hz : z ∈ range c
    · exact Or.inl hz
    · exact Or.inr fun h => hz (image_subset_range _ _ h)
  let h : T × Ioo (-1 : ℝ) 1 ≃ₜ range c := hc.toIsEmbedding.toHomeomorph
  let r : C(range c, T) := ⟨fun z => (h.symm z).1, by fun_prop⟩
  have hr : ∀ p (hp : c p ∈ range c), r ⟨c p, hp⟩ = p.1 := fun p hp => by
    show (h.symm ⟨c p, hp⟩).1 = p.1
    rw [show (⟨c p, hp⟩ : range c) = h p from rfl, h.symm_apply_apply]
  have hleft : ∀ (F : C(T, range c)), (∀ z, r (F z) = z) → ∀ y,
      Function.Injective (FundamentalGroup.map F y) := by
    intro F hF y
    refine fundamentalGroup_map_injective_of_comp (g := r) ?_
    rw [show r.comp F = ContinuousMap.id T from ContinuousMap.ext hF]
    exact fundamentalGroup_map_id_injective y
  -- the core is not injective, so some component of the overlap is not injective into the rest
  let F₀ : C(T, range c) := ⟨fun z => ⟨c (z, ⟨0, by norm_num⟩), mem_range_self _⟩,
    (hc.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hA : ¬ Function.Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(range c, X)) (F₀ x)) := by
    intro hi
    refine hx ?_
    have hcomp : f = (⟨Subtype.val, continuous_subtype_val⟩ : C(range c, X)).comp F₀ :=
      ContinuousMap.ext hf
    subst hcomp
    rw [fundamentalGroup_map_injective_iff] at hi ⊢
    intro q hq
    rw [Path.Homotopic.Quotient.map_comp] at hq
    exact (fundamentalGroup_map_injective_iff _ _).1 (hleft F₀ (fun z => hr _ _) x) q (hi _ hq)
  have hside : ∀ (s : Ioo (-1 : ℝ) 1), 1 / 2 < |(s : ℝ)| → ∀ z, c (z, s) ∈ range c ∩ B :=
    fun s hs z => ⟨mem_range_self _, fun ⟨p, hp, e⟩ => by
      rw [hc.injective e] at hp
      exact absurd hp (not_le.2 hs)⟩
  let L : ∀ s : Ioo (-1 : ℝ) 1, 1 / 2 < |(s : ℝ)| → C(T, ↥(range c ∩ B)) := fun s hs =>
    ⟨fun z => ⟨c (z, s), hside s hs z⟩, (hc.continuous.comp (by fun_prop)).subtype_mk _⟩
  -- every loop in the overlap comes from a level
  have hsurj : ∀ s hs (y : T) (q : Path.Homotopic.Quotient (L s hs y) (L s hs y)),
      ∃ p : Path.Homotopic.Quotient y y, p.map (L s hs) = q := by
    intro s hs y q
    induction q using Path.Homotopic.Quotient.ind with | mk γ =>
    let lev : C(I, T × Ioo (-1 : ℝ) 1) := ⟨fun t => h.symm ⟨γ t, (γ t).2.1⟩, by fun_prop⟩
    have hlev : ∀ t, c (lev t) = γ t := fun t =>
      congrArg Subtype.val (h.apply_symm_apply ⟨γ t, (γ t).2.1⟩)
    have habs : ∀ t, 1 / 2 < |((lev t).2 : ℝ)| := fun t => not_le.1 fun hle =>
      (γ t).2.2 ⟨lev t, hle, hlev t⟩
    have h0 : lev 0 = (y, s) := hc.injective (by rw [hlev, γ.source]; rfl)
    have h1 : lev 1 = (y, s) := hc.injective (by rw [hlev, γ.target]; rfl)
    let δ : Path y y :=
      { toFun := fun t => (lev t).1
        source' := by simp [h0]
        target' := by simp [h1] }
    refine ⟨.mk δ, Path.Homotopic.Quotient.eq.2 ⟨?_⟩⟩
    have hpos : ∀ t, 0 < (s : ℝ) * (lev t).2 := fun t => by
      have := mul_pos_of_half_lt_abs (g := fun t => ((lev t).2 : ℝ)) (by fun_prop) habs t
      rwa [show ((lev 0).2 : ℝ) = s by rw [h0]] at this
    have hmix : ∀ u t : I, ((1 - (u : ℝ)) * s + u * (lev t).2 : ℝ) ∈ Ioo (-1 : ℝ) 1 ∧
        1 / 2 < |(1 - (u : ℝ)) * s + u * (lev t).2| := fun u t =>
      ⟨convex_Ioo (-1 : ℝ) 1 s.2 (lev t).2.2 (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel _ _),
        (lt_min hs (habs t)).trans_le (min_abs_le_abs_convexComb (hpos t) u)⟩
    refine
      { toFun := fun q => ⟨c ((lev q.2).1,
          ⟨(1 - (q.1 : ℝ)) * s + q.1 * (lev q.2).2, (hmix q.1 q.2).1⟩),
          mem_range_self _, fun ⟨p, hp, e⟩ => ?_⟩
        continuous_toFun := (hc.continuous.comp (by fun_prop)).subtype_mk _
        map_zero_left := fun t => ?_
        map_one_left := fun t => ?_
        prop' := fun u t ht => ?_ }
    · rw [hc.injective e] at hp
      exact absurd hp (not_le.2 (hmix q.1 q.2).2)
    · refine Subtype.ext ?_
      simp [δ, L]
    · refine Subtype.ext ?_
      simp [hlev]
    · refine Subtype.ext ?_
      rcases ht with rfl | rfl <;> simp [δ, L, h0, h1] <;> ring_nf
  have hIA : ∀ e : ↥(range c ∩ B), Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩ :
        C(↥(range c ∩ B), range c)) e) := by
    rintro ⟨_, ⟨⟨y, s⟩, rfl⟩, hB⟩
    have hs : 1 / 2 < |(s : ℝ)| := not_le.1 fun h => hB ⟨_, h, rfl⟩
    rw [fundamentalGroup_map_injective_iff]
    intro q hq
    obtain ⟨p, rfl⟩ := hsurj s hs y q
    rw [← Path.Homotopic.Quotient.map_comp] at hq
    rw [(fundamentalGroup_map_injective_iff _ _).1
      (hleft ((⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩ :
        C(↥(range c ∩ B), range c)).comp (L s hs)) (fun z => hr _ _) y) p hq]
    rfl
  obtain ⟨e, he⟩ : ∃ e, ¬ Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩ :
        C(↥(range c ∩ B), B)) e) := by
    by_contra hall
    exact hA (fundamentalGroup_map_injective_of_union hc.isOpen_range hcl.isOpen_compl hAB hnice
      hIA (fun e => not_not.1 fun h => hall ⟨e, h⟩) _)
  obtain ⟨_, ⟨⟨y, s⟩, rfl⟩, hB⟩ := e
  have hs : 1 / 2 < |(s : ℝ)| := not_le.1 fun h => hB ⟨_, h, rfl⟩
  refine ⟨y, if 0 < (s : ℝ) then 1 else -1, by split_ifs <;> simp, fun t ht0 ht2 P hP hinj => he ?_⟩
  have ht : |(t : ℝ)| ≤ 1 / 2 ∧ 0 < (s : ℝ) * t := by
    rcases lt_trichotomy (s : ℝ) 0 with hs0 | hs0 | hs0
    · rw [if_neg hs0.asymm.elim] at ht0 ht2
      rw [abs_of_neg (show (t : ℝ) < 0 by linarith)]
      exact ⟨by linarith, mul_pos_of_neg_of_neg hs0 (by linarith)⟩
    · simp [hs0] at hs
      linarith
    · rw [if_pos hs0] at ht0 ht2
      rw [abs_of_pos (show 0 < (t : ℝ) by linarith)]
      exact ⟨by linarith, mul_pos hs0 (by linarith)⟩
  let Y : Set X := (c '' {p | |(p.2 : ℝ)| < |(t : ℝ)|})ᶜ
  have hBY : B ⊆ Y := compl_subset_compl.2 (image_mono fun p hp => le_trans (le_of_lt hp) ht.1)
  let j : C(↥(range c ∩ B), Y) :=
    ⟨Set.inclusion (inter_subset_right.trans hBY), continuous_inclusion _⟩
  have hY : ∀ (u : I) z, c (z, ⟨(1 - (u : ℝ)) * t + u * s, by
      exact convex_Ioo (-1 : ℝ) 1 t.2 s.2 (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel _ _)⟩) ∈
        Y := by
    rintro u z ⟨p, hp, e⟩
    rw [hc.injective e] at hp
    exact absurd hp (not_lt.2 (le_trans (le_min le_rfl (ht.1.trans hs.le))
      (min_abs_le_abs_convexComb (by rw [mul_comm]; exact ht.2) u)))
  have hhom : P.Homotopic (j.comp (L s hs)) := ⟨
    { toFun := fun q => ⟨_, hY q.1 q.2⟩
      continuous_toFun := (hc.continuous.comp (by fun_prop)).subtype_mk _
      map_zero_left := fun z => Subtype.ext (by simp [hP])
      map_one_left := fun z => Subtype.ext (by simp [j, L]) }⟩
  have hj := fundamentalGroup_map_injective_of_homotopic hhom hinj
  rw [fundamentalGroup_map_injective_iff] at hj ⊢
  intro q hq
  obtain ⟨p, rfl⟩ := hsurj s hs y q
  have hjB : j = (⟨Set.inclusion hBY, continuous_inclusion _⟩ : C(B, Y)).comp
      ⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩ := rfl
  rw [hj p (by
    rw [Path.Homotopic.Quotient.map_comp, hjB, Path.Homotopic.Quotient.map_comp, hq]
    rfl)]
  rfl

end Canon
