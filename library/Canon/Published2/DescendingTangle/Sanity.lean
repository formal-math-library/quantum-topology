/-
Tests of totally descending tangles: a loop, two crossing bands, the connector and the base points.
-/
import Canon.Lemmas.Links2.CrossedBands
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Transport
import Canon.Published2.DescendingTangle

/-!
# Tests of totally descending tangles

A curve with a loop is totally descending if it runs downwards. Two straight bands that cross over
the centre of the disc form the standard tangle of their connector exactly if the first is above the
second and neither of them turns about its core. A standard tangle determines its connector. Other
choices of base points than that of the standard orientation belong to other numberings of the end
points.
-/

namespace Published2.DescendingTangle.Sanity

open Set Skein Published2.CrossedBands
open scoped Manifold ContDiff

/-- A nodal cubic whose height is proportional to the time is totally descending exactly if it runs
downwards. -/
theorem isTotallyDescending_loop_iff (h : ℝ) :
    IsTotallyDescending (fun _ : Fin 1 ↦ univ) (fun _ s ↦ !₂[s ^ 2 - 1, s ^ 3 - s, h * s]) ↔
      h < 0 := by
  constructor
  · intro H
    have := H (0, -1) (0, 1) ⟨mem_univ _, mem_univ _, by norm_num, by norm_num⟩
      (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, by norm_num⟩))
    simp at this
    linarith
  · rintro hh ⟨i, s⟩ ⟨j, t⟩ ⟨-, -, hne, he⟩ hlt
    obtain rfl := Subsingleton.elim i j
    have hst : s < t := by simpa [Prod.Lex.toLex_lt_toLex] using hlt
    simpa using mul_lt_mul_of_neg_left hst hh

/-- A strand that does not cross itself is totally descending, even if it rises. -/
theorem isTotallyDescending_line (h : ℝ) :
    IsTotallyDescending (fun _ : Fin 1 ↦ univ) (fun _ s ↦ !₂[s, 0, h * s]) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ ⟨-, -, hne, he⟩ -
  exact absurd (Prod.ext (Subsingleton.elim i j) (by simpa using he)) hne

/-- Two straight bands cross over the centre of the disc. The first joins the end points `0` and
`3`, the second joins `1` and `2`. They are a standard tangle exactly for this connector, if the
first band lies above the second and neither of them turns about its core. -/
theorem isStandard_bar_iff {z : Fin 2 → ℝ} (hz : ∀ j, 1 / 10 < z j ∧ z j < 9 / 10)
    (h : 1 / 5 < |z 0 - z 1|) (k : Fin 2 → ℤ) (d : Fin 4 → Fin 4) :
    IsStandard (n := 2) (barEnd z) d (arcSet (bar z k)) ↔
      d = ![3, 2, 1, 0] ∧ z 1 < z 0 ∧ k = 0 := by
  constructor
  · rintro ⟨hd, -, α, a, ⟨hα, hlo⟩, ha, hL, hends, hdesc, hflat⟩
    have hcore {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
        ((s, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨hs, by simp⟩
    have hbar (i : Fin 4) : barEnd z i 0 2 = z (![0, 1, 1, 0] i) := by
      fin_cases i <;> simp [barEnd, bar]
    have hnear (j : Fin 2) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
        |a j p 2 - z (![0, 1, 1, 0] (α j))| ≤ 1 / 10 := by
      refine abs_sub_le_of_isPreconnected h (k := k) ((isPreconnected_Icc.prod
        isPreconnected_Icc).image _ (ha.2.2.1 j).continuousOn) ?_ ⟨(0, 0), by simp, rfl⟩
        ⟨p, hp, rfl⟩ ((hends j).1 ▸ hbar _)
      rintro _ ⟨q, hq, rfl⟩
      exact hL ▸ ⟨j, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩
    have hlev (j : Fin 2) : α j = 0 ∧ d (α j) = 3 ∨ α j = 1 ∧ d (α j) = 2 := by
      refine (by decide : ∀ x y : Fin 4, x < y →
        (![0, 1, 1, 0] x : Fin 2) = ![0, 1, 1, 0] y → x = 0 ∧ y = 3 ∨ x = 1 ∧ y = 2) _ _ (hlo j) ?_
      have := hnear j (hcore (s := 1) (by simp))
      rw [(hends j).2, hbar] at this
      exact eq_of_abs_sub_le h this (by simp)
    have h01 := hα (show (0 : Fin 2) < 1 by simp)
    obtain ⟨⟨h0, h3⟩, h1, h2⟩ : (α 0 = 0 ∧ d (α 0) = 3) ∧ α 1 = 1 ∧ d (α 1) = 2 := by
      rcases hlev 0 with h | h <;> rcases hlev 1 with h' | h' <;> simp_all
    rw [h0] at h3
    rw [h1] at h2
    replace hnear {j : Fin 2} {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
        |a j p 2 - z j| ≤ 1 / 10 := by
      convert hnear j hp
      fin_cases j <;> simp [h0, h1]
    refine ⟨?_, ?_, ?_⟩
    · have h4 : d 2 = 1 := h2 ▸ (hd 1).1
      have h5 : d 3 = 0 := h3 ▸ (hd 0).1
      funext i
      fin_cases i
      exacts [h3, h2, h4, h5]
    · have hc (j : Fin 2) : ContinuousOn (fun s ↦ a j (s, 0)) (Icc 0 1) :=
        (ha.2.2.1 j).continuousOn.comp (by fun_prop) fun s hs ↦ hcore hs
      obtain ⟨s, hs, t, ht, e⟩ := exists_crossing (hc 0) (hc 1)
        (fun s hs ↦ (ha.2.2.2.2.2.2.1 0 _ (hcore hs)).1.1)
        (fun s hs ↦ (ha.2.2.2.2.2.2.1 1 _ (hcore hs)).1.1)
        (by simp [hends, h0, h3, barEnd, bar, along, side]; norm_num)
        (by simp [hends, h1, h2, barEnd, bar, along, side]; norm_num)
      have h4 := hdesc (0, s) (1, t) ⟨hs, ht, by simp, e⟩
        (Prod.Lex.toLex_lt_toLex.2 (.inl (by simp)))
      simp only at h4
      have h5 := abs_le.1 (hnear (j := 0) (hcore hs))
      have h6 := abs_le.1 (hnear (j := 1) (hcore ht))
      rcases lt_abs.1 h with h | h <;> linarith
    · by_contra hk
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hk
      obtain ⟨s, hs, hcos⟩ := exists_cos_turn_eq_zero hj
      have hpre {t : ℝ} (ht : |t| ≤ 1) :
          ∃ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j p = bar z k j (s, t) := by
        obtain ⟨i, s', t', h0, h1, ht', e⟩ : bar z k j (s, t) ∈ arcSet a :=
          hL ▸ ⟨j, s, t, hs.1, hs.2, ht, rfl⟩
        have hp : ((s', t') : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨h0, h1⟩, abs_le.1 ht'⟩
        obtain rfl : i = j := eq_of_abs_sub_le h (hnear hp)
          (e ▸ abs_bar_two_sub_le z k j (q := (s, t)) (abs_le.1 ht))
        exact ⟨_, hp, e⟩
      obtain ⟨p, hp, ep⟩ := hpre (t := 0) (by simp)
      obtain ⟨q, hq, eq⟩ := hpre (t := 1) (by simp)
      have hpq : p = q := hflat j hp hq (by simp [ep, eq, bar, along, side, hcos])
      have h4 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) (ep.symm.trans (hpq ▸ eq))
      have h5 := Real.sin_sq_add_cos_sq (turn (k j) s)
      simp [bar] at h4
      simp [hcos, h4] at h5
  · rintro ⟨rfl, h10, rfl⟩
    refine ⟨by decide, fun i t ht ↦ barEnd_sq_add_sq z i ht, ![0, 1], bar z 0, ⟨?_, by decide⟩,
      isRelLinkParam_bar hz h 0, rfl, fun j ↦ ?_, ?_, injOn_bar_zero z⟩
    · rw [Fin.strictMono_iff_lt_succ]
      decide
    · fin_cases j <;> simp [barEnd]
    · rintro ⟨i, s⟩ ⟨j, t⟩ ⟨hs, ht, hne, he⟩ hlt
      rcases Prod.Lex.toLex_lt_toLex.1 hlt with hij | ⟨hij, -⟩
      · obtain ⟨rfl, rfl⟩ := (by decide : ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1) i j hij
        simpa [bar] using h10
      · obtain rfl : i = j := hij
        have hst : s = t := congrArg Prod.fst (injOn_bar_zero z i ⟨hs, by simp⟩ ⟨ht, by simp⟩ he)
        exact absurd (congrArg _ hst) hne

variable {n : ℕ} {ξ : Fin (2 * n) → ℝ → EuclideanSpace ℝ (Fin 3)}
  {d d' : Fin (2 * n) → Fin (2 * n)} {L : Set (EuclideanSpace ℝ (Fin 3))}

/-- A standard tangle is a framed tangle of the cylinder. -/
theorem isRelLink_of_isStandard (h : IsStandard ξ d L) :
    Skein.Directed.IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} ξ L := by
  obtain ⟨-, -, -, a, -, ha, rfl, -⟩ := h
  exact ⟨0, n, _, a, ha, by simp [bandSet]⟩

/-- The standard tangle without end points is empty. -/
theorem isStandard_zero_iff {ξ : Fin (2 * 0) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {d : Fin (2 * 0) → Fin (2 * 0)} : IsStandard ξ d L ↔ L = ∅ := by
  constructor
  · rintro ⟨-, -, -, a, -, -, rfl, -⟩
    simp [arcSet]
  · rintro rfl
    exact ⟨Fin.rec0, Fin.rec0, Fin.elim0, Fin.elim0, by simp [StrictMono],
      by simp [IsRelLinkParam, IsBandFamily], by simp [arcSet], by simp, fun a ↦ a.1.elim0, by simp⟩

/-- Each end point belongs to a strand, as its lower or as its higher end point. -/
theorem exists_eq_or_eq {α : Fin n → Fin (2 * n)} (hd : Function.Involutive d)
    (hα : StrictMono α) (hlo : ∀ j, α j < d (α j)) (i : Fin (2 * n)) :
    ∃ j, i = α j ∨ i = d (α j) := by
  have hb : Function.Bijective (Sum.elim α (d ∘ α)) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hα.injective.sumElim
      (hd.injective.comp hα.injective) fun i j h ↦ lt_asymm (hlo j) ?_, by simp [two_mul]⟩
    simpa [h, hd _] using hlo i
  obtain ⟨j | j, rfl⟩ := hb.2 i
  exacts [⟨j, .inl rfl⟩, ⟨j, .inr rfl⟩]

/-- The tangle determines the connector: end points are partners if they lie in one component. -/
theorem connector_unique (h : IsStandard ξ d L) (h' : IsStandard ξ d' L) : d = d' := by
  obtain ⟨hd, -, α, a, ⟨hα, hlo⟩, ha, hL, he, -⟩ := h
  obtain ⟨hd', -, α', a', ⟨hα', hlo'⟩, ha', hL', he', -⟩ := h'
  funext i
  have hS : ∃ S ⊆ L, IsPreconnected S ∧ ξ i 0 ∈ S ∧ ξ (d i) 0 ∈ S := by
    obtain ⟨j, hj⟩ := exists_eq_or_eq (fun i ↦ (hd i).1) hα hlo i
    refine ⟨a j '' Icc 0 1 ×ˢ Icc (-1) 1, ?_, (isPreconnected_Icc.prod
      isPreconnected_Icc).image _ (ha.2.2.1 j).continuousOn, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact hL ▸ ⟨j, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩
    · have h0 : ξ (α j) 0 ∈ a j '' Icc 0 1 ×ˢ Icc (-1) 1 := ⟨(0, 0), by simp, (he j).1⟩
      have h1 : ξ (d (α j)) 0 ∈ a j '' Icc 0 1 ×ˢ Icc (-1) 1 := ⟨(1, 0), by simp, (he j).2⟩
      rcases hj with rfl | rfl
      exacts [⟨h0, h1⟩, ⟨h1, (hd _).1.symm ▸ h0⟩]
  have hend (i : Fin (2 * n)) : ∃ j, (i = α' j ∨ i = d' (α' j)) ∧
      ξ i 0 ∈ a' j '' Icc 0 1 ×ˢ Icc (-1) 1 := by
    obtain ⟨j, rfl | rfl⟩ := exists_eq_or_eq (fun i ↦ (hd' i).1) hα' hlo' i
    exacts [⟨j, .inl rfl, (0, 0), by simp, (he' j).1⟩, ⟨j, .inr rfl, (1, 0), by simp, (he' j).2⟩]
  obtain ⟨S, hS, hSc, hx, hy⟩ := hS
  obtain ⟨j, hj, hxj⟩ := hend i
  obtain ⟨l, hl, hyl⟩ := hend (d i)
  have hcl (j : Fin n) : IsClosed (a' j '' Icc 0 1 ×ˢ Icc (-1) 1) :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (ha'.2.2.1 j).continuousOn).isClosed
  have hsub : S ⊆ a' j '' Icc 0 1 ×ˢ Icc (-1) 1 ∪
      ⋃ m : {m // m ≠ j}, a' m '' Icc 0 1 ×ˢ Icc (-1) 1 := fun x hx ↦ by
    obtain ⟨m, s, t, h0, h1, ht, e⟩ := hL' ▸ hS hx
    have hm : x ∈ a' m '' Icc 0 1 ×ˢ Icc (-1) 1 := ⟨(s, t), ⟨⟨h0, h1⟩, abs_le.1 ht⟩, e⟩
    obtain rfl | hmj := eq_or_ne m j
    exacts [.inl hm, .inr (mem_iUnion.2 ⟨⟨m, hmj⟩, hm⟩)]
  obtain rfl : j = l := by
    by_contra hjl
    obtain ⟨_, -, ⟨p, hp, rfl⟩, hm⟩ := isPreconnected_closed_iff.1 hSc _ _ (hcl j)
      (isClosed_iUnion_of_finite fun m : {m // m ≠ j} ↦ hcl m) hsub ⟨_, hx, hxj⟩
      ⟨_, hy, mem_iUnion.2 ⟨⟨l, Ne.symm hjl⟩, hyl⟩⟩
    obtain ⟨m, q, hq, e⟩ := mem_iUnion.1 hm
    exact m.2 (ha'.2.2.2.2.1 _ _ _ hq _ hp e).1
  have h1 := (hd i).2
  have h2 := (hd' (α' j)).1
  rcases hj with rfl | rfl <;> rcases hl with h | h <;> simp_all

/-- The base points of the strands may be chosen freely, one end point of each pair in any order.
The tangles without closed strands that are totally descending for this choice are the standard
tangles for a numbering of the end points that depends on the choice only. -/
theorem exists_perm_isStandard_iff {α : Fin n → Fin (2 * n)} (hd : ∀ i, d (d i) = i ∧ d i ≠ i)
    (hα : ∀ i, ∃ j, i = α j ∨ i = d (α j)) : ∃ σ : Equiv.Perm (Fin (2 * n)),
    ∀ ξ : Fin (2 * n) → ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1) → ∀ L,
      (IsStandard (fun i ↦ ξ (σ i)) (fun i ↦ σ.symm (d (σ i))) L ↔
        ∃ a : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
          IsRelLinkParam 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} ξ
            (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) a ∧ L = arcSet a ∧
          (∀ j, a j (0, 0) = ξ (α j) 0 ∧ a j (1, 0) = ξ (d (α j)) 0) ∧
          IsTotallyDescending (fun _ ↦ Icc 0 1) (fun j s ↦ a j (s, 0)) ∧
          ∀ j, InjOn (fun p ↦ (a j p 0, a j p 1)) (Icc 0 1 ×ˢ Icc (-1) 1)) := by
  have hb : Function.Injective (Sum.elim α (d ∘ α)) := by
    refine ((Fintype.bijective_iff_surjective_and_card _).2 ⟨fun i ↦ ?_, by simp [two_mul]⟩).1
    obtain ⟨j, rfl | rfl⟩ := hα i
    exacts [⟨.inl j, rfl⟩, ⟨.inr j, rfl⟩]
  have hcast : StrictMono (Fin.castLE (by omega) : Fin n → Fin (2 * n)) := Fin.strictMono_castLE _
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ α hcast.injective
    (hb.comp Sum.inl_injective)
  have hlt (j : Fin n) : Fin.castLE (by omega) j < σ.symm (d (σ (Fin.castLE (by omega) j))) := by
    by_contra h
    have h1 : (σ.symm (d (σ (Fin.castLE (by omega) j)))).1 < n :=
      (Fin.le_def.1 (not_lt.1 h)).trans_lt j.2
    have h2 : α ⟨_, h1⟩ = d (α j) := by
      rw [← hσ, ← hσ]
      exact σ.apply_symm_apply _
    exact Sum.inl_ne_inr (hb (a₁ := .inl _) (a₂ := .inr j) h2)
  refine ⟨σ, fun ξ hξ L ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨-, -, β, a, ⟨hβ, hlo⟩, ha, rfl, he, h⟩
    obtain rfl : β = Fin.castLE (by omega) := by
      refine (hβ.range_inj hcast).1 (Set.eq_of_subset_of_ncard_le ?_ ?_)
      · rintro _ ⟨j, rfl⟩
        obtain ⟨i, hi | hi⟩ := hα (σ (β j))
        · exact ⟨i, σ.injective ((hσ i).trans hi.symm)⟩
        · have h1 : β j < σ.symm (d (σ (β j))) := hlo j
          have h2 := hlt i
          rw [hi, (hd _).1, ← hσ, σ.symm_apply_apply] at h1
          rw [hσ, ← hi, σ.symm_apply_apply] at h2
          exact absurd h1 h2.not_gt
      · rw [Set.ncard_range_of_injective hβ.injective,
          Set.ncard_range_of_injective hcast.injective]
    exact ⟨a, (RelKauffmanCylinder.isRelLinkParam_relabel ξ σ _ a).1 ha, rfl,
      fun j ↦ by simpa [hσ] using he j, h⟩
  · rintro ⟨a, ha, rfl, he, h⟩
    exact ⟨fun i ↦ by simp [hd, Equiv.symm_apply_eq], fun i ↦ hξ _, _, a, ⟨hcast, hlt⟩,
      (RelKauffmanCylinder.isRelLinkParam_relabel ξ σ _ a).2 ha, rfl,
      fun j ↦ by simpa [hσ] using he j, h⟩

end Published2.DescendingTangle.Sanity
