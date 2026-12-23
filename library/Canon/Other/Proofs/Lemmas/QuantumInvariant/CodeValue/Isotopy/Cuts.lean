import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Cutting a closed set of numbers into small pieces

A closed set which misses the ends of an interval is covered by finitely many intervals with ends
outside it, each as small as a given property asks, provided that the property holds near every
interval contained in the set.

## Main results

* `CodeValue.exists_cuts`: the pieces.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.CodeValue

/-- A property holding near every point of an interval holds on a slightly longer one. -/
theorem exists_Icc_of_forall_eventually {u v : ℝ} {p : ℝ → Prop}
    (h : ∀ t ∈ Icc u v, ∀ᶠ s in 𝓝 t, p s) : ∃ ε > 0, ∀ t ∈ Icc (u - ε) (v + ε), p t := by
  rcases lt_or_ge v u with huv | huv
  · refine ⟨(u - v) / 4, by linarith, fun t ht => ?_⟩
    linarith [ht.1, ht.2]
  obtain ⟨δ, hδ, hu⟩ := Metric.eventually_nhds_iff.1 (h u (left_mem_Icc.2 huv))
  obtain ⟨δ', hδ', hv⟩ := Metric.eventually_nhds_iff.1 (h v (right_mem_Icc.2 huv))
  have hm := lt_min hδ hδ'
  refine ⟨min δ δ' / 2, by linarith, fun t ht => ?_⟩
  rcases lt_or_ge t u with htu | htu
  · refine hu ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, min_le_left δ δ']
  rcases lt_or_ge v t with hvt | hvt
  · refine hv ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.2, min_le_right δ δ']
  exact (h t ⟨htu, hvt⟩).self_of_nhds

/-- A closed set missing `c` and `c + 1` is covered between them by intervals with ends outside it
and with the property `Good`. -/
theorem exists_cuts {W : Set ℝ} (hW : IsClosed W) {c : ℝ} (hc : c ∉ W) (hc' : c + 1 ∉ W)
    {Good : ℝ → ℝ → Prop} (hmono : ∀ d e d' e', d ≤ d' → e' ≤ e → Good d e → Good d' e')
    (hgood : ∀ u v, u ≤ v → Icc u v ⊆ W → Icc u v ⊆ Ioo c (c + 1) →
      ∃ ε > 0, Good (u - ε) (v + ε)) :
    ∃ S : Finset (ℝ × ℝ),
      (∀ q ∈ S, c ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ c + 1 ∧ q.1 ∉ W ∧ q.2 ∉ W ∧ Good q.1 q.2 ∧
        ∃ x ∈ W, x ∈ Ioo q.1 q.2) ∧
      (∀ x ∈ W, x ∈ Icc c (c + 1) → ∃ q ∈ S, x ∈ Ioo q.1 q.2) ∧
      ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → q.2 ≤ q'.1 ∨ q'.2 ≤ q.1 := by
  classical
  -- a good interval about every point of the set
  have hloc : ∀ x ∈ W ∩ Icc c (c + 1), ∃ d e, c ≤ d ∧ d < x ∧ x < e ∧ e ≤ c + 1 ∧ d ∉ W ∧
      e ∉ W ∧ Good d e := by
    rintro x ⟨hxW, hxc, hxc'⟩
    set A := Icc c x \ W
    set A' := Icc x (c + 1) \ W
    have hA : A.Nonempty := ⟨c, left_mem_Icc.2 hxc, hc⟩
    have hA' : A'.Nonempty := ⟨c + 1, right_mem_Icc.2 hxc', hc'⟩
    have hAb : BddAbove A := ⟨x, fun t ht => ht.1.2⟩
    have hAb' : BddBelow A' := ⟨x, fun t ht => ht.1.1⟩
    set u := sSup A
    set v := sInf A'
    have hux : u ≤ x := csSup_le hA fun t ht => ht.1.2
    have hxv : x ≤ v := le_csInf hA' fun t ht => ht.1.1
    have hcu : c ≤ u := le_csSup hAb ⟨left_mem_Icc.2 hxc, hc⟩
    have hvc : v ≤ c + 1 := csInf_le hAb' ⟨right_mem_Icc.2 hxc', hc'⟩
    have hu : u ∈ W := by
      by_contra hu
      have hlt : u < x := hux.lt_of_ne fun h => hu (h ▸ hxW)
      obtain ⟨t, ht, ht'⟩ := ((eventually_of_mem (mem_nhdsWithin_of_mem_nhds (a := u) (t := Ioi u)
        (hW.isOpen_compl.mem_nhds hu)) fun t ht => ht).and (Ioo_mem_nhdsGT hlt)).exists
      exact (le_csSup hAb ⟨⟨hcu.trans ht'.1.le, ht'.2.le⟩, ht⟩).not_gt ht'.1
    have hv : v ∈ W := by
      by_contra hv
      have hlt : x < v := hxv.lt_of_ne fun h => hv (h ▸ hxW)
      obtain ⟨t, ht, ht'⟩ := ((eventually_of_mem (mem_nhdsWithin_of_mem_nhds (a := v) (t := Iio v)
        (hW.isOpen_compl.mem_nhds hv)) fun t ht => ht).and (Ioo_mem_nhdsLT hlt)).exists
      exact (csInf_le hAb' ⟨⟨ht'.1.le, ht'.2.le.trans hvc⟩, ht⟩).not_gt ht'.2
    have hsub : Icc u v ⊆ W := fun t ht => by
      by_contra htW
      rcases le_total t x with htx | htx
      · exact htW (le_antisymm ht.1 (le_csSup hAb ⟨⟨hcu.trans ht.1, htx⟩, htW⟩) ▸ hu)
      · exact htW (le_antisymm (csInf_le hAb' ⟨⟨htx, ht.2.trans hvc⟩, htW⟩) ht.2 ▸ hv)
    have hcu' : c < u := hcu.lt_of_ne fun h => hc (h ▸ hu)
    have hvc' : v < c + 1 := hvc.lt_of_ne fun h => hc' (h ▸ hv)
    obtain ⟨ε, hε, hG⟩ := hgood u v (hux.trans hxv) hsub
      fun t ht => ⟨hcu'.trans_le ht.1, ht.2.trans_lt hvc'⟩
    obtain ⟨d, hd, hdu⟩ := exists_lt_of_lt_csSup hA (show u - ε < u by linarith)
    obtain ⟨e, he, hev⟩ := exists_lt_of_csInf_lt hA' (show v < v + ε by linarith)
    exact ⟨d, e, hd.1.1, hd.1.2.lt_of_ne fun h => hd.2 (h ▸ hxW),
      he.1.1.lt_of_ne fun h => he.2 (h ▸ hxW), he.1.2, hd.2, he.2,
      hmono _ _ _ _ hdu.le hev.le hG⟩
  choose! D E hD using hloc
  obtain ⟨T, hT, hTf, hTc⟩ := (isCompact_Icc.inter_left hW).elim_finite_subcover_image
    (c := fun x => Ioo (D x) (E x)) (b := W ∩ Icc c (c + 1)) (fun _ _ => isOpen_Ioo)
    fun x hx => mem_biUnion hx ⟨(hD x hx).2.1, (hD x hx).2.2.1⟩
  set N : Finset ℝ := {c, c + 1} ∪ hTf.toFinset.image D ∪ hTf.toFinset.image E with hN
  have hNW : ∀ t ∈ N, t ∉ W ∧ t ∈ Icc c (c + 1) := by
    intro t ht
    simp only [hN, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finite.mem_toFinset] at ht
    rcases ht with ((rfl | rfl) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
    · exact ⟨hc, by simp⟩
    · exact ⟨hc', by simp⟩
    all_goals
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, -⟩ := hD x (hT hx)
      first
      | exact ⟨h₅, h₁, by linarith⟩
      | exact ⟨h₆, by linarith, h₄⟩
  set S := (N ×ˢ N).filter fun q => q.1 < q.2 ∧ (∀ t ∈ N, t ∉ Ioo q.1 q.2) ∧
    ∃ x ∈ W, x ∈ Ioo q.1 q.2
  have hcover : ∀ x ∈ W, x ∈ Icc c (c + 1) → ∃ d ∈ N, ∃ e ∈ N, d < x ∧ x < e ∧
      ∀ t ∈ N, t ∉ Ioo d e := by
    intro x hxW hx
    have h₁ : (N.filter (· ≤ x)).Nonempty := ⟨c, by simp [hN, hx.1]⟩
    have h₂ : (N.filter (x ≤ ·)).Nonempty := ⟨c + 1, by simp [hN, hx.2]⟩
    obtain ⟨hdN, hdx⟩ := Finset.mem_filter.1 (Finset.max'_mem _ h₁)
    obtain ⟨heN, hex⟩ := Finset.mem_filter.1 (Finset.min'_mem _ h₂)
    refine ⟨_, hdN, _, heN, hdx.lt_of_ne fun h => (hNW _ hdN).1 (by rw [h]; exact hxW),
      hex.lt_of_ne fun h => (hNW _ heN).1 (by rw [← h]; exact hxW), fun t ht htI => ?_⟩
    rcases le_total t x with h | h
    · exact (Finset.le_max' _ _ (Finset.mem_filter.2 ⟨ht, h⟩)).not_gt htI.1
    · exact (Finset.min'_le _ _ (Finset.mem_filter.2 ⟨ht, h⟩)).not_gt htI.2
  refine ⟨S, fun q hq => ?_, fun x hxW hx => ?_, fun q hq q' hq' hne => ?_⟩
  · simp only [S, Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨h₁, h₂⟩, hlt, hno, x, hxW, hx⟩ := hq
    refine ⟨(hNW _ h₁).2.1, hlt, (hNW _ h₂).2.2, (hNW _ h₁).1, (hNW _ h₂).1, ?_, x, hxW, hx⟩
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1
      (hTc ⟨hxW, (hNW _ h₁).2.1.trans hx.1.le, hx.2.le.trans (hNW _ h₂).2.2⟩)
    refine hmono _ _ _ _ ?_ ?_ (hD z (hT hz)).2.2.2.2.2.2
    · exact not_lt.1 fun h => hno (D z) (by
        simp only [hN, Finset.mem_union, Finset.mem_image, Finite.mem_toFinset]
        exact .inl (.inr ⟨z, hz, rfl⟩)) ⟨h, hxz.1.trans hx.2⟩
    · exact not_lt.1 fun h => hno (E z) (by
        simp only [hN, Finset.mem_union, Finset.mem_image, Finite.mem_toFinset]
        exact .inr ⟨z, hz, rfl⟩) ⟨hx.1.trans hxz.2, h⟩
  · obtain ⟨d, hd, e, he, hdx, hxe, hno⟩ := hcover x hxW hx
    exact ⟨(d, e), by
      simp only [S, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hd, he⟩, hdx.trans hxe, hno, x, hxW, hdx, hxe⟩, hdx, hxe⟩
  · simp only [S, Finset.mem_filter, Finset.mem_product] at hq hq'
    obtain ⟨⟨h₁, h₂⟩, hlt, hno, -⟩ := hq
    obtain ⟨⟨h₁', h₂'⟩, hlt', hno', -⟩ := hq'
    by_contra hcon
    push Not at hcon
    refine hne (Prod.ext (le_antisymm (not_lt.1 fun h => hno' _ h₁ ⟨h, hcon.2⟩)
      (not_lt.1 fun h => hno _ h₁' ⟨h, hcon.1⟩)) ?_)
    exact le_antisymm (not_lt.1 fun h => hno _ h₂' ⟨hcon.2, h⟩)
      (not_lt.1 fun h => hno' _ h₂ ⟨hcon.1, h⟩)

end Canon.CodeValue

end
