import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue

/-!
# What is left of a circle without a connected closed set

The complement of a closed preconnected subset of the circle is preconnected.

## Main results

* `Canon.Circle.isPreconnected_compl`
-/

noncomputable section

open Set
open scoped Real

namespace Canon

/-- The complement of a closed preconnected subset of the circle is preconnected. -/
theorem Circle.isPreconnected_compl {K : Set Circle} (hK : IsClosed K) (hc : IsPreconnected K) :
    IsPreconnected Kᶜ := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
  · simpa using isPreconnected_univ
  by_cases huniv : K = univ
  · simp [huniv, isPreconnected_empty]
  obtain ⟨a, ha⟩ := (ne_univ_iff_exists_notMem K).1 huniv
  obtain ⟨α, rfl⟩ := _root_.Circle.exp_surjective a
  have hrep : ∀ β z, ∃ u ∈ Ico β (β + 2 * π), _root_.Circle.exp u = z := fun β z => by
    obtain ⟨v, rfl⟩ := _root_.Circle.exp_surjective z
    refine ⟨toIcoMod Real.two_pi_pos β v, toIcoMod_mem_Ico _ _ _, ?_⟩
    exact _root_.Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos β v, by
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
      push_cast
      ring⟩
  set T := Icc α (α + 2 * π) ∩ _root_.Circle.exp ⁻¹' K
  have hT : IsCompact T := isCompact_Icc.inter_right (hK.preimage _root_.Circle.exp.continuous)
  obtain ⟨u, hu, huk⟩ := hrep α k
  have hTne : T.Nonempty := ⟨u, Ico_subset_Icc_self hu, show _root_.Circle.exp u ∈ K from huk ▸ hk⟩
  obtain ⟨⟨hs, hsK⟩, hsle⟩ := hT.sInf_mem hTne, fun v hv => csInf_le hT.bddBelow (a := v) hv
  obtain ⟨⟨ht, htK⟩, htle⟩ := hT.sSup_mem hTne, fun v hv => le_csSup hT.bddAbove (a := v) hv
  set s := sInf T
  set t := sSup T
  have hαs : α < s := lt_of_le_of_ne hs.1 fun h => ha (h ▸ hsK)
  have htα : t < α + 2 * π := lt_of_le_of_ne ht.2 fun h => ha (by
    rw [← _root_.Circle.exp_add_two_pi, ← h]
    exact htK)
  -- the set is the arc between them
  have harc : ∀ r ∈ Icc s t, _root_.Circle.exp r ∈ K := fun r hr => by
    by_contra hrK
    have hcov : K ⊆ _root_.Circle.exp '' Icc α r ∪ _root_.Circle.exp '' Icc r (α + 2 * π) :=
      fun z _ => by
      obtain ⟨v, hv, rfl⟩ := hrep α z
      rcases le_total v r with h | h
      exacts [Or.inl ⟨v, ⟨hv.1, h⟩, rfl⟩, Or.inr ⟨v, ⟨h, hv.2.le⟩, rfl⟩]
    have hinj : InjOn _root_.Circle.exp (Ico α (α + 2 * π)) :=
      _root_.Circle.exp_injOn_Ico (by linarith)
    have hdis : K ∩ (_root_.Circle.exp '' Icc α r ∩ _root_.Circle.exp '' Icc r
        (α + 2 * π)) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro z ⟨hz, ⟨v, hv, rfl⟩, w, hw, hwv⟩
      rcases hw.2.eq_or_lt with rfl | h
      · rw [_root_.Circle.exp_add_two_pi] at hwv
        exact ha (hwv ▸ hz)
      · obtain rfl : w = v := hinj ⟨by linarith [hr.1, hw.1], h⟩
          ⟨hv.1, by linarith [hv.2, hw.1]⟩ hwv
        exact hrK (le_antisymm hv.2 hw.1 ▸ hz)
    rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hc) _ _
      (isCompact_Icc.image _root_.Circle.exp.continuous).isClosed
      (isCompact_Icc.image _root_.Circle.exp.continuous).isClosed hcov hdis with h | h
    · obtain ⟨v, hv, e⟩ := h htK
      have : v = t := hinj ⟨hv.1, by linarith [hv.2, hr.2]⟩ ⟨ht.1, htα⟩ e
      exact hrK (show r = t by linarith [hv.2, hr.2] ▸ htK)
    · obtain ⟨v, hv, e⟩ := h hsK
      rcases hv.2.eq_or_lt with rfl | hlt
      · exact ha (by rw [← _root_.Circle.exp_add_two_pi, e]; exact hsK)
      · have : v = s :=
          hinj ⟨by linarith [hv.1, hr.1], hlt⟩ ⟨hs.1, by linarith [ht.2, hr.1, hr.2]⟩ e
        exact hrK (show r = s by linarith [hv.1, hr.1] ▸ hsK)
  have hcompl : Kᶜ = _root_.Circle.exp '' Ioo t (s + 2 * π) := by
    ext z
    constructor
    · intro hz
      obtain ⟨v, hv, rfl⟩ := hrep s z
      exact ⟨v, ⟨lt_of_not_ge fun h => hz (harc v ⟨hv.1, h⟩), hv.2⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩ hvK
      obtain ⟨w, hw, e⟩ := hrep α (_root_.Circle.exp v)
      have hwT : w ∈ T := ⟨Ico_subset_Icc_self hw, show _root_.Circle.exp w ∈ K from e.symm ▸ hvK⟩
      have hst : s ≤ t := hsle t ⟨ht, htK⟩
      obtain rfl : w = v := _root_.Circle.exp_injOn_Ico (a := s) (b := s + 2 * π) (by linarith)
        ⟨hsle w hwT, by linarith [htle w hwT]⟩ ⟨by linarith [hv.1], hv.2⟩ e
      linarith [hv.1, htle w hwT]
  rw [hcompl]
  exact isPreconnected_Ioo.image _ _root_.Circle.exp.continuous.continuousOn

end Canon

end
