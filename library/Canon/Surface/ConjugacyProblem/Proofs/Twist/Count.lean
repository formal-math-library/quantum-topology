/-
The translates of a crossing line which meet another one are counted by the twist.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.MinimalPosition
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Position

/-!
# The count of meeting translates

Let lines `X` and `Y` cross `L`.  A translate of `X` along `L` meets `Y` exactly if it separates
the ends of `Y`, so the translates meeting `Y` are counted by the twist of `Y` against `X`.  They
meet `Y` at different places, at most one beyond either neighbouring translate of `L`, and in
each period at most as many as the curves meet, which bounds the twist.

## Main results

* `NormalSurfaces.Conjugacy.ncard_meets_eq_natAbs_lineTwist`: the count.
* `NormalSurfaces.Conjugacy.natAbs_lineTwist_le`: the bound.
-/

noncomputable section

open Set Function Filter Surface Topology Canon
open scoped Manifold ContDiff Pointwise

namespace NormalSurfaces.Conjugacy

variable {G : ℕ} {M : MarkedSurface G} {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → M.carrier} {L X Y : Line p}
  {h : Canon.deckTransformations p} (hp : IsCoveringMap p) (hps : Surjective p)

include hp hps

/-- A line which meets `Z` has one end behind it, seen from any end off it; one which misses it
has both or none. -/
private theorem meets_iff_separated {Z : Line p} (hZY : InPosition Z Y)
    (hZL : InPosition Z L) (hLZ : (Z.range ∩ L.range).Nonempty)
    (hh : h = Y.elt ∨ h = Y.elt⁻¹) :
    (Z.range ∩ Y.range).Nonempty ↔
      ¬(¬ SameEnds Z.range h L.elt⁻¹ ↔ ¬ SameEnds Z.range h⁻¹ L.elt⁻¹) := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨σ, hσ⟩ := exists_isSide o hp Z
  obtain ⟨_, hz, t, rfl⟩ := hLZ
  obtain ⟨b, -, -, -, hγ⟩ := hZL.exists_eventually o hp hps hσ hz
  have hswap : ¬(¬ SameEnds Z.range h L.elt⁻¹ ↔ ¬ SameEnds Z.range h⁻¹ L.elt⁻¹) ↔
      ¬(¬ SameEnds Z.range Y.elt L.elt⁻¹ ↔ ¬ SameEnds Z.range Y.elt⁻¹ L.elt⁻¹) := by
    rcases hh with rfl | rfl
    · rfl
    · rw [inv_inv]
      exact not_congr iff_comm
  rw [hswap]
  constructor
  · rintro ⟨_, hyZ, s, rfl⟩
    obtain ⟨c, -, -, hc, hc'⟩ := hZY.exists_eventually o hp hps hσ hyZ
    rw [hσ.sameEnds_iff hc hγ, hσ.sameEnds_iff hc' hγ]
    cases b <;> cases c <;> simp
  · intro hsep
    by_contra hne
    have hdis : Disjoint Y.range Z.range :=
      disjoint_left.2 fun z hz hz' => hne ⟨z, hz', hz⟩
    by_cases hkeep : ∀ j : ℤ, j ≠ 0 → Y.elt ^ j • Z.lift 0 ∉ Z.range
    · obtain ⟨c, hc⟩ := hσ.exists_eventually (g := Y.elt) hkeep (Z.smul_lift_zero_mem hp)
      obtain ⟨c', hc'⟩ := hσ.exists_eventually (g := Y.elt⁻¹)
        (fun j hj => by rw [inv_zpow']; exact hkeep (-j) (by omega)) (Z.smul_lift_zero_mem hp)
      obtain rfl : c = c' := by
        obtain ⟨n, hn, hn'⟩ := ((hc (Y.lift 0)).and (hc' (Y.lift 0))).exists
        rw [← hn.2, ← hn'.2, ← zpow_natCast, ← zpow_natCast, inv_zpow', ← Y.lift_add_int,
          ← Y.lift_add_int]
        exact hσ.const (isPreconnected_range Y.lift.continuous) hdis (mem_range_self _)
          (mem_range_self _)
      rw [hσ.sameEnds_iff hc hγ, hσ.sameEnds_iff hc' hγ] at hsep
      exact hsep Iff.rfl
    · push Not at hkeep
      obtain ⟨j, hj, hmem⟩ := hkeep
      refine hsep (iff_of_true (fun hs => ?_) fun hs => ?_)
      · exact Z.zpow_notMem_of_sameEnds hp (hs.trans hs.symm) j hj hmem
      · exact Z.zpow_notMem_of_sameEnds hp (hs.trans hs.symm) (-j) (by omega)
          (by rwa [inv_zpow', neg_neg])

/-- The translates of `X` meeting `Y` are those between the positions of the two ends of `Y`. -/
theorem meets_eq_Ioc (hLX : InPosition L X) (hLY : InPosition L Y) (hXY : InPosition X Y)
    (hXL : (L.range ∩ X.range).Nonempty) (hYL : (L.range ∩ Y.range).Nonempty)
    (hh : h = Y.elt ∨ h = Y.elt⁻¹) :
    {m : ℤ | (L.elt ^ m • X.range ∩ Y.range).Nonempty} =
      Finset.Ioc (min (endPos L.elt X.range h) (endPos L.elt X.range h⁻¹))
        (max (endPos L.elt X.range h) (endPos L.elt X.range h⁻¹)) := by
  have hpos : ∀ {k : Canon.deckTransformations p}, (k = Y.elt ∨ k = Y.elt⁻¹) → ∀ m : ℤ,
      ¬ SameEnds (L.elt ^ m • X.range) k L.elt⁻¹ ↔ m ≤ endPos L.elt X.range k := fun {k} hk =>
    (hLY.endsBeyond hp hps hYL hk).not_behind_iff hp hps hLX hXL
      ⟨hLX.transverse, hLX.minimal, hLX.minimal', hLX.not_null, hLX.not_null'⟩
  have hh' : h⁻¹ = Y.elt ∨ h⁻¹ = Y.elt⁻¹ := by
    rcases hh with rfl | rfl
    exacts [.inr rfl, .inl (inv_inv _)]
  ext m
  have hZ : ((L.elt ^ m • X).range ∩ L.range).Nonempty := by
    obtain ⟨z, hzL, hzX⟩ := hXL
    exact ⟨L.elt ^ m • z, by rw [Line.smul_range]; exact smul_mem_smul_set hzX,
      by rw [← L.zpow_smul_range m]; exact smul_mem_smul_set hzL⟩
  rw [Set.mem_ofPred_eq, ← Line.smul_range,
    meets_iff_separated hp hps (Z := L.elt ^ m • X)
      ⟨hXY.transverse, hXY.minimal, hXY.minimal', hXY.not_null, hXY.not_null'⟩
      ⟨hLX.symm.transverse, hLX.symm.minimal, hLX.symm.minimal', hLX.symm.not_null,
        hLX.symm.not_null'⟩ hZ hh,
    Line.smul_range, hpos hh m, hpos hh' m, Finset.coe_Ioc, Set.mem_Ioc, min_lt_iff, le_max_iff]
  omega

/-- Only finitely many translates of `X` meet `Y`. -/
theorem finite_meets (hLX : InPosition L X) (hLY : InPosition L Y) (hXY : InPosition X Y)
    (hXL : (L.range ∩ X.range).Nonempty) (hYL : (L.range ∩ Y.range).Nonempty) :
    {m : ℤ | (L.elt ^ m • X.range ∩ Y.range).Nonempty}.Finite := by
  rw [meets_eq_Ioc hp hps hLX hLY hXY hXL hYL (.inl rfl)]
  exact Finset.finite_toSet _

/-- **The count.**  The translates of `X` meeting `Y` are counted by the twist. -/
theorem ncard_meets_eq_natAbs_lineTwist (hLX : InPosition L X) (hLY : InPosition L Y)
    (hXY : InPosition X Y) (hXL : (L.range ∩ X.range).Nonempty)
    (hYL : (L.range ∩ Y.range).Nonempty) (hh : h = Y.elt ∨ h = Y.elt⁻¹) :
    {m : ℤ | (L.elt ^ m • X.range ∩ Y.range).Nonempty}.ncard =
      (lineTwist L.elt X.range h).natAbs := by
  rw [meets_eq_Ioc hp hps hLX hLY hXY hXL hYL hh, Set.ncard_coe_finset, Int.card_Ioc, lineTwist]
  omega

/-- Beyond the next translate of `L` the line `Y` is met by one translate of `X` at most. -/
private theorem subsingleton_meets_beyond (hLX : InPosition L X) (hLY : InPosition L Y)
    (hXL : (L.range ∩ X.range).Nonempty) {t₀ : ℝ} (ht₀ : Y.lift t₀ ∈ L.range) {e : ℤ}
    (he : e = 1 ∨ e = -1) :
    {m : ℤ | ∃ t : ℝ, 1 ≤ e * (t - t₀) ∧ Y.lift t ∈ L.elt ^ m • X.range}.Subsingleton := by
  obtain ⟨o⟩ := M.nonempty_orientation
  set D := Y.elt ^ e • L with hD
  have hbeside : IsBeside L D := (hLY.endsBeyond hp hps ⟨_, ht₀, mem_range_self t₀⟩
    (h := Y.elt ^ e) (by rcases he with rfl | rfl <;> simp)).beside
  have hDY : InPosition D Y :=
    ⟨hLY.transverse, hLY.minimal, hLY.minimal', hLY.not_null, hLY.not_null'⟩
  obtain ⟨τ, a, hτ, hLa, -, -⟩ := hbeside.exists_side hp
  have ht₁ : Y.lift (t₀ + e) ∈ D.range := by
    rw [hD, Line.smul_range, Y.lift_add_int]
    exact smul_mem_smul_set ht₀
  obtain ⟨c, hc, hc', -, -⟩ := hDY.exists_eventually o hp hps hτ ht₁
  refine (hbeside.subsingleton_meets hp hps hLX hXL
    ⟨hLX.transverse, hLX.minimal, hLX.minimal', hLX.not_null, hLX.not_null'⟩).anti ?_
  rintro m ⟨t, het, htm⟩
  rw [Set.mem_ofPred_eq]
  by_contra hne
  have hdis : Disjoint (L.elt ^ m • X.range) D.range :=
    (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne)).symm
  obtain ⟨z, hzL, hzX⟩ := hXL
  have hside : τ (Y.lift t) = a := by
    rw [hτ.const (by rw [← Line.smul_range]; exact isPreconnected_range (Line.lift _).continuous)
      hdis htm (smul_mem_smul_set hzX)]
    exact hLa _ (by rw [← L.zpow_smul_range m]; exact smul_mem_smul_set hzL)
  have hne' : t ≠ t₀ + e := fun h' => disjoint_left.1 hdis htm (h' ▸ ht₁)
  have h0 := hLa _ ht₀
  rcases he with rfl | rfl <;> push_cast at het hne' ⊢
  · have ht : t₀ + 1 < t := lt_of_le_of_ne (by linarith) (Ne.symm hne')
    rw [(hc' t₀ (by push_cast; linarith)).2] at h0
    rw [(hc t (by push_cast; linarith)).2, ← h0] at hside
    simp at hside
  · have ht : t < t₀ + -1 := lt_of_le_of_ne (by linarith) hne'
    rw [(hc t₀ (by push_cast; linarith)).2] at h0
    rw [(hc' t (by push_cast; linarith)).2, ← h0] at hside
    simp at hside

/-- In one period `Y` is met by at most as many translates as the curves meet. -/
private theorem ncard_meets_period_le (hLX : InPosition L X) (hXY : InPosition X Y)
    (hXL : (L.range ∩ X.range).Nonempty) (s : ℝ) :
    {m : ℤ | ∃ t ∈ Ico s (s + 1), Y.lift t ∈ L.elt ^ m • X.range}.ncard ≤
      (X.curve.range ∩ Y.curve.range).ncard := by
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨_, ⟨s₀, rfl⟩, hzX⟩ := hXL
  classical
  choose f hf hfm using fun (m : ℤ)
    (hm : m ∈ {m : ℤ | ∃ t ∈ Ico s (s + 1), Y.lift t ∈ L.elt ^ m • X.range}) => hm
  refine ncard_le_ncard_of_injOn (fun m => if hm : m ∈ {m : ℤ | ∃ t ∈ Ico s (s + 1),
      Y.lift t ∈ L.elt ^ m • X.range} then Y.curve (f m hm) else Y.curve 0) (fun m hm => ?_)
    (fun m hm k hk heq => ?_) (finite_inter_range o hXY.transverse)
  · rw [dif_pos hm]
    refine ⟨?_, mem_range_self _⟩
    obtain ⟨_, ⟨r, rfl⟩, he⟩ := hfm m hm
    exact ⟨r, by rw [← X.proj, ← Y.proj, ← he]; exact ((L.elt ^ m).2 _).symm⟩
  · simp only [dif_pos hm, dif_pos hk] at heq
    obtain ⟨n, hn⟩ := Y.curve.injective_mod _ _ heq
    have h1 := hf m hm
    have h2 := hf k hk
    have hn0 : n = 0 := by
      have h3 : (-1 : ℝ) < n := by linarith [h1.2, h2.1]
      have h4 : (n : ℝ) < 1 := by linarith [h1.1, h2.2]
      have h3' : (-1 : ℤ) < n := by exact_mod_cast h3
      have h4' : n < 1 := by exact_mod_cast h4
      omega
    have hfeq : f k hk = f m hm := by rw [hn, hn0]; simp
    have hr := Line.range_eq_of_mem hp (L := L.elt ^ k • X) (L' := L.elt ^ m • X) rfl
      (by rw [Line.smul_range]; exact hfeq ▸ hfm k hk)
      (by rw [Line.smul_range]; exact hfm m hm)
    rw [Line.smul_range, Line.smul_range] at hr
    by_contra hne
    refine hLX.symm.zpow_notMem o hp hps (t := s₀) hzX (m - k) (sub_ne_zero.2 hne) ?_
    have hmem : L.elt ^ m • X.lift 0 ∈ L.elt ^ k • X.range :=
      hr ▸ smul_mem_smul_set (mem_range_self 0)
    rw [mem_smul_set_iff_inv_smul_mem, smul_smul, ← zpow_neg, ← zpow_add,
      neg_add_eq_sub] at hmem
    exact hmem

/-- **The bound.**  The twist is at most twice the intersections of the curves, and two. -/
theorem natAbs_lineTwist_le (hLX : InPosition L X) (hLY : InPosition L Y) (hXY : InPosition X Y)
    (hXL : (L.range ∩ X.range).Nonempty) (hYL : (L.range ∩ Y.range).Nonempty)
    (hh : h = Y.elt ∨ h = Y.elt⁻¹) :
    (lineTwist L.elt X.range h).natAbs ≤ 2 * (X.curve.range ∩ Y.curve.range).ncard + 2 := by
  obtain ⟨_, ht₀, t₀, rfl⟩ := id hYL
  set S := {m : ℤ | (L.elt ^ m • X.range ∩ Y.range).Nonempty}
  let P : ℝ → Set ℤ := fun s => {m | ∃ t ∈ Ico s (s + 1), Y.lift t ∈ L.elt ^ m • X.range}
  let B : ℤ → Set ℤ := fun e =>
    {m | ∃ t : ℝ, 1 ≤ e * (t - t₀) ∧ Y.lift t ∈ L.elt ^ m • X.range}
  have hsub : S ⊆ (P (t₀ - 1) ∪ P t₀) ∪ (B 1 ∪ B (-1)) := by
    rintro m ⟨_, hm, t, rfl⟩
    rcases lt_or_ge t (t₀ - 1) with h1 | h1
    · exact .inr (.inr ⟨t, by push_cast; linarith, hm⟩)
    rcases lt_or_ge t t₀ with h2 | h2
    · exact .inl (.inl ⟨t, ⟨h1, by linarith⟩, hm⟩)
    rcases lt_or_ge t (t₀ + 1) with h3 | h3
    · exact .inl (.inr ⟨t, ⟨h2, h3⟩, hm⟩)
    · exact .inr (.inl ⟨t, by push_cast; linarith, hm⟩)
  have hmeet : ∀ {m : ℤ} {t : ℝ}, Y.lift t ∈ L.elt ^ m • X.range → m ∈ S :=
    fun {m t} hm => ⟨_, hm, mem_range_self t⟩
  have hfin : ((P (t₀ - 1) ∪ P t₀) ∪ (B 1 ∪ B (-1))).Finite := by
    refine (finite_meets hp hps hLX hLY hXY hXL hYL).subset ?_
    rintro m ((⟨t, -, hm⟩ | ⟨t, -, hm⟩) | (⟨t, -, hm⟩ | ⟨t, -, hm⟩)) <;> exact hmeet hm
  have hB : ∀ e : ℤ, (e = 1 ∨ e = -1) → (B e).ncard ≤ 1 := fun e he =>
    (ncard_le_one ((finite_meets hp hps hLX hLY hXY hXL hYL).subset
      (show B e ⊆ S from fun m ⟨_, _, hm⟩ => hmeet hm))).2 fun a ha b hb =>
        subsingleton_meets_beyond hp hps hLX hLY hXL ht₀ he ha hb
  have h₁ : (P (t₀ - 1)).ncard ≤ _ := ncard_meets_period_le hp hps hLX hXY hXL (t₀ - 1)
  have h₂ : (P t₀).ncard ≤ _ := ncard_meets_period_le hp hps hLX hXY hXL t₀
  have h₃ := ncard_union_le (P (t₀ - 1) ∪ P t₀) (B 1 ∪ B (-1))
  have h₄ := ncard_union_le (P (t₀ - 1)) (P t₀)
  have h₅ := ncard_union_le (B 1) (B (-1))
  rw [← ncard_meets_eq_natAbs_lineTwist hp hps hLX hLY hXY hXL hYL hh]
  refine (ncard_le_ncard hsub hfin).trans ?_
  have := hB 1 (.inl rfl)
  have := hB (-1) (.inr rfl)
  omega

end NormalSurfaces.Conjugacy

end
