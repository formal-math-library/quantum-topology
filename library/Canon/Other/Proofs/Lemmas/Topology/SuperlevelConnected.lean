import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Connected parts above a level

A connected open set `A` keeps a connected part above every level `c` of a function, if `A` is
connected near each point of its closure, if near each point on a lower level what is above lies
in one component and reaches the level, and if paths may be pushed into compact sets.

## Main statements

* `Canon.isPreconnected_inter_superlevel`.
* `Canon.exists_nhds_component_of_push`: translations of a set into itself join the points near
  a given one.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology

namespace Canon

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If segments from the points of `W` near `z` in the direction `e` stay in `W` and end in a
ball in `W`, the points of `W` near `z` lie in one component. -/
lemma exists_nhds_component_of_push {W : Set F} {z e : F} {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ)
    (hball : ball (z + δ • e) r ⊆ W)
    (hseg : ∀ q ∈ W ∩ ball z r, ∀ s ∈ Icc 0 δ, q + s • e ∈ W) :
    ∃ N ∈ 𝓝 z, ∀ a ∈ W ∩ N, ∀ b ∈ W ∩ N, b ∈ connectedComponentIn W a := by
  refine ⟨ball z r, ball_mem_nhds z hr, fun a ha b hb => ?_⟩
  have key : ∀ q ∈ W ∩ ball z r, z + δ • e ∈ connectedComponentIn W q := by
    intro q hq
    have hp : IsPreconnected ((fun s : ℝ => q + s • e) '' Icc 0 δ ∪ ball (z + δ • e) r) := by
      refine (isPreconnected_Icc.image _ (by fun_prop)).union (q + δ • e)
        ⟨δ, right_mem_Icc.2 hδ, rfl⟩ ?_ (convex_ball _ _).isPreconnected
      simpa [mem_ball, dist_eq_norm] using hq.2
    refine hp.subset_connectedComponentIn ?_ (union_subset ?_ hball) (Or.inr (mem_ball_self hr))
    · exact Or.inl ⟨0, left_mem_Icc.2 hδ, by simp⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact hseg q hq s hs
  rw [connectedComponentIn_eq (key a ha), ← connectedComponentIn_eq (key b hb)]
  exact mem_connectedComponentIn hb.1

omit [NormedSpace ℝ F] in
/-- A component of an open set contains the part of the set in its closure. -/
private lemma mem_component_of_mem_closure [LocallyConnectedSpace F] {U : Set F} (hU : IsOpen U)
    {p x : F} (hx : x ∈ U) (hxp : x ∈ closure (connectedComponentIn U p)) :
    x ∈ connectedComponentIn U p := by
  obtain ⟨a, ha, ha'⟩ :=
    mem_closure_iff.1 hxp _ hU.connectedComponentIn (mem_connectedComponentIn hx)
  rw [connectedComponentIn_eq ha', ← connectedComponentIn_eq ha]
  exact mem_connectedComponentIn hx

/-- The part above `c` of a connected open set is connected, if the set is connected near its
closure, if near each point on a level up to `c` the part above that level lies in one component
and comes back to the level, and if paths are pushed into compact sets keeping above. -/
theorem isPreconnected_inter_superlevel {A : Set F} (hA : IsOpen A) (hAc : IsPreconnected A)
    {g : F → ℝ} (hg : Continuous g) {c : ℝ}
    (hloc : ∀ z ∈ closure A, ∀ U ∈ 𝓝 z, IsOpen U → ∃ N ∈ 𝓝 z,
      ∀ a ∈ A ∩ U ∩ N, ∀ b ∈ A ∩ U ∩ N, b ∈ connectedComponentIn (A ∩ U) a)
    (hlevel : ∀ t ≤ c, ∀ z ∈ closure A, g z = t → z ∈ closure (A ∩ {x | t < g x}) → ∃ N ∈ 𝓝 z,
      (∀ a ∈ A ∩ {x | t < g x} ∩ N, ∀ b ∈ A ∩ {x | t < g x} ∩ N,
        b ∈ connectedComponentIn (A ∩ {x | t < g x}) a) ∧
      ∀ w ∈ N ∩ closure A, t ≤ g w → w ∈ closure (A ∩ {x | t < g x}))
    (hret : ∀ p ∈ A, ∀ q ∈ A, c < g p → c < g q → ∃ (L : Set F) (ρ : F → F), IsCompact L ∧
      Continuous ρ ∧ ρ p = p ∧ ρ q = q ∧ ∀ x ∈ A, ρ x ∈ A ∩ L ∧ min (g x) (c + 1) ≤ g (ρ x)) :
    IsPreconnected (A ∩ {x | c < g x}) := by
  have hgo : ∀ t, IsOpen {x | t < g x} := fun t => isOpen_lt continuous_const hg
  refine isPreconnected_of_forall_pair fun p hp q hq => ?_
  suffices hmain : q ∈ connectedComponentIn (A ∩ {x | c < g x}) p from
    ⟨_, connectedComponentIn_subset _ _, mem_connectedComponentIn hp, hmain,
      isPreconnected_connectedComponentIn⟩
  obtain ⟨L, ρ, hL, hρ, hρp, hρq, hρA⟩ := hret p hp.1 q hq.1 hp.2 hq.2
  set T : Set ℝ := {t | t ≤ c ∧ q ∈ connectedComponentIn (A ∩ {x | t < g x}) p}
  have hpU : ∀ t ≤ c, p ∈ A ∩ {x | t < g x} := fun t ht => ⟨hp.1, ht.trans_lt hp.2⟩
  have hpath : ∀ t ∈ T, ∃ γ : Path p q, ∀ i, γ i ∈ A ∩ {x | t < g x} := fun t ht => by
    obtain ⟨γ, hγ⟩ := (((hA.inter (hgo t)).connectedComponentIn).isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 (hpU t ht.1))).joinedIn _
      (mem_connectedComponentIn (hpU t ht.1)) _ ht.2
    exact ⟨γ, fun i => connectedComponentIn_subset _ _ (hγ i)⟩
  have hrange : ∀ (γ : Path p q) t, (∀ i, γ i ∈ A ∩ {x | t < g x}) →
      q ∈ connectedComponentIn (A ∩ {x | t < g x}) p := fun γ t h =>
    (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩
      (range_subset_iff.2 h) ⟨1, γ.target⟩
  have hne : T.Nonempty := by
    obtain ⟨γ, hγ⟩ := ((hA.isConnected_iff_isPathConnected).1 ⟨⟨p, hp.1⟩, hAc⟩).joinedIn _ hp.1 _
      hq.1
    obtain ⟨z, -, hz⟩ := (isCompact_range γ.continuous).exists_isMinOn (range_nonempty _)
      hg.continuousOn
    refine ⟨min c (g z - 1), min_le_left _ _, hrange γ _ fun i => ⟨hγ i, ?_⟩⟩
    have hzi : g z ≤ g (γ i) := hz (mem_range_self i)
    change min c (g z - 1) < g (γ i)
    linarith [min_le_right c (g z - 1)]
  have hup : ∀ t ∈ T, t < c → ∃ t' ∈ T, t < t' := fun t ht htc => by
    obtain ⟨γ, hγ⟩ := hpath t ht
    obtain ⟨z, ⟨i, rfl⟩, hz⟩ := (isCompact_range γ.continuous).exists_isMinOn (range_nonempty _)
      hg.continuousOn
    have hti : t < g (γ i) := (hγ i).2
    have h1 : t < min c (g (γ i)) := lt_min htc hti
    refine ⟨(t + min c (g (γ i))) / 2, ⟨by linarith [min_le_left c (g (γ i))],
      hrange γ _ fun j => ⟨(hγ j).1, ?_⟩⟩, by linarith⟩
    have hzj : g (γ i) ≤ g (γ j) := hz (mem_range_self j)
    change (t + min c (g (γ i))) / 2 < g (γ j)
    linarith [min_le_right c (g (γ i))]
  have hbdd : BddAbove T := ⟨c, fun t ht => ht.1⟩
  set t₀ := sSup T
  have ht₀c : t₀ ≤ c := csSup_le hne fun t ht => ht.1
  suffices ht₀ : t₀ ∈ T by
    rcases ht₀c.lt_or_eq with hlt | heq
    · obtain ⟨t', ht', hlt'⟩ := hup t₀ ht₀ hlt
      exact absurd (le_csSup hbdd ht') hlt'.not_ge
    · exact heq ▸ ht₀.2
  refine ⟨ht₀c, by_contra fun hqC => ?_⟩
  set U := A ∩ {x | t₀ < g x}
  set C := connectedComponentIn U p
  have hUo : IsOpen U := hA.inter (hgo t₀)
  set X : Set F := closure A ∩ {x | t₀ ≤ g x} ∩ L
  have hX : IsCompact X :=
    hL.inter_left (isClosed_closure.inter (isClosed_le continuous_const hg))
  -- the closure of the component is open in `X`
  have hopen : ∀ z ∈ X, z ∈ closure C → closure C ∪ Xᶜ ∈ 𝓝 z := by
    intro z hz hzC
    obtain ⟨N, hN, hpair, hback⟩ : ∃ N ∈ 𝓝 z, (∀ a ∈ U ∩ N, ∀ b ∈ U ∩ N,
        b ∈ connectedComponentIn U a) ∧ ∀ w ∈ N ∩ closure A, t₀ ≤ g w → w ∈ closure U := by
      rcases (show t₀ ≤ g z from hz.1.2).lt_or_eq with hlt | heq
      · obtain ⟨N, hN, hN'⟩ := hloc z hz.1.1 _ ((hgo t₀).mem_nhds hlt) (hgo t₀)
        exact ⟨N ∩ {x | t₀ < g x}, inter_mem hN ((hgo t₀).mem_nhds hlt),
          fun a ha b hb => hN' a ⟨ha.1, ha.2.1⟩ b ⟨hb.1, hb.2.1⟩,
          fun w hw _ => closure_mono
            (show {x | t₀ < g x} ∩ A ⊆ U from fun x hx => ⟨hx.2, hx.1⟩)
            ((hgo t₀).inter_closure ⟨hw.1.2, hw.2⟩)⟩
      · exact hlevel t₀ ht₀c z hz.1.1 heq.symm
          (closure_mono (connectedComponentIn_subset _ _) hzC)
    refine mem_of_superset (interior_mem_nhds.2 hN) fun w hw => ?_
    by_cases hwX : w ∈ X
    · refine Or.inl ?_
      have hwU : w ∈ closure (interior N ∩ U) := isOpen_interior.inter_closure
        ⟨hw, hback w ⟨interior_subset hw, hwX.1.1⟩ hwX.1.2⟩
      refine closure_mono ?_ hwU
      obtain ⟨a, haN, haC⟩ := mem_closure_iff_nhds.1 hzC N hN
      rintro b ⟨hbN, hbU⟩
      change b ∈ connectedComponentIn U p
      rw [connectedComponentIn_eq haC]
      exact hpair a ⟨connectedComponentIn_subset _ _ haC, haN⟩ b ⟨hbU, interior_subset hbN⟩
    · exact Or.inr hwX
  set W₂ := X \ interior (closure C ∪ Xᶜ)
  obtain ⟨O₁, O₂, hO₁, hO₂, hs₁, hs₂, hO⟩ := SeparatedNhds.of_isCompact_isCompact
    (hX.inter_right (isClosed_closure (s := C))) (hX.diff isOpen_interior : IsCompact W₂)
    (disjoint_left.2 fun z hz hz' => hz'.2 (mem_interior_iff_mem_nhds.2 (hopen z hz.1 hz.2)))
  have hcov : X ⊆ O₁ ∪ O₂ := fun z hz => by
    by_cases hzi : z ∈ interior (closure C ∪ Xᶜ)
    · exact Or.inl (hs₁ ⟨hz, (interior_subset hzi).resolve_right fun h => h hz⟩)
    · exact Or.inr (hs₂ ⟨hz, hzi⟩)
  -- a level just below, above which paths in `L` stay in the two open sets
  obtain ⟨t₁, ht₁, hbelow⟩ : ∃ t₁ < t₀, ∀ x ∈ closure A ∩ L, t₁ < g x → x ∈ O₁ ∪ O₂ := by
    obtain he | hne' := ((closure A ∩ L) \ (O₁ ∪ O₂)).eq_empty_or_nonempty
    · exact ⟨t₀ - 1, sub_one_lt t₀, fun x hx _ => sdiff_eq_empty.1 he hx⟩
    · obtain ⟨w, hw, hmax⟩ := ((hL.inter_left isClosed_closure).diff
        (hO₁.union hO₂)).exists_isMaxOn hne' hg.continuousOn
      refine ⟨g w, not_le.1 fun hle => hw.2 (hcov ⟨⟨hw.1.1, hle⟩, hw.1.2⟩), fun x hx hlt =>
        by_contra fun hxO => ?_⟩
      exact (hmax ⟨hx, hxO⟩ : g x ≤ g w).not_gt hlt
  obtain ⟨t', ht', hlt'⟩ := exists_lt_of_lt_csSup hne ht₁
  obtain ⟨γ, hγ⟩ := hpath t' ht'
  have hmem : ∀ i, ρ (γ i) ∈ O₁ ∪ O₂ := fun i => by
    obtain ⟨⟨hA', hL'⟩, hg'⟩ := hρA (γ i) (hγ i).1
    exact hbelow _ ⟨subset_closure hA', hL'⟩ (lt_of_lt_of_le
      (lt_min (hlt'.trans (hγ i).2) (by linarith)) hg')
  have hpC : p ∈ C := mem_connectedComponentIn (hpU t₀ ht₀c)
  have hpL : p ∈ L := hρp ▸ (hρA p hp.1).1.2
  have hqL : q ∈ L := hρq ▸ (hρA q hq.1).1.2
  have hpO : p ∈ O₁ :=
    hs₁ ⟨⟨⟨subset_closure hp.1, ht₀c.trans hp.2.le⟩, hpL⟩, subset_closure hpC⟩
  have hqO : q ∈ O₂ := hs₂ ⟨⟨⟨subset_closure hq.1, ht₀c.trans hq.2.le⟩, hqL⟩, fun hi => hqC
    (mem_component_of_mem_closure hUo ⟨hq.1, ht₀c.trans_lt hq.2⟩ ((interior_subset hi).resolve_right
      fun h => h ⟨⟨subset_closure hq.1, ht₀c.trans hq.2.le⟩, hqL⟩))⟩
  rcases (isPreconnected_range (hρ.comp γ.continuous)).subset_or_subset hO₁ hO₂ hO
    (range_subset_iff.2 hmem) with h | h
  · exact hO.notMem_of_mem_left (h ⟨1, by simp [hρq]⟩) hqO
  · exact hO.notMem_of_mem_right (h ⟨0, by simp [hρp]⟩) hpO

end Canon

end
