/-
Periodic paths in a covering cut into discs cross the boundaries as often as they are long.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.SurgeryClass
import Canon.Surface.ConjugacyProblem.Proofs.Lengths.Cells
import Canon.Surface.ConjugacyProblem.Proofs.Model.Classes

/-!
# Tiles

Let closed discs with open interiors cover a space, and let the deck group of a simply connected
covering be named by the surface group of genus `2`.  Only finitely many elements move a tile to
a tile which meets it.  A periodic path stays in one tile between two meetings with the boundary
circles, so up to conjugation the element which moves it by a period has length at most a
constant times the meetings in a period.

## Main results

* `NormalSurfaces.Conjugacy.exists_tile_of_disjoint`: a path stays in one tile between meetings.
* `NormalSurfaces.Conjugacy.exists_length_le_crossings`: the bound.
-/

noncomputable section

open Set Function Filter Topology Metric Canon
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

variable {X E : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → X}

/-- Two compact sets over closed discs are matched by finitely many deck transformations. -/
theorem finite_matching {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [CompactSpace A]
    [CompactSpace B] [T2Space E] (hp : IsCoveringMap p) (L : C(A, E)) (L' : C(B, E)) :
    {g : deckTransformations p | ∃ a b, g • L a = L' b}.Finite := by
  set C : Set (A × B) := {w | p (L w.1) = p (L' w.2)} with hC
  choose! g hg using fun w (hw : w ∈ C) => exists_deckTransformation_apply_eq hp
    (show p (L' w.2) = p (L w.1) from hw.symm)
  have hloc : ∀ w ∈ C, ∀ᶠ w' in 𝓝[C] w, g w' = g w := by
    intro w hw
    obtain ⟨φ, hφ, hpφ⟩ := hp.isLocalHomeomorph (L' w.2)
    have h₁ : ∀ᶠ w' in 𝓝 w, L' w'.2 ∈ φ.source :=
      (L'.continuous.comp continuous_snd).continuousAt.eventually_mem (φ.open_source.mem_nhds hφ)
    have h₂ : ∀ᶠ w' in 𝓝 w, g w • L w'.1 ∈ φ.source :=
      ((g w).1.continuous.comp (L.continuous.comp continuous_fst)).continuousAt.eventually_mem
        (φ.open_source.mem_nhds (show g w • L w.1 ∈ φ.source from (hg w hw).symm ▸ hφ))
    filter_upwards [nhdsWithin_le_nhds h₁, nhdsWithin_le_nhds h₂, self_mem_nhdsWithin]
      with w' h₁ h₂ hw'
    refine eq_of_smul_eq_smul hp (e := L w'.1) ((hg w' hw').trans (φ.injOn h₁ h₂ ?_))
    rw [← hpφ]
    exact hw'.symm.trans ((g w).2 (L w'.1)).symm
  have hCc : IsCompact C := (isClosed_eq (hp.continuous.comp (L.continuous.comp continuous_fst))
    (hp.continuous.comp (L'.continuous.comp continuous_snd)) |>.isCompact)
  choose! U hU hUg using fun w (hw : w ∈ C) => eventually_iff_exists_mem.1 (hloc w hw)
  obtain ⟨t, htC, ht⟩ := hCc.elim_nhdsWithin_subcover U hU
  refine (t.finite_toSet.image g).subset ?_
  rintro h ⟨a, b, hab⟩
  have hw : (a, b) ∈ C := show p (L a) = p (L' b) by rw [← hab]; exact ((h.2 _)).symm
  obtain ⟨w, hwt, hwU⟩ := mem_iUnion₂.1 (ht hw)
  exact ⟨w, hwt, eq_of_smul_eq_smul hp (e := L a)
    (((hUg w (htC w hwt)) _ hwU ▸ hg _ hw).trans hab.symm)⟩

variable {κ : Type} [Finite κ] {Φ : κ → ℂ → X}

omit [T2Space X] [Finite κ] in
/-- The tiles cover: every point is on a translate of one of the chosen lifts of the discs. -/
theorem exists_smul_lift_eq (hcov : ∀ x, ∃ k, x ∈ Φ k '' closedBall 0 1) (hp : IsCoveringMap p)
    {L : κ → C(closedBall (0 : ℂ) 1, E)} (hLp : ∀ k w, p (L k w) = Φ k w) (u : E) :
    ∃ (g : deckTransformations p) (k : κ) (w : closedBall (0 : ℂ) 1), g • L k w = u := by
  obtain ⟨k, w, hw, hwu⟩ := hcov (p u)
  obtain ⟨g, hg⟩ := exists_deckTransformation_apply_eq hp
    (show p u = p (L k ⟨w, hw⟩) by rw [hLp]; exact hwu.symm)
  exact ⟨g, k, ⟨w, hw⟩, hg⟩

omit [Finite κ] in
/-- **Between meetings.**  A path which avoids the boundary circles on a connected set of times
stays inside one tile there. -/
theorem exists_tile_of_disjoint (hc : ∀ k, ContinuousOn (Φ k) (closedBall 0 1))
    (hi : ∀ k, InjOn (Φ k) (closedBall 0 1)) (hU : ∀ k, IsOpen (Φ k '' ball 0 1))
    (hcov : ∀ x, ∃ k, x ∈ Φ k '' closedBall 0 1) (hp : IsCoveringMap p)
    {L : κ → C(closedBall (0 : ℂ) 1, E)} (hLp : ∀ k w, p (L k w) = Φ k w) (γ : C(ℝ, E))
    {s : Set ℝ} (hs : IsPreconnected s)
    (hsT : Disjoint s ((fun t => p (γ t)) ⁻¹' ⋃ k, Φ k '' sphere 0 1)) {t : ℝ} (ht : t ∈ s) :
    ∃ (g : deckTransformations p) (k : κ), ∀ t' ∈ s,
      ∃ w : closedBall (0 : ℂ) 1, (w : ℂ) ∈ ball 0 1 ∧ g • L k w = γ t' := by
  have : T2Space E := Canon.t2Space_of_isCoveringMap hp
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  obtain ⟨g, k, w, hw⟩ := exists_smul_lift_eq hcov hp hLp (γ t)
  have hball : ∀ {t'} {v : closedBall (0 : ℂ) 1}, t' ∈ s → g • L k v = γ t' →
      (v : ℂ) ∈ ball 0 1 := fun {t' v} ht' hv =>
    mem_ball.2 <| (mem_closedBall.1 v.2).lt_of_ne fun hd => disjoint_left.1 hsT ht' <|
      mem_iUnion.2 ⟨k, v, hd, by
        show Φ k v = p (γ t')
        rw [← hv, show p (g • L k v) = p (L k v) from g.2 _, hLp]⟩
  let O : Set E := (g • ·) '' (L k '' {v | (v : ℂ) ∈ ball 0 1})
  have hO : IsOpen O :=
    g.1.isOpenMap _ (isOpen_image_lift_ball (hc k) (hi k) (hU k) hp (L k) (hLp k))
  have hC : IsClosed (range fun v => g • L k v) :=
    (isCompact_range (g.1.continuous.comp (L k).continuous)).isClosed
  refine ⟨g, k, fun t' ht' => ?_⟩
  have hsub : γ '' s ⊆ O := by
    refine (hs.image _ γ.continuous.continuousOn).subset_left_of_subset_union hO hC.isOpen_compl
      (disjoint_compl_right.mono_left ?_) ?_ ⟨γ t, ⟨t, ht, rfl⟩, _, ⟨w, hball ht hw, rfl⟩, hw⟩
    · rintro _ ⟨_, ⟨v, -, rfl⟩, rfl⟩
      exact ⟨v, rfl⟩
    · rintro _ ⟨t'', ht'', rfl⟩
      by_cases h : γ t'' ∈ range fun v => g • L k v
      · obtain ⟨v, hv⟩ := h
        exact .inl ⟨_, ⟨v, hball ht'' hv, rfl⟩, hv⟩
      · exact .inr h
  obtain ⟨_, ⟨v, hv, rfl⟩, hv'⟩ := hsub ⟨t', ht', rfl⟩
  exact ⟨v, hv, hv'⟩

omit [Finite κ] in
/-- **Chains of tiles.**  A path which meets the boundary circles at most `N` times inside an
interval joins tiles at most `N + 2` steps apart. -/
theorem hasLengthLE_of_chain (hc : ∀ k, ContinuousOn (Φ k) (closedBall 0 1))
    (hi : ∀ k, InjOn (Φ k) (closedBall 0 1)) (hU : ∀ k, IsOpen (Φ k '' ball 0 1))
    (hcov : ∀ x, ∃ k, x ∈ Φ k '' closedBall 0 1) (hp : IsCoveringMap p)
    (ψ : SurfaceGroup 2 ≃* deckTransformations p)
    {L : κ → C(closedBall (0 : ℂ) 1, E)} (hLp : ∀ k w, p (L k w) = Φ k w) {K : ℕ}
    (hK : ∀ (g g' : deckTransformations p) (k l : κ) a b, g • L k a = g' • L l b →
      HasLengthLE (ψ.symm (g⁻¹ * g')) K) (γ : C(ℝ, E)) (N : ℕ) {a b : ℝ} (hab : a < b)
    (hf : (Ioo a b ∩ (fun t => p (γ t)) ⁻¹' ⋃ k, Φ k '' sphere 0 1).Finite)
    (hN : (Ioo a b ∩ (fun t => p (γ t)) ⁻¹' ⋃ k, Φ k '' sphere 0 1).ncard ≤ N)
    {g g' : deckTransformations p} {k l : κ} (ha : ∃ u, g • L k u = γ a)
    (hb : ∃ u, g' • L l u = γ b) :
    HasLengthLE (ψ.symm (g⁻¹ * g')) (K * (N + 2)) := by
  have : T2Space E := Canon.t2Space_of_isCoveringMap hp
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  set T : Set ℝ := (fun t => p (γ t)) ⁻¹' ⋃ k, Φ k '' sphere 0 1
  induction N using Nat.strong_induction_on generalizing a g k with
  | _ N ih =>
    obtain ⟨c, hac, hcb, hfree, hcT⟩ : ∃ c, a < c ∧ c ≤ b ∧ Disjoint (Ioo a c) T ∧
        (c = b ∨ c ∈ T) := by
      rcases eq_empty_or_nonempty (Ioo a b ∩ T) with he | hne'
      · exact ⟨b, hab, le_rfl, disjoint_iff_inter_eq_empty.2 he, .inl rfl⟩
      · obtain ⟨c, hc, hmin⟩ := hf.exists_minimalFor id _ hne'
        refine ⟨c, hc.1.1, hc.1.2.le, disjoint_left.2 fun t ht htT => ?_, .inr hc.2⟩
        have hle : c ≤ t := hmin ⟨⟨ht.1, ht.2.trans hc.1.2⟩, htT⟩ ht.2.le
        linarith [ht.2]
    obtain ⟨h, j, hh⟩ := exists_tile_of_disjoint hc hi hU hcov hp hLp γ isPreconnected_Ioo hfree
      (show (a + c) / 2 ∈ Ioo a c from ⟨by linarith, by linarith⟩)
    have hcl : γ '' closure (Ioo a c) ⊆ range fun w => h • L j w := by
      refine (image_closure_subset_closure_image γ.continuous).trans (closure_minimal ?_
        (isCompact_range (h.1.continuous.comp (L j).continuous)).isClosed)
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨w, -, hw⟩ := hh t ht
      exact ⟨w, hw⟩
    rw [closure_Ioo hac.ne] at hcl
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv : h • L j v = γ a⟩ := hcl ⟨a, left_mem_Icc.2 hac.le, rfl⟩
    obtain ⟨w, hw : h • L j w = γ c⟩ := hcl ⟨c, right_mem_Icc.2 hac.le, rfl⟩
    have hmul : ∀ {L₁ L₂ : ℕ}, HasLengthLE (ψ.symm (g⁻¹ * h)) L₁ →
        HasLengthLE (ψ.symm (h⁻¹ * g')) L₂ → HasLengthLE (ψ.symm (g⁻¹ * g')) (L₁ + L₂) :=
      fun h₁ h₂ => by
        have := h₁.mul h₂
        rwa [← map_mul, mul_assoc, mul_inv_cancel_left] at this
    have hfirst := hK g h k j u v (hu.trans hv.symm)
    rcases eq_or_lt_of_le hcb with rfl | hlt
    · obtain ⟨z, hz⟩ := hb
      exact (hmul hfirst (hK h g' j l w z (hw.trans hz.symm))).mono (by nlinarith)
    · have hsub : Ioo c b ∩ T ⊂ Ioo a b ∩ T :=
        ⟨inter_subset_inter_left _ (Ioo_subset_Ioo_left hac.le),
          fun h => lt_irrefl c (h ⟨⟨hac, hlt⟩, hcT.resolve_left hlt.ne⟩).1.1⟩
      have hcard : (Ioo c b ∩ T).ncard < (Ioo a b ∩ T).ncard := ncard_lt_ncard hsub hf
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      refine (hmul hfirst (ih M (by omega) hlt ⟨w, hw⟩ (hf.subset hsub.1) (by omega))).mono ?_
      exact (by ring : K + K * (M + 2) = K * (M + 1 + 2)).le

/-- Some number bounds the steps between meeting tiles. -/
theorem exists_step_bound (hp : IsCoveringMap p) (ψ : SurfaceGroup 2 ≃* deckTransformations p)
    (L : κ → C(closedBall (0 : ℂ) 1, E)) :
    ∃ K : ℕ, ∀ (g g' : deckTransformations p) (k l : κ) a b, g • L k a = g' • L l b →
      HasLengthLE (ψ.symm (g⁻¹ * g')) K := by
  have : T2Space E := Canon.t2Space_of_isCoveringMap hp
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hA : (⋃ k, ⋃ l, {g : deckTransformations p | ∃ a b, g • L k a = L l b}).Finite :=
    finite_iUnion fun k => finite_iUnion fun l => finite_matching hp (L k) (L l)
  choose n hn using fun g => exists_hasLengthLE (ψ.symm g)
  obtain ⟨K, hK⟩ := (hA.image n).bddAbove
  refine ⟨K, fun g g' k l a b hab => (hn _).mono (hK ⟨_, ?_, rfl⟩)⟩
  exact mem_iUnion.2
    ⟨l, mem_iUnion.2 ⟨k, b, a, by rw [mul_smul, inv_smul_eq_iff]; exact hab.symm⟩⟩

/-- **Lengths against meetings with the boundary circles.** -/
theorem exists_length_le_crossings (hc : ∀ k, ContinuousOn (Φ k) (closedBall 0 1))
    (hi : ∀ k, InjOn (Φ k) (closedBall 0 1)) (hU : ∀ k, IsOpen (Φ k '' ball 0 1))
    (hcov : ∀ x, ∃ k, x ∈ Φ k '' closedBall 0 1) (hp : IsCoveringMap p) (hps : Surjective p)
    (ψ : SurfaceGroup 2 ≃* deckTransformations p) :
    ∃ K : ℕ, ∀ (γ : C(ℝ, E)) (x : SurfaceGroup 2), x ≠ 1 → (∀ t, γ (t + 1) = ψ x • γ t) →
      (Ico (0 : ℝ) 1 ∩ (fun t => p (γ t)) ⁻¹' ⋃ k, Φ k '' sphere 0 1).Finite →
      (Ico (0 : ℝ) 1 ∩ (fun t => p (γ t)) ⁻¹' ⋃ k, Φ k '' sphere 0 1).Nonempty ∧
      ∃ z, HasLengthLE (z * x * z⁻¹)
        (K * ((Ico (0 : ℝ) 1 ∩ (fun t => p (γ t)) ⁻¹' ⋃ k, Φ k '' sphere 0 1).ncard + 2)) := by
  have : SimplyConnectedSpace (closedBall (0 : ℂ) 1) :=
    have := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    inferInstance
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let f : ∀ k, C(closedBall (0 : ℂ) 1, X) := fun k =>
    ⟨(closedBall (0 : ℂ) 1).domRestrict (Φ k), (hc k).domRestrict⟩
  let o : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  choose y hy using fun k => hps (f k o)
  choose L hL using fun k => (hp.existsUnique_continuousMap_lifts (f k) o (y k) (hy k)).exists
  have hLp : ∀ k w, p (L k w) = Φ k w := fun k => congrFun (hL k).2
  obtain ⟨K, hK⟩ := exists_step_bound hp ψ L
  refine ⟨K, fun γ x hx hγ hfin => ?_⟩
  set T : Set ℝ := (fun t => p (γ t)) ⁻¹' ⋃ k, Φ k '' sphere 0 1 with hT
  have hper : ∀ t, t + 1 ∈ T ↔ t ∈ T := fun t => by
    simp only [hT, mem_preimage, hγ, show p (ψ x • γ t) = p (γ t) from (ψ x).2 _]
  have hne : (Ico (0 : ℝ) 1 ∩ T).Nonempty := by
    by_contra hempty
    have hall : Disjoint univ T := disjoint_left.2 fun t _ ht => hempty ⟨Int.fract t,
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, by
        have hp1 : Periodic (fun t => t ∈ T) 1 := fun t => propext (hper t)
        rw [Int.fract, show t - (⌊t⌋ : ℝ) = t - ⌊t⌋ * 1 by ring]
        exact (Eq.mpr (hp1.sub_int_mul_eq _) ht)⟩
    obtain ⟨g, k, h⟩ := exists_tile_of_disjoint hc hi hU hcov hp hLp γ isPreconnected_univ hall
      (mem_univ (0 : ℝ))
    obtain ⟨a, -, ha⟩ := h 0 (mem_univ _)
    obtain ⟨b, -, hb⟩ := h 1 (mem_univ _)
    have hab : p (L k a) = p (L k b) := by
      rw [← show p (g • L k a) = p (L k a) from g.2 _, ← show p (g • L k b) = p (L k b) from g.2 _,
        ha, hb, show (1 : ℝ) = 0 + 1 by ring, hγ, show p (ψ x • γ 0) = p (γ 0) from (ψ x).2 _]
    rw [hLp, hLp] at hab
    rw [← Subtype.ext (hi k a.2 b.2 hab), ha, show (1 : ℝ) = 0 + 1 by ring, hγ] at hb
    refine hx (ψ.injective ?_)
    rw [map_one]
    exact eq_of_smul_eq_smul hp (e := γ 0) (hb.symm.trans (one_smul _ _).symm)
  refine ⟨hne, ?_⟩
  obtain ⟨t₀, ht₀, ht₀T⟩ := hne
  obtain ⟨g, k, w, hw⟩ := exists_smul_lift_eq hcov hp hLp (γ t₀)
  have hcard : (Ioo t₀ (t₀ + 1) ∩ T).Finite ∧
      (Ioo t₀ (t₀ + 1) ∩ T).ncard ≤ (Ico (0 : ℝ) 1 ∩ T).ncard := by
    have hmap : MapsTo (fun t => if t < 1 then t else t - 1) (Ioo t₀ (t₀ + 1) ∩ T)
        (Ico (0 : ℝ) 1 ∩ T) := by
      rintro t ⟨⟨h1, h2⟩, htT⟩
      simp only
      split_ifs with h
      · exact ⟨⟨by linarith [ht₀.1], h⟩, htT⟩
      · exact ⟨⟨by linarith, by linarith [ht₀.2]⟩, (hper _).1 (by rwa [sub_add_cancel])⟩
    have hinj : InjOn (fun t => if t < 1 then t else t - 1) (Ioo t₀ (t₀ + 1) ∩ T) := by
      rintro t ⟨⟨h1, h2⟩, -⟩ t' ⟨⟨h1', h2'⟩, -⟩ e
      simp only at e
      split_ifs at e <;> linarith
    exact ⟨Set.Finite.of_injOn hmap hinj hfin, ncard_le_ncard_of_injOn _ hmap hinj hfin⟩
  have hend : ∃ u, (ψ x * g) • L k u = γ (t₀ + 1) := ⟨w, by rw [mul_smul, hw, hγ]⟩
  refine ⟨ψ.symm g⁻¹, ?_⟩
  have := hasLengthLE_of_chain hc hi hU hcov hp ψ hLp hK γ _ (lt_add_one t₀) hcard.1 hcard.2
    (g := g) (k := k) ⟨w, hw⟩ hend
  rwa [map_mul, map_mul, MulEquiv.symm_apply_apply, ← mul_assoc,
    show ψ.symm g = (ψ.symm g⁻¹)⁻¹ by rw [map_inv, inv_inv]] at this

end NormalSurfaces.Conjugacy

end
