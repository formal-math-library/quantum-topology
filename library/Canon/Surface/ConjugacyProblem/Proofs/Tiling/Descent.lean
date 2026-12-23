/-
Descent from tile to tile to chosen sides of the walls.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.QuarterSupported
import Canon.Surface.ConjugacyProblem.Proofs.Tiling.Tiles

/-!
# Descent along tiles

Let a side be chosen for every wall over a necklace of five circles or more, such that no two
disjoint walls point away from each other.  A wall which misses a tile lies beyond a side of the
tile which it does not meet, so if the tile is on the wrong side of any wall it is so of one of
its own sides, and stepping across that one improves it.  When finitely many walls are wrong the
steps end at a tile on all the chosen sides.  So two points on one side of a wall are joined off
it, and any two walls are joined by a chain of walls, each meeting the next.

## Main definitions

* `NormalSurfaces.Conjugacy.IsCoherent`: no two disjoint walls point away from each other.

## Main results

* `NormalSurfaces.Conjugacy.IsTile.descent`: the induction.
* `NormalSurfaces.Conjugacy.exists_tile_of_isCoherent`: coherent sides are those of a tile.
* `NormalSurfaces.Conjugacy.exists_preconnected_of_side_eq`: half planes are connected.
* `NormalSurfaces.Conjugacy.reflTransGen_meet`: the walls are chained by meetings.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Function Filter Topology Canon
open scoped Manifold Real

namespace NormalSurfaces.Conjugacy

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {n : ℕ}
  {N : Necklace F n} {E : Type*} [TopologicalSpace E] {p : E → F}

variable (N) in
/-- Every point lies in a closed quarter with any prescribed sign for a function vanishing
there. -/
theorem exists_mem_closedQuarter {x : F} {b : Bool} (h0 : N.height b x = 0) (c : Bool) :
    ∃ q, x ∈ N.closedQuarter q ∧ quarterSign q b = c := by
  have key : ∀ d : Bool, 0 ≤ (bif decide (0 ≤ N.height d x) then (1 : ℝ) else -1) * N.height d x :=
    fun d => by
    by_cases h : 0 ≤ N.height d x
    · simp [h]
    · simp [h, (not_le.1 h).le]
  cases b
  · exact ⟨(c, decide (0 ≤ N.height true x)), ⟨by simp [h0], key true⟩, rfl⟩
  · exact ⟨(decide (0 ≤ N.height false x), c), ⟨key false, by simp [h0]⟩, rfl⟩

variable [T2Space F] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  {hp : IsCoveringMap p}

variable (N hp) in
/-- A choice of sides in which no two disjoint walls point away from each other. -/
def IsCoherent (s : (N.family hp).Wall → Bool) : Prop :=
  ∀ U T : (N.family hp).Wall, Disjoint U.1.2 T.1.2 → ∀ a ∈ U.1.2, ∀ b ∈ T.1.2,
    s U ≠ (N.family hp).configuration.side U b → s T = (N.family hp).configuration.side T a

/-- The sides on which any point lies are coherent. -/
theorem isCoherent_side (z : E) :
    IsCoherent N hp fun W => (N.family hp).configuration.side W z := by
  intro U T hd a ha b hb hne
  have hoffT : ∀ w ∈ U.1.2, w ∉ T.1.2 := fun w hw => disjoint_left.1 hd hw
  by_cases hz : z ∈ U.1.2
  · exact side_eq_on U.isPreconnected hoffT hz ha
  obtain ⟨γ, t, hγ, ht, h0, htU, hoff⟩ := exists_firstHit U hz ha
  have hT : ∀ s ∈ Icc 0 t, γ s ∉ T.1.2 := fun s hs hsT => by
    rcases hs.2.eq_or_lt with rfl | hlt
    · exact hoffT _ htU hsT
    · refine hne ?_
      have e := TwoSidedFamily.side_eq_of_isPreconnected (D := U) hγ isPreconnected_Ico hoff
        (left_mem_Ico.2 ht) ⟨hs.1, hlt⟩
      rw [h0] at e
      exact e.trans (side_eq_on T.isPreconnected (fun w hw hw' => hoffT w hw' hw) hsT hb)
  have e := TwoSidedFamily.side_eq_of_isPreconnected (D := T) hγ isPreconnected_Icc hT
    (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le)
  rw [h0] at e
  exact e.trans (side_eq_on U.isPreconnected hoffT htU ha)

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
variable (N) in
/-- Every point is in a tile. -/
theorem exists_tile_at (hp : IsCoveringMap p) (e : E) :
    ∃ q σ x, IsTile N p q σ ∧ x ∈ N.closedQuarter q ∧ σ x = e := by
  obtain ⟨q, hq⟩ : ∃ q, p e ∈ N.closedQuarter q := by
    refine ⟨(decide (0 ≤ N.height false (p e)), decide (0 ≤ N.height true (p e))), ?_, ?_⟩
    · by_cases h : 0 ≤ N.height false (p e)
      · simp [h]
      · simp [h, (not_le.1 h).le]
    · by_cases h : 0 ≤ N.height true (p e)
      · simp [h]
      · simp [h, (not_le.1 h).le]
  obtain ⟨z, hz, hzx⟩ := (N.isDiscModel q).image_closedBall.superset hq
  obtain ⟨σ, hσ, hσe⟩ := exists_tile (N := N) hp q hz hzx.symm
  exact ⟨q, σ, _, hσ, hq, by rw [← hzx, hσe]⟩

/-- Beside each point of a wall is a tile on a prescribed side. -/
theorem exists_tile_beyond (T : (N.family hp).Wall) {b : E} (hb : b ∈ T.1.2) (c : Bool) :
    ∃ q σ x, IsTile N p q σ ∧ x ∈ N.closedQuarter q ∧ σ x = b ∧
      (N.family hp).configuration.side T (σ (N.model q 0)) = c := by
  obtain ⟨q, hq, hc⟩ := exists_mem_closedQuarter N
    (N.height_eq_zero (show p b ∈ N.core T.1.1 from T.proj_mem hb)) c
  obtain ⟨z, hz, hzx⟩ := (N.isDiscModel q).image_closedBall.superset hq
  obtain ⟨σ, hσ, hσe⟩ := exists_tile (N := N) hp q hz hzx.symm
  have hσb : σ (p b) = b := by rw [← hzx, hσe]
  exact ⟨q, σ, p b, hσ, hq, hσb, (hσ.side_wall hq (hσb.symm ▸ hb)).trans hc⟩

variable {q : Bool × Bool} {σ : F → E}

/-- A wall which meets a tile is along one of its sides. -/
theorem IsTile.mem_sideMid (h : IsTile N p q σ) {x : F} (hx : x ∈ N.closedQuarter q)
    {T : (N.family hp).Wall} (hT : σ x ∈ T.1.2) : σ (sideMid N q T.1.1) ∈ T.1.2 := by
  have hxc : x ∈ N.core T.1.1 := by
    rw [← h.2 x hx]
    exact T.proj_mem hT
  obtain ⟨r, hr, hrx⟩ := exists_turn hx hxc
  obtain ⟨D, L, hD, -, -, hrange, hLσ⟩ := h.exists_side_line (hp := hp) T.1.1
  obtain rfl : D = T := TwoSidedFamily.Wall.eq_of_mem hD
    (show σ x ∈ D.1.2 by rw [← hrx, ← hLσ r hr, ← hrange]; exact mem_range_self _) hT
  rw [sideMid, ← hLσ _ ⟨by norm_num, by norm_num⟩, ← hrange]
  exact mem_range_self _

variable [NeZero n]

/-- A wall missing a tile lies beyond a side of the tile which it does not meet. -/
theorem IsTile.exists_disjoint_side (hn : 5 ≤ n) (h : IsTile N p q σ) {T : (N.family hp).Wall}
    (hT : ∀ x ∈ N.closedQuarter q, σ x ∉ T.1.2) {b : E} (hb : b ∈ T.1.2) :
    ∃ D : (N.family hp).Wall, σ (sideMid N q D.1.1) ∈ D.1.2 ∧ Disjoint D.1.2 T.1.2 ∧
      (N.family hp).configuration.side D b ≠
        (N.family hp).configuration.side D (σ (N.model q 0)) := by
  have hmid : ∀ j, sideMid N q j ∈ N.closedQuarter q := fun j =>
    band_mem_closedQuarter q j (by norm_num) (by norm_num)
  have key : ∀ b ∈ T.1.2, ∃ D : (N.family hp).Wall, σ (sideMid N q D.1.1) ∈ D.1.2 ∧
      (b ∈ D.1.2 ∨ (N.family hp).configuration.side D b ≠
        (N.family hp).configuration.side D (σ (N.model q 0))) := fun b hb => by
    obtain ⟨q', τ, y, hτ, hy, hyb, hside⟩ :=
      exists_tile_beyond T hb (!(N.family hp).configuration.side T (σ (N.model q 0)))
    have hc := quarter_subset q' (model_zero_mem (N := N) q')
    rcases mem_image_or_exists_side_ne (hp := hp) h ⟨τ (N.model q' 0),
      by rw [hτ.2 _ hc.1]; exact hc.2⟩ with ⟨w, hw, hwe⟩ | ⟨j, D, rfl, hmD, hne⟩
    · have e := h.side_eq (W := T) hw (hT w hw)
      rw [show σ w = τ (N.model q' 0) from hwe, hside] at e
      simp at e
    · refine ⟨D, hmD, ?_⟩
      by_cases hbD : b ∈ D.1.2
      · exact .inl hbD
      · refine .inr ?_
        rw [← hyb, hτ.side_eq hy (hyb.symm ▸ hbD)]
        exact hne
  have fin : ∀ D : (N.family hp).Wall, σ (sideMid N q D.1.1) ∈ D.1.2 → Disjoint D.1.2 T.1.2 →
      ∀ b' ∈ T.1.2, (b' ∈ D.1.2 ∨ (N.family hp).configuration.side D b' ≠
        (N.family hp).configuration.side D (σ (N.model q 0))) →
      (N.family hp).configuration.side D b ≠
        (N.family hp).configuration.side D (σ (N.model q 0)) := fun D _ hd b' hb' hor => by
    rw [side_eq_on (D := D) T.isPreconnected (fun w hw hw' => disjoint_left.1 hd hw' hw) hb hb']
    exact hor.resolve_left fun hbD => disjoint_left.1 hd hbD hb'
  obtain ⟨D, hmD, hD⟩ := key b hb
  rcases disjoint_or_nonempty_inter D.1.2 T.1.2 with hd | ⟨w, hwD, hwT⟩
  · exact ⟨D, hmD, hd, fin D hmD hd b hb hD⟩
  obtain ⟨L, hL, hLp, hr⟩ := exists_line T
  obtain ⟨s₀, rfl⟩ := hr.symm ▸ hwT
  have hne : ∀ {U : (N.family hp).Wall}, σ (sideMid N q U.1.1) ∈ U.1.2 → ∀ {s}, L s ∈ U.1.2 →
      U.1.1 ≠ T.1.1 := fun {U} hU {s} hs e => hT _ (hmid _)
    (TwoSidedFamily.Wall.eq_of_mem e hs (hr ▸ mem_range_self s) ▸ hU)
  obtain ⟨c, hc, k, hk⟩ := Necklace.index_of_line_mem hLp (hne hmD hwD) hwD
  obtain ⟨ε, hε, hs'⟩ : ∃ ε : ℝ, (ε = 1 / 4 ∨ ε = -(1 / 4)) ∧
      (N.family hp).configuration.side D (L (s₀ + ε)) =
        (N.family hp).configuration.side D (σ (N.model q 0)) := by
    have := Necklace.side_line_ne hLp hL (hne hmD hwD) hwD (a := s₀ + -(1 / 4))
      (c := s₀ + 1 / 4) (by linarith) (by linarith)
    by_cases e : (N.family hp).configuration.side D (L (s₀ + 1 / 4)) =
        (N.family hp).configuration.side D (σ (N.model q 0))
    · exact ⟨_, .inl rfl, e⟩
    · refine ⟨_, .inr rfl, ?_⟩
      revert this e
      cases (N.family hp).configuration.side D (L (s₀ + -(1 / 4))) <;>
        cases (N.family hp).configuration.side D (L (s₀ + 1 / 4)) <;>
        cases (N.family hp).configuration.side D (σ (N.model q 0)) <;> simp
  obtain ⟨a, ha⟩ : ∃ a : ℤ, 2 * s₀ = a :=
    ⟨(bif c then 1 else 0) + 2 * k, by cases c <;> simp [hk]; ring⟩
  have hhalf : ∀ {U : (N.family hp).Wall}, σ (sideMid N q U.1.1) ∈ U.1.2 → ∀ {s}, L s ∈ U.1.2 →
      |s - s₀| ≤ 1 / 4 → s = s₀ := fun {U} hU {s} hs hle => by
    obtain ⟨c', -, k', hk'⟩ := Necklace.index_of_line_mem hLp (hne hU hs) hs
    obtain ⟨a', ha'⟩ : ∃ a' : ℤ, 2 * s = a' :=
      ⟨(bif c' then 1 else 0) + 2 * k', by cases c' <;> simp [hk']; ring⟩
    obtain ⟨h1, h2⟩ := abs_le.1 hle
    have e1 : a' ≤ a := Int.lt_add_one_iff.1
      (by exact_mod_cast (show (a' : ℝ) < a + 1 by linarith))
    have e2 : a ≤ a' := Int.lt_add_one_iff.1
      (by exact_mod_cast (show (a : ℝ) < a' + 1 by linarith))
    obtain rfl := le_antisymm e1 e2
    linarith
  have hb' : L (s₀ + ε) ∈ T.1.2 := hr ▸ mem_range_self _
  have habs : |s₀ + ε - s₀| ≤ 1 / 4 := by
    rcases hε with rfl | rfl <;> norm_num
  obtain ⟨U, hmU, hU⟩ := key _ hb'
  rcases hU with hU | hU
  · have := hhalf hmU hU habs
    rcases hε with rfl | rfl <;> linarith
  rcases disjoint_or_nonempty_inter U.1.2 T.1.2 with hd | ⟨w', hw'U, hw'T⟩
  · exact ⟨U, hmU, hd, fin U hmU hd _ hb' (.inr hU)⟩
  exfalso
  obtain ⟨s₁, rfl⟩ := hr.symm ▸ hw'T
  have hUD : U ≠ D := fun e => hU (e ▸ hs')
  have hdisj : ∀ z, z ∈ U.1.2 → z ∉ D.1.2 := fun z hz =>
    disjoint_left.1 (disjoint_of_line_mem hn hLp (hne hmU hw'U) (hne hmD hwD) hw'U hwD hUD) hz
  have hmDU : σ (sideMid N q D.1.1) ∉ U.1.2 := fun hz => hdisj _ hz hmD
  have hw : (N.family hp).configuration.side U (L s₀) =
      (N.family hp).configuration.side U (σ (N.model q 0)) :=
    (side_eq_on (D := U) D.isPreconnected (fun z hz hz' => hdisj z hz' hz) hwD hmD).trans
      (h.side_eq (hmid _) hmDU)
  obtain ⟨t, ht, htU⟩ : ∃ t, |t - s₀| ≤ 1 / 4 ∧ L t ∈ U.1.2 := by
    rcases hε with rfl | rfl
    · obtain ⟨t, ht, htU⟩ := TwoSidedFamily.exists_mem_of_side_ne (F := N.family hp) (D := U) hL
        (show s₀ ≤ s₀ + 1 / 4 by linarith) (by rw [hw]; exact hU.symm)
      exact ⟨t, abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩, htU⟩
    · obtain ⟨t, ht, htU⟩ := TwoSidedFamily.exists_mem_of_side_ne (F := N.family hp) (D := U) hL
        (show s₀ + -(1 / 4) ≤ s₀ by linarith) (by rw [hw]; exact hU)
      exact ⟨t, abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩, htU⟩
  exact hdisj _ htU (hhalf hmU htU ht ▸ hwD)

/-- **Descent.**  A property of tiles which holds at those on all the chosen coherent sides and
which passes back across a side wrongly passed holds at every tile with finitely many walls on
wrong sides. -/
theorem IsTile.descent (hn : 5 ≤ n) {s : (N.family hp).Wall → Bool} (hs : IsCoherent N hp s)
    {P : Bool × Bool → (F → E) → Prop}
    (hbase : ∀ q σ, IsTile N p q σ →
      (∀ W, (N.family hp).configuration.side W (σ (N.model q 0)) = s W) → P q σ)
    (hstep : ∀ q σ q' τ (D : (N.family hp).Wall), IsTile N p q σ → IsTile N p q' τ →
      σ (sideMid N q D.1.1) ∈ D.1.2 → τ (sideMid N q' D.1.1) = σ (sideMid N q D.1.1) →
      s D ≠ (N.family hp).configuration.side D (σ (N.model q 0)) → P q' τ → P q σ)
    (h : IsTile N p q σ)
    (hfin : {W | s W ≠ (N.family hp).configuration.side W (σ (N.model q 0))}.Finite) :
    P q σ := by
  generalize hk : {W | s W ≠ (N.family hp).configuration.side W (σ (N.model q 0))}.ncard = k
  induction k using Nat.strong_induction_on generalizing q σ with
  | _ k ih =>
  rcases eq_empty_or_nonempty
      {W | s W ≠ (N.family hp).configuration.side W (σ (N.model q 0))} with h0 | ⟨T, hT⟩
  · exact hbase q σ h fun W => by_contra fun hW =>
      eq_empty_iff_forall_notMem.1 h0 W (Ne.symm hW)
  obtain ⟨D, hmD, hD⟩ : ∃ D : (N.family hp).Wall, σ (sideMid N q D.1.1) ∈ D.1.2 ∧
      s D ≠ (N.family hp).configuration.side D (σ (N.model q 0)) := by
    by_cases hmeet : ∃ x ∈ N.closedQuarter q, σ x ∈ T.1.2
    · obtain ⟨x, hx, hxT⟩ := hmeet
      exact ⟨T, h.mem_sideMid hx hxT, hT⟩
    push Not at hmeet
    obtain ⟨b, hb⟩ := exists_mem_wall T
    obtain ⟨D, hmD, hd, hne⟩ := h.exists_disjoint_side hn hmeet hb
    refine ⟨D, hmD, fun e => hT ?_⟩
    have hmid := band_mem_closedQuarter (N := N) q D.1.1 (r := 1 / 4) (by norm_num) (by norm_num)
    exact (hs D T hd _ hmD b hb (e ▸ hne.symm)).trans (h.side_eq hmid (hmeet _ hmid))
  obtain ⟨q', τ, hτ, ⟨-, hmid⟩, hW⟩ := exists_neighbour h rfl hmD
  have hset : {W | s W ≠ (N.family hp).configuration.side W (τ (N.model q' 0))} =
      {W | s W ≠ (N.family hp).configuration.side W (σ (N.model q 0))} \ {D} := by
    ext W
    simp only [mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff]
    by_cases e : W = D
    · subst e
      have h2 := (hW W).2 rfl
      revert h2 hD
      cases s W <;> cases (N.family hp).configuration.side W (σ (N.model q 0)) <;>
        cases (N.family hp).configuration.side W (τ (N.model q' 0)) <;> simp
    · simp [e, not_not.1 (mt (hW W).1 e)]
  refine hstep q σ q' τ D h hτ hmD hmid hD (ih _ ?_ hτ (hset ▸ hfin.sdiff) (by rw [hset]) )
  rw [← hk]
  exact ncard_sdiff_singleton_lt_of_mem (show D ∈ {W | s W ≠ _} from hD) hfin

/-- **Coherent sides are those of a tile**, if finitely many differ from those of one. -/
theorem exists_tile_of_isCoherent (hn : 5 ≤ n) {s : (N.family hp).Wall → Bool}
    (hs : IsCoherent N hp s) (h : IsTile N p q σ)
    (hfin : {W | s W ≠ (N.family hp).configuration.side W (σ (N.model q 0))}.Finite) :
    ∃ q' τ, IsTile N p q' τ ∧
      ∀ W, (N.family hp).configuration.side W (τ (N.model q' 0)) = s W :=
  h.descent hn hs (P := fun _ _ => ∃ q' τ, IsTile N p q' τ ∧
      ∀ W, (N.family hp).configuration.side W (τ (N.model q' 0)) = s W)
    (fun q σ hσ hW => ⟨q, σ, hσ, hW⟩) (fun _ _ _ _ _ _ _ _ _ _ hP => hP) hfin

/-- **Half planes are connected.**  Two points off a wall on one side of it are in a preconnected
set off it. -/
theorem exists_preconnected_of_side_eq (hn : 5 ≤ n) {U : (N.family hp).Wall} {z z' : E}
    (hz : z ∉ U.1.2) (hz' : z' ∉ U.1.2)
    (he : (N.family hp).configuration.side U z = (N.family hp).configuration.side U z') :
    ∃ S, IsPreconnected S ∧ z ∈ S ∧ z' ∈ S ∧ ∀ w ∈ S, w ∉ U.1.2 := by
  obtain ⟨q, σ, x, h, hx, hxz⟩ := exists_tile_at N hp z
  obtain ⟨q', σ', x', h', hx', hxz'⟩ := exists_tile_at N hp z'
  have hsub : ∀ {q : Bool × Bool} {y : F}, y ∈ N.closedQuarter q →
      insert y (N.quarter q) ⊆ N.closedQuarter q := fun hy =>
    insert_subset hy fun w hw => (quarter_subset _ hw).1
  have hset : ∀ {q : Bool × Bool} {σ : F → E} {y : F}, IsTile N p q σ → y ∈ N.closedQuarter q →
      σ y ∉ U.1.2 → IsPreconnected (σ '' insert y (N.quarter q)) ∧
        ∀ w ∈ σ '' insert y (N.quarter q), w ∉ U.1.2 := fun {q σ y} h hy hU => by
    refine ⟨((isPreconnected_quarter q).subset_closure (subset_insert _ _) (insert_subset
      (closedQuarter_subset_closure q hy) subset_closure)).image _ (h.1.mono (hsub hy)), ?_⟩
    rintro _ ⟨w, rfl | hw, rfl⟩
    · exact hU
    · exact h.notMem_wall (quarter_subset q hw).1 (quarter_subset q hw).2 U
  let s := fun W => (N.family hp).configuration.side W (σ' (N.model q' 0))
  have hU : s U = (N.family hp).configuration.side U (σ (N.model q 0)) := by
    rw [← h.side_eq hx (hxz.symm ▸ hz), hxz, he, ← hxz', h'.side_eq hx' (hxz'.symm ▸ hz')]
  obtain ⟨S, hS, hcS, hc'S, hoff⟩ := h.descent hn (hp := hp) (s := s)
    (isCoherent_side (σ' (N.model q' 0)))
    (P := fun q σ => s U = (N.family hp).configuration.side U (σ (N.model q 0)) →
      ∃ S, IsPreconnected S ∧ σ (N.model q 0) ∈ S ∧ σ' (N.model q' 0) ∈ S ∧
      ∀ w ∈ S, w ∉ U.1.2)
    (fun q₁ σ₁ h₁ hW _ => by
      rcases mem_image_or_exists_side_ne (hp := hp) h₁ ⟨σ' (N.model q' 0), by
          rw [h'.2 _ (quarter_subset q' (model_zero_mem q')).1]
          exact (quarter_subset q' (model_zero_mem q')).2⟩ with ⟨y, hy, hye⟩ | ⟨_, D, _, _, hne⟩
      · have hye' : σ₁ y = σ' (N.model q' 0) := hye
        have hyq : y ∈ N.quarter q₁ := (side_of_mem_closedQuarter hy (by
          rw [← h₁.2 y hy, hye', h'.2 _ (quarter_subset q' (model_zero_mem q')).1]
          exact (quarter_subset q' (model_zero_mem q')).2)).1
        refine ⟨σ₁ '' N.quarter q₁, (isPreconnected_quarter q₁).image _
          (h₁.1.mono fun w hw => (quarter_subset q₁ hw).1), ⟨_, model_zero_mem q₁, rfl⟩,
          ⟨y, hyq, hye'⟩, ?_⟩
        rintro _ ⟨w, hw, rfl⟩
        exact h₁.notMem_wall (quarter_subset q₁ hw).1 (quarter_subset q₁ hw).2 U
      · exact absurd (hW D).symm hne)
    (fun q₁ σ₁ q₂ σ₂ D h₁ h₂ hmD hmid hsD ih hU₁ => by
      have hDU : D ≠ U := fun e => hsD (e ▸ hU₁)
      have hm₁ : sideMid N q₁ D.1.1 ∈ N.closedQuarter q₁ :=
        band_mem_closedQuarter q₁ D.1.1 (by norm_num) (by norm_num)
      have hm₂ : sideMid N q₂ D.1.1 ∈ N.closedQuarter q₂ :=
        band_mem_closedQuarter q₂ D.1.1 (by norm_num) (by norm_num)
      have hmU : σ₁ (sideMid N q₁ D.1.1) ∉ U.1.2 := fun hz => by
        have e := U.proj_mem hz
        rw [show (N.family hp).proj (σ₁ (sideMid N q₁ D.1.1)) = sideMid N q₁ D.1.1 from
          h₁.2 _ hm₁] at e
        rcases N.mem_band_iff.1 e with ⟨-, e⟩ | ⟨⟨k, hk⟩, -⟩ | ⟨⟨k, hk⟩, -⟩
        · exact hDU (TwoSidedFamily.Wall.eq_of_mem e.symm hmD hz)
        all_goals
          revert hk
          unfold turnSign
          intro hk
          first
            | exact exists_neighbour.quarter_turn_ne.{0, 0} _ k (.inl hk)
            | exact exists_neighbour.quarter_turn_ne.{0, 0} _ k (.inr hk)
      obtain ⟨hp₁, ho₁⟩ := hset h₁ hm₁ hmU
      obtain ⟨hp₂, ho₂⟩ := hset h₂ hm₂
        (show σ₂ (sideMid N q₂ D.1.1) ∉ U.1.2 by rw [hmid]; exact hmU)
      have hcent : (N.family hp).configuration.side U (σ₁ (N.model q₁ 0)) =
          (N.family hp).configuration.side U (σ₂ (N.model q₂ 0)) := by
        rw [← h₁.side_eq hm₁ hmU, ← hmid, h₂.side_eq hm₂ (by rw [hmid]; exact hmU)]
      obtain ⟨S, hS, hc, hc', hoff⟩ := ih (hU₁.trans hcent)
      have hj₁ : σ₁ (sideMid N q₁ D.1.1) ∈ σ₁ '' insert (sideMid N q₁ D.1.1) (N.quarter q₁) :=
        ⟨_, mem_insert _ _, rfl⟩
      have hj₂ : σ₁ (sideMid N q₁ D.1.1) ∈ σ₂ '' insert (sideMid N q₂ D.1.1) (N.quarter q₂) :=
        ⟨_, mem_insert _ _, hmid⟩
      have hj₃ : σ₂ (N.model q₂ 0) ∈ σ₂ '' insert (sideMid N q₂ D.1.1) (N.quarter q₂) :=
        ⟨_, mem_insert_of_mem _ (model_zero_mem q₂), rfl⟩
      refine ⟨(σ₁ '' insert _ (N.quarter q₁) ∪ σ₂ '' insert _ (N.quarter q₂)) ∪ S,
        (hp₁.union _ hj₁ hj₂ hp₂).union _ (.inr hj₃) hc hS,
        .inl (.inl ⟨_, mem_insert_of_mem _ (model_zero_mem q₁), rfl⟩), .inr hc', ?_⟩
      rintro w ((hw | hw) | hw)
      exacts [ho₁ w hw, ho₂ w hw, hoff w hw])
    ((finite_setOf_side_ne_points (σ' (N.model q' 0)) (σ (N.model q 0))).subset fun W hW => hW)
    hU
  obtain ⟨hp₁, ho₁⟩ := hset h hx (hxz.symm ▸ hz)
  obtain ⟨hp₂, ho₂⟩ := hset h' hx' (hxz'.symm ▸ hz')
  have hj₁ : σ (N.model q 0) ∈ σ '' insert x (N.quarter q) :=
    ⟨_, mem_insert_of_mem _ (model_zero_mem q), rfl⟩
  have hj₂ : σ' (N.model q' 0) ∈ σ' '' insert x' (N.quarter q') :=
    ⟨_, mem_insert_of_mem _ (model_zero_mem q'), rfl⟩
  refine ⟨(σ '' insert x (N.quarter q) ∪ S) ∪ σ' '' insert x' (N.quarter q'),
    (hp₁.union _ hj₁ hcS hS).union _ (.inr hc'S) hj₂ hp₂,
    .inl (.inl ⟨x, mem_insert _ _, hxz⟩), .inr ⟨x', mem_insert _ _, hxz'⟩, ?_⟩
  rintro w ((hw | hw) | hw)
  exacts [ho₁ w hw, hoff w hw, ho₂ w hw]

omit [NeZero n] in
/-- The sides of a tile are chained by meetings. -/
theorem IsTile.reflTransGen_sides [NeZero n] (h : IsTile N p q σ) {D D' : (N.family hp).Wall}
    (hD : σ (sideMid N q D.1.1) ∈ D.1.2) (hD' : σ (sideMid N q D'.1.1) ∈ D'.1.2) :
    Relation.ReflTransGen (fun A B : (N.family hp).Wall => (A.1.2 ∩ B.1.2).Nonempty) D D' := by
  choose side L hsort _ _ hr hLσ using h.exists_side_line (hp := hp)
  have hside : ∀ {U : (N.family hp).Wall}, σ (sideMid N q U.1.1) ∈ U.1.2 → side U.1.1 = U :=
    fun {U} hU => TwoSidedFamily.Wall.eq_of_mem (hsort _) (by
      rw [sideMid, ← hLσ _ _ ⟨by norm_num, by norm_num⟩, ← hr]
      exact mem_range_self _) hU
  have hnext : ∀ j, ((side j).1.2 ∩ (side (j + 1)).1.2).Nonempty := fun j => by
    have hv : N.band j (turnSign N q j * (1 / 2), 0) = N.band (j + 1) (0, 0) := by
      rw [← N.band_half]
      cases hc : quarterSign q (!N.plane j) <;>
        simp only [turnSign, hc, cond_true, cond_false, one_mul]
      rw [show (-1 : ℝ) * (1 / 2) = 1 / 2 + ((-1 : ℤ) : ℝ) by norm_num,
        (N.isAnnularBand j).apply_add_int]
    have h1 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
    refine ⟨σ (N.band j (turnSign N q j * (1 / 2), 0)), ?_, ?_⟩
    · rw [← hLσ j _ h1, ← hr]
      exact mem_range_self _
    · rw [hv, show ((0 : ℝ), (0 : ℝ)) = (turnSign N q (j + 1) * 0, 0) by rw [mul_zero],
        ← hLσ (j + 1) _ h0, ← hr]
      exact mem_range_self _
  have hchain : ∀ k : ℕ, Relation.ReflTransGen
      (fun A B : (N.family hp).Wall => (A.1.2 ∩ B.1.2).Nonempty)
      (side D.1.1) (side (D.1.1 + k)) := fun k => by
    induction k with
    | zero => rw [Nat.cast_zero, add_zero]
    | succ k ih => exact ih.tail (by rw [Nat.cast_succ, ← add_assoc]; exact hnext _)
  have := hchain (D'.1.1 - D.1.1).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel, hside hD, hside hD'] at this

/-- **The walls are chained by meetings.** -/
theorem reflTransGen_meet (hn : 5 ≤ n) (D D' : (N.family hp).Wall) :
    Relation.ReflTransGen (fun A B : (N.family hp).Wall => (A.1.2 ∩ B.1.2).Nonempty) D D' := by
  obtain ⟨a, ha⟩ := exists_mem_wall D
  obtain ⟨b, hb⟩ := exists_mem_wall D'
  obtain ⟨q, σ, x, h, hx, rfl⟩ := exists_tile_at N hp a
  obtain ⟨q', σ', x', h', hx', rfl⟩ := exists_tile_at N hp b
  refine h.descent hn (hp := hp) (s := fun W =>
      (N.family hp).configuration.side W (σ' (N.model q' 0)))
    (isCoherent_side _)
    (P := fun q σ => ∀ U : (N.family hp).Wall, σ (sideMid N q U.1.1) ∈ U.1.2 →
      Relation.ReflTransGen (fun A B : (N.family hp).Wall => (A.1.2 ∩ B.1.2).Nonempty) U D')
    (fun q₁ σ₁ h₁ hW U hU => ?_)
    (fun q₁ σ₁ q₂ σ₂ V h₁ _ hmV hmid _ ih U hU =>
      (h₁.reflTransGen_sides hU hmV).trans (ih V (hmid.symm ▸ hmV)))
    ((finite_setOf_side_ne_points (σ' (N.model q' 0)) (σ (N.model q 0))).subset fun W hW => hW)
    D (h.mem_sideMid hx ha)
  by_cases hmeet : ∃ y ∈ N.closedQuarter q₁, σ₁ y ∈ D'.1.2
  · obtain ⟨y, hy, hyD⟩ := hmeet
    exact h₁.reflTransGen_sides hU (h₁.mem_sideMid hy hyD)
  push Not at hmeet
  obtain ⟨V, -, hd, hne⟩ := h₁.exists_disjoint_side hn hmeet hb
  refine absurd ?_ hne
  rw [h'.side_eq hx' fun hV => disjoint_left.1 hd hV hb, ← hW V]

end NormalSurfaces.Conjugacy

end
