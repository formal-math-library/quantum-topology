/-
Walls over a necklace: deck action, places, no rectangles.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.WallShift
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Lines
import Canon.Surface.ConjugacyProblem.Proofs.WallParity

/-!
# Lines over a necklace

The walls over a necklace in a simply connected covering are lines, and the places are the points
off all of them.  Deck transformations act on both.  With five circles or more two disjoint walls
never meet the same two disjoint walls, as between two neighbouring crossings on a line the
indices change by two, and so a deck transformation other than the identity fixes at most one
wall over each circle.  Each wall separates two places which no other wall separates.

## Main results

* `NormalSurfaces.Conjugacy.false_of_rectangle`: there are no rectangles.
* `NormalSurfaces.Conjugacy.wall_eq_of_smul_eq`: at most one invariant wall over a circle.
* `NormalSurfaces.Conjugacy.isHyperbolic_walls`: the axioms of `WallSpace.IsHyperbolic`.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Function Filter Topology Canon
open scoped Manifold Real

namespace NormalSurfaces.Conjugacy

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {n : ℕ}
  {N : Necklace F n} {E : Type*} [TopologicalSpace E] {p : E → F}

variable (N p) in
/-- The places: the points over the complement of the necklace. -/
abbrev Place : Type _ := {e : E // p e ∉ N.graph}

instance : MulAction (deckTransformations p) (Place N p) where
  smul g e := ⟨g • e.1, by show p (g.1 e.1) ∉ N.graph; rw [g.2]; exact e.2⟩
  one_smul e := Subtype.ext (one_smul _ e.1)
  mul_smul g h e := Subtype.ext (mul_smul g h e.1)

variable [T2Space F] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  {hp : IsCoveringMap p}

instance : MulAction (deckTransformations p) (N.family hp).Wall where
  smul g D := moveWall (F := N.family hp) g D
  one_smul D := moveWall_one (F := N.family hp) D
  mul_smul g h D := moveWall_mul (F := N.family hp) g h D

variable (N hp) in
/-- The side of a wall on which a place lies. -/
def placeSide (D : (N.family hp).Wall) (e : Place N p) : Bool :=
  (N.family hp).configuration.side D e.1

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- A place is on no wall. -/
theorem place_notMem (e : Place N p) (D : (N.family hp).Wall) : e.1 ∉ D.1.2 := fun h =>
  e.2 (mem_iUnion.2 ⟨_, D.proj_mem h⟩)

/-- On a preconnected set off a wall the side does not change. -/
theorem side_eq_on {D : (N.family hp).Wall} {s : Set E} (hs : IsPreconnected s)
    (hoff : ∀ z ∈ s, z ∉ D.1.2) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    (N.family hp).configuration.side D x = (N.family hp).configuration.side D y :=
  decide_eq_decide.2 (TwoSidedLift.pos_iff_of_isPreconnected (map_continuous D.sideFun) hs
    (fun z hz e => hoff z hz ((D.sideFun_eq_zero z).1 e)) hx hy)

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [T2Space F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- A deck transformation other than the identity fixes no point. -/
theorem eq_one_of_smul_eq [PreconnectedSpace E] (hp : IsCoveringMap p)
    {g : deckTransformations p} {e : E} (h : g • e = e) : g = 1 :=
  Subtype.ext (Homeomorph.ext (congrFun (hp.eq_of_comp_eq g.1.continuous continuous_id
    (funext g.2) e h)))

/-- The line of a wall. -/
theorem exists_line (D : (N.family hp).Wall) : ∃ L : ℝ → E, Continuous L ∧
    (∀ s, p (L s) = N.band D.1.1 (s, 0)) ∧ range L = D.1.2 := by
  obtain ⟨y, hy⟩ := exists_mem_wall D
  obtain ⟨s, hs⟩ : p y ∈ N.core D.1.1 := D.proj_mem hy
  obtain ⟨L, ⟨hL0, hLp⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨fun s : ℝ => N.band D.1.1 (s, 0),
      (N.isAnnularBand _).contMDiff.continuous.comp (by fun_prop)⟩ s y hs.symm
  have hLp' : ∀ t, p (L t) = N.band D.1.1 (t, 0) := congrFun hLp
  exact ⟨L, L.continuous, hLp',
    (Necklace.range_line hLp' L.continuous rfl (u := s) (hL0.symm ▸ hy)).2⟩

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- Distinct walls over one circle are disjoint. -/
theorem disjoint_of_sort_eq {D V : (N.family hp).Wall} (h : D.1.1 = V.1.1) (hne : D ≠ V) :
    Disjoint D.1.2 V.1.2 :=
  disjoint_left.2 fun _ hD hV => hne (TwoSidedFamily.Wall.eq_of_mem h hD hV)

/-- A wall with points on both sides of another one meets it. -/
theorem nonempty_inter_of_side_ne {U D : (N.family hp).Wall} {a b : E} (ha : a ∈ D.1.2)
    (hb : b ∈ D.1.2) (h : (N.family hp).configuration.side U a ≠
      (N.family hp).configuration.side U b) : (U.1.2 ∩ D.1.2).Nonempty :=
  by_contra fun hno => h (side_eq_on D.isPreconnected (fun z hzD hzU => hno ⟨z, hzU, hzD⟩) ha hb)

/-- Of two disjoint walls the one has its places on one side within a half plane of the other. -/
theorem not_cross_of_disjoint {U V : (N.family hp).Wall} (h : Disjoint U.1.2 V.1.2) :
    ¬WallSpace.Cross (placeSide N hp) U V := by
  intro hc
  obtain ⟨y, hy⟩ := exists_mem_wall V
  obtain ⟨z, hz⟩ := exists_mem_wall U
  -- the side of `V` without the points of `U`
  set q := !(N.family hp).configuration.side V z
  have key : ∀ x : Place N p, placeSide N hp V x = q →
      placeSide N hp U x = (N.family hp).configuration.side U y := by
    intro x hx
    obtain ⟨γ, t, hγ, ht, h0, htV, hoff⟩ := exists_firstHit V (place_notMem x V) hy
    have hU : ∀ s ∈ Icc 0 t, γ s ∉ U.1.2 := by
      intro s hs hsU
      rcases hs.2.eq_or_lt with rfl | hlt
      · exact disjoint_left.1 h hsU htV
      · have e1 := TwoSidedFamily.side_eq_of_isPreconnected (D := V) hγ isPreconnected_Ico hoff
          (left_mem_Ico.2 ht) ⟨hs.1, hlt⟩
        have e2 := side_eq_on (D := V) U.isPreconnected (fun w hw => disjoint_left.1 h hw) hsU hz
        rw [h0, e2] at e1
        rw [show placeSide N hp V x = (N.family hp).configuration.side V z from e1] at hx
        simp [q] at hx
    have e := TwoSidedFamily.side_eq_of_isPreconnected (D := U) hγ isPreconnected_Icc hU
      (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le)
    rw [h0] at e
    exact e.trans (side_eq_on V.isPreconnected (fun w hw hw' => disjoint_left.1 h hw' hw) htV hy)
  obtain ⟨u, hu, hu'⟩ := hc true q
  obtain ⟨v, hv, hv'⟩ := hc false q
  exact Bool.false_ne_true (hv.symm.trans ((key v hv').trans ((key u hu').symm.trans hu)))

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- Two walls which meet a line of another circle are disjoint. -/
theorem disjoint_of_line_mem (hn : 5 ≤ n) {j : ZMod n} {L : ℝ → E}
    (hLp : ∀ s, p (L s) = N.band j (s, 0)) {U U' : (N.family hp).Wall}
    (hU : U.1.1 ≠ j) (hU' : U'.1.1 ≠ j) {u u' : ℝ} (hu : L u ∈ U.1.2) (hu' : L u' ∈ U'.1.2)
    (hne : U ≠ U') : Disjoint U.1.2 U'.1.2 := by
  refine disjoint_left.2 fun z hz hz' => ?_
  obtain ⟨c, hc, -⟩ := Necklace.index_of_line_mem hLp hU hu
  obtain ⟨c', hc', -⟩ := Necklace.index_of_line_mem hLp hU' hu'
  have k1 : (1 : ZMod n) ≠ 0 := fun e =>
    Necklace.add_natCast_ne (n := n) one_pos (by omega) 0 (by simpa using e)
  have k3 : (3 : ZMod n) ≠ 0 := fun e =>
    Necklace.add_natCast_ne (n := n) (k := 3) (by omega) (by omega) 0 (by simpa using e)
  rcases N.eq_or_adjacent ⟨p z, U.proj_mem hz, U'.proj_mem hz'⟩ with e | e | e
  · exact hne (TwoSidedFamily.Wall.eq_of_mem e.symm hz hz')
  all_goals
    rw [hc, hc'] at e
    cases c <;> cases c' <;> simp only [cond_true, cond_false] at e <;>
      first
        | exact k1 (by linear_combination e)
        | exact k1 (by linear_combination -e)
        | exact k3 (by linear_combination e)
        | exact k3 (by linear_combination -e)

/-- Of two disjoint walls meeting two walls, one may be moved to a neighbouring crossing on the
first. -/
theorem exists_next {D D' V V' : (N.family hp).Wall} (hdis : Disjoint D.1.2 D'.1.2)
    (hVV : Disjoint V.1.2 V'.1.2)
    (hDV : (D.1.2 ∩ V.1.2).Nonempty) (hD'V : (D'.1.2 ∩ V.1.2).Nonempty)
    (hDV' : (D.1.2 ∩ V'.1.2).Nonempty) (hD'V' : (D'.1.2 ∩ V'.1.2).Nonempty) :
    (V.1.1 = D.1.1 + 1 ∨ V.1.1 = D.1.1 - 1) ∧ ∃ U : (N.family hp).Wall,
      U.1.1 + V.1.1 = D.1.1 + D.1.1 ∧ Disjoint V.1.2 U.1.2 ∧
        (D.1.2 ∩ U.1.2).Nonempty ∧ (D'.1.2 ∩ U.1.2).Nonempty := by
  obtain ⟨L, hL, hLp, hr⟩ := exists_line D
  have hside : ∀ {X : (N.family hp).Wall}, (D.1.2 ∩ X.1.2).Nonempty →
      (D'.1.2 ∩ X.1.2).Nonempty → X.1.1 ≠ D.1.1 := by
    rintro X ⟨z, hzD, hzX⟩ ⟨w, hwD', hwX⟩ e
    rw [TwoSidedFamily.Wall.eq_of_mem e hzX hzD] at hwX
    exact disjoint_left.1 hdis hwX hwD'
  have hVj := hside hDV hD'V
  have hV'j := hside hDV' hD'V'
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hr.symm ▸ hDV
  obtain ⟨_, ⟨u', rfl⟩, hu'⟩ := hr.symm ▸ hDV'
  obtain ⟨c, hc, k, hk⟩ := Necklace.index_of_line_mem hLp hVj hu
  obtain ⟨c', -, k', hk'⟩ := Necklace.index_of_line_mem hLp hV'j hu'
  refine ⟨by cases c <;> simp [hc], ?_⟩
  obtain ⟨ε, hε, k'', hk''⟩ : ∃ ε : ℝ, (ε = 1 / 2 ∧ u + ε ≤ u' ∨ ε = -(1 / 2) ∧ u' ≤ u + ε) ∧
      ∃ k'' : ℤ, u + ε = (bif !c then 1 / 2 else 0) + (k'' : ℝ) := by
    have hne : u ≠ u' := fun e => disjoint_left.1 hVV hu (e ▸ hu')
    obtain ⟨a, ha⟩ : ∃ a : ℤ, 2 * u = a :=
      ⟨(bif c then 1 else 0) + 2 * k, by cases c <;> simp [hk] <;> ring⟩
    obtain ⟨b, hb⟩ : ∃ b : ℤ, 2 * u' = b :=
      ⟨(bif c' then 1 else 0) + 2 * k', by cases c' <;> simp [hk'] <;> ring⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast
        (show a < b by exact_mod_cast (show (a : ℝ) < b by linarith))
      refine ⟨1 / 2, .inl ⟨rfl, by linarith⟩, bif c then k + 1 else k, ?_⟩
      cases c <;> simp [hk] <;> ring
    · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast
        (show b < a by exact_mod_cast (show (b : ℝ) < a by linarith))
      refine ⟨-(1 / 2), .inr ⟨rfl, by linarith⟩, bif c then k else k - 1, ?_⟩
      cases c <;> simp [hk] <;> ring
  obtain ⟨U, hUi, hU⟩ := TwoSidedFamily.exists_wall (F := N.family hp) (y := L (u + ε))
    (i := bif !c then D.1.1 + 1 else D.1.1 - 1)
    (by rw [hk'']; exact Necklace.line_proj_mem_nbr hLp (!c) k'')
  have hUj : U.1.1 ≠ D.1.1 := hUi ▸ N.nbr_ne D.1.1 (!c)
  have hVU : Disjoint V.1.2 U.1.2 := disjoint_left.2 fun z hzV hzU => by
    have h1 : p z ∈ N.core V.1.1 := V.proj_mem hzV
    have h2 : p z ∈ N.core U.1.1 := U.proj_mem hzU
    rw [hc] at h1
    rw [hUi] at h2
    cases c
    · exact disjoint_left.1 (N.disjoint_nbr _) h1 h2
    · exact disjoint_left.1 (N.disjoint_nbr _) h2 h1
  have hD : (D.1.2 ∩ U.1.2).Nonempty := ⟨_, hr ▸ mem_range_self _, hU⟩
  refine ⟨U, by cases c <;> simp [hUi, hc], hVU, hD, ?_⟩
  by_cases he : u' = u + ε
  · obtain rfl : V' = U := by
      by_contra hne
      rcases eq_or_ne V'.1.1 U.1.1 with e | e
      · exact hne (TwoSidedFamily.Wall.eq_of_mem e hu' (he ▸ hU))
      · obtain ⟨d, hd, l, hl⟩ := Necklace.index_of_line_mem hLp hV'j hu'
        obtain ⟨d', hd', l', hl'⟩ := Necklace.index_of_line_mem hLp hUj hU
        rw [← he] at hl'
        have key : ∀ a b : ℤ, (a : ℝ) ≠ 1 / 2 + b := fun a b h => by
          have h2 : ((2 * a : ℤ) : ℝ) = ((1 + 2 * b : ℤ) : ℝ) := by push_cast; linarith
          have := Int.cast_injective h2
          omega
        have := hl.symm.trans hl'
        cases d <;> cases d' <;> simp only [cond_true, cond_false, zero_add] at this hd hd'
        exacts [e (hd.trans hd'.symm), key _ _ this, key _ _ this.symm, e (hd.trans hd'.symm)]
    exact hD'V'
  obtain ⟨z, hzD', hzV⟩ := hD'V
  obtain ⟨z', hz'D', hz'V'⟩ := hD'V'
  have hne : (N.family hp).configuration.side U (L u) ≠
      (N.family hp).configuration.side U (L u') := by
    rcases hε with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact Necklace.side_line_ne hLp hL hUj hU (by linarith) (h.lt_of_ne (Ne.symm he))
    · exact (Necklace.side_line_ne hLp hL hUj hU (h.lt_of_ne he) (by linarith)).symm
  have hV'U : Disjoint V'.1.2 U.1.2 := by
    obtain ⟨d, hd, -⟩ := Necklace.index_of_line_mem hLp hV'j hu'
    rcases eq_or_ne V'.1.1 U.1.1 with e | e
    · exact disjoint_of_sort_eq e fun e' => he (Necklace.eq_of_line_mem hLp hL hV'j hu' (e' ▸ hU))
    · refine disjoint_left.2 fun w hw hw' => ?_
      have h1 : p w ∈ N.core V'.1.1 := V'.proj_mem hw
      have h2 : p w ∈ N.core U.1.1 := U.proj_mem hw'
      rw [hd] at h1 e
      rw [hUi] at h2 e
      cases c <;> cases d <;> first | exact e rfl |
        exact disjoint_left.1 (N.disjoint_nbr _) h1 h2 |
        exact disjoint_left.1 (N.disjoint_nbr _) h2 h1
  rw [side_eq_on V.isPreconnected (fun w hw => disjoint_left.1 hVU hw) hu hzV,
    side_eq_on V'.isPreconnected (fun w hw => disjoint_left.1 hV'U hw) hu' hz'V'] at hne
  exact (nonempty_inter_of_side_ne hzD' hz'D' hne).mono (inter_comm _ _).subset

/-- **No rectangles.** -/
theorem false_of_rectangle (hn : 5 ≤ n) {D D' V V' : (N.family hp).Wall}
    (hDD : Disjoint D.1.2 D'.1.2) (hVV : Disjoint V.1.2 V'.1.2)
    (hDV : (D.1.2 ∩ V.1.2).Nonempty) (hD'V : (D'.1.2 ∩ V.1.2).Nonempty)
    (hDV' : (D.1.2 ∩ V'.1.2).Nonempty) (hD'V' : (D'.1.2 ∩ V'.1.2).Nonempty) : False := by
  obtain ⟨hV, U, hU, hVU, hDU, hD'U⟩ := exists_next hDD hVV hDV hD'V hDV' hD'V'
  obtain ⟨-, T, hT, -, -, hUT⟩ := exists_next hVU hDD (hDV.mono (inter_comm _ _).subset)
    (hDU.mono (inter_comm _ _).subset) (hD'V.mono (inter_comm _ _).subset)
    (hD'U.mono (inter_comm _ _).subset)
  obtain ⟨z, hzU, hzT⟩ := hUT
  have key : ∀ k : ℕ, 0 < k → k < 5 → (k : ZMod n) ≠ 0 := fun k h0 h5 e =>
    Necklace.add_natCast_ne h0 (h5.trans_le hn) (0 : ZMod n) (by rw [e, add_zero])
  rcases N.eq_or_adjacent ⟨p z, U.proj_mem hzU, T.proj_mem hzT⟩ with e | e | e <;>
    rcases hV with h | h <;> rw [h] at hT hU
  · exact key 3 (by omega) (by omega) (by push_cast; linear_combination e + hU - hT)
  · exact key 3 (by omega) (by omega) (by push_cast; linear_combination hT - e - hU)
  · exact key 2 two_pos (by omega) (by push_cast; linear_combination e + hU - hT)
  · exact key 4 (by omega) (by omega) (by push_cast; linear_combination hT - e - hU)
  · exact key 4 (by omega) (by omega) (by push_cast; linear_combination hU - hT - e)
  · exact key 2 two_pos (by omega) (by push_cast; linear_combination e - hU + hT)

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- A deck transformation fixing a wall shifts its line by whole turns. -/
theorem exists_shift (hp : IsCoveringMap p) {c : deckTransformations p}
    {D : (N.family hp).Wall} (hD : moveWall c D = D) {L : ℝ → E} (hL : Continuous L)
    (hLp : ∀ s, p (L s) = N.band D.1.1 (s, 0)) (hr : range L = D.1.2) :
    ∃ m : ℤ, ∀ s, c • L s = L (s + m) := by
  obtain ⟨w, hw⟩ : c • L 0 ∈ range L := by
    rw [hr]
    have := smul_mem_moveWall (F := N.family hp) c (show L 0 ∈ D.1.2 from hr ▸ mem_range_self 0)
    rwa [hD] at this
  have hproj : N.band D.1.1 (w, 0) = N.band D.1.1 (0, 0) := by rw [← hLp, ← hLp, hw]; exact c.2 _
  obtain ⟨-, m', hm'⟩ := (N.isAnnularBand D.1.1).injective_mod _ _ hproj
  simp only at hm'
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, w = m := ⟨-m', by push_cast; linarith⟩
  exact ⟨m, congrFun
    (hp.eq_of_comp_eq (g₁ := fun s => c • L s) (g₂ := fun s => L (s + m))
      (c.1.continuous.comp hL) (hL.comp (continuous_id.add continuous_const))
      (funext fun s => show p (c.1 (L s)) = p (L (s + m)) by
        rw [c.2, hLp, hLp, (N.isAnnularBand _).apply_add_int]) 0
      (show c • L 0 = L (0 + m) by rw [zero_add, hw]))⟩

/-- A wall through a point of a line of an invariant wall meets every other invariant wall. -/
theorem nonempty_inter_of_invariant [NeZero n] {c : deckTransformations p} (hc : c ≠ 1)
    {D D' V : (N.family hp).Wall} (hD : moveWall c D = D) (hD' : moveWall c D' = D')
    (hVD : V.1.1 ≠ D.1.1) {L : ℝ → E} (hL : Continuous L)
    (hLp : ∀ s, p (L s) = N.band D.1.1 (s, 0)) (hr : range L = D.1.2) {u : ℝ}
    (hu : L u ∈ V.1.2) : (D'.1.2 ∩ V.1.2).Nonempty := by
  obtain ⟨m, hper⟩ := exists_shift hp hD hL hLp hr
  have hm0 : m ≠ 0 := fun e => hc (eq_one_of_smul_eq hp
    (show c • L u = L u by rw [hper, e, Int.cast_zero, add_zero]))
  set f : ℝ → E := fun t => L (u + m * t) with hf
  have hfstep : ∀ t, f (t + 1) = c • f t := fun t => by
    simp only [hf]; rw [hper]; congr 1; ring
  have hf0 : f 0 = L u := by simp [hf]
  have hW : ∀ l : ℤ, l ≠ 0 → c ^ l • L u ∉ V.1.2 := fun l hl hmem => by
    rw [← hf0, ← deckTransformations_apply_add_int c hfstep, zero_add] at hmem
    have h := Necklace.eq_of_line_mem hLp hL hVD hmem hu
    have : ((m * l : ℤ) : ℝ) = 0 := by push_cast; linarith
    exact mul_ne_zero hm0 hl (by exact_mod_cast this)
  obtain ⟨y, hy⟩ := exists_mem_wall D'
  obtain ⟨K, hK⟩ := ((TwoSidedFamily.finite_setOf_side_ne (F := N.family hp) c V hu hW
    (L u) y).image Int.natAbs).bddAbove
  have hy' : ∀ l : ℤ, c ^ l • y ∈ D'.1.2 := fun l => by
    have := smul_mem_moveWall (F := N.family hp) (c ^ l) hy
    rwa [show moveWall (c ^ l) D' = D' from MulAction.mem_stabilizer_iff.1
      (zpow_mem (K := MulAction.stabilizer (deckTransformations p) D') (x := c)
        (MulAction.mem_stabilizer_iff.2 hD') l)] at this
  have hfar : ∀ l : ℤ, K < l.natAbs → (N.family hp).configuration.side V (L (u + m * l)) =
      (N.family hp).configuration.side V (c ^ l • y) := fun l hl => by
    by_contra hne
    rw [show L (u + m * l) = c ^ l • L u by
      rw [← hf0, ← deckTransformations_apply_add_int c hfstep, zero_add]] at hne
    exact absurd (hK ⟨l, hne, rfl⟩) (by omega)
  by_contra hno
  have hsame := side_eq_on (D := V) D'.isPreconnected (fun z hz hz' => hno ⟨z, hz, hz'⟩)
    (hy' ((K : ℤ) + 1)) (hy' (-((K : ℤ) + 1)))
  rw [← hfar _ (by omega), ← hfar _ (by omega)] at hsame
  have hK0 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  rcases lt_or_gt_of_ne hm0 with hlt | hlt
  · have hm' : (m : ℝ) < 0 := by exact_mod_cast hlt
    exact Necklace.side_line_ne hLp hL hVD hu (by push_cast; nlinarith)
      (by push_cast; nlinarith) hsame
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hlt
    exact Necklace.side_line_ne hLp hL hVD hu (by push_cast; nlinarith)
      (by push_cast; nlinarith) hsame.symm

/-- **No two disjoint invariant walls.** -/
theorem false_of_disjoint_invariant (hn : 5 ≤ n) {c : deckTransformations p} (hc : c ≠ 1)
    {D D' : (N.family hp).Wall} (hd : Disjoint D.1.2 D'.1.2) (hD : moveWall c D = D)
    (hD' : moveWall c D' = D') : False := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨L, hL, hLp, hr⟩ := exists_line D
  obtain ⟨V₀, hV₀, h₀⟩ := TwoSidedFamily.exists_wall (F := N.family hp) (y := L 0)
    (i := D.1.1 - 1) (show p (L 0) ∈ N.core (D.1.1 - 1) by
      simpa using Necklace.line_proj_mem_nbr hLp false 0)
  obtain ⟨V₁, hV₁, h₁⟩ := TwoSidedFamily.exists_wall (F := N.family hp) (y := L (1 / 2))
    (i := D.1.1 + 1) (show p (L (1 / 2)) ∈ N.core (D.1.1 + 1) by
      simpa using Necklace.line_proj_mem_nbr hLp true 0)
  have hn₀ : V₀.1.1 ≠ D.1.1 := hV₀ ▸ N.nbr_ne D.1.1 false
  have hn₁ : V₁.1.1 ≠ D.1.1 := hV₁ ▸ N.nbr_ne D.1.1 true
  refine false_of_rectangle hn hd (disjoint_left.2 fun z hz hz' => ?_)
    ⟨_, hr ▸ mem_range_self _, h₀⟩ (nonempty_inter_of_invariant hc hD hD' hn₀ hL hLp hr h₀)
    ⟨_, hr ▸ mem_range_self _, h₁⟩ (nonempty_inter_of_invariant hc hD hD' hn₁ hL hLp hr h₁)
  exact disjoint_left.1 (N.disjoint_nbr D.1.1) (hV₀ ▸ V₀.proj_mem hz) (hV₁ ▸ V₁.proj_mem hz')

/-- **One invariant wall.**  A deck transformation other than the identity fixes at most one wall
over each circle. -/
theorem wall_eq_of_smul_eq (hn : 5 ≤ n) {c : deckTransformations p} (hc : c ≠ 1)
    {D D' : (N.family hp).Wall} (hs : D.1.1 = D'.1.1) (hD : moveWall c D = D)
    (hD' : moveWall c D' = D') : D = D' :=
  by_contra fun hne => false_of_disjoint_invariant hn hc (disjoint_of_sort_eq hs hne) hD hD'

/-- A short path across a wall meeting no other, away from the vertices. -/
theorem exists_transversal (D : (N.family hp).Wall) {L : ℝ → E}
    (hLp : ∀ s, p (L s) = N.band D.1.1 (s, 0)) (hr : range L = D.1.2) {s : ℝ}
    (hs : Real.sin (2 * π * s) ≠ 0) : ∃ u v : Place N p,
      placeSide N hp D u ≠ placeSide N hp D v ∧
        ∀ U, U ≠ D → placeSide N hp U u = placeSide N hp U v := by
  obtain ⟨γ, ⟨hγ0, hγp⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨fun t : ℝ => N.band D.1.1 (s, t),
      (N.isAnnularBand _).contMDiff.continuous.comp (by fun_prop)⟩ (0 : ℝ) (L s) (hLp s)
  have hγp' : ∀ t, p (γ t) = N.band D.1.1 (s, t) := congrFun hγp
  have hcore : ∀ t j, p (γ t) ∈ N.core j → t = 0 ∧ j = D.1.1 := fun t j h => by
    rw [hγp'] at h
    rcases N.mem_band_iff.1 h with h | ⟨⟨k, rfl⟩, -⟩ | ⟨⟨k, rfl⟩, -⟩
    · exact h
    · exact absurd (Necklace.sin_two_pi_mul_eq_zero_iff.2 ⟨k, .inl rfl⟩) hs
    · exact absurd (Necklace.sin_two_pi_mul_eq_zero_iff.2 ⟨k, .inr rfl⟩) hs
  have hD : γ 0 ∈ D.1.2 := hγ0 ▸ hr ▸ mem_range_self s
  have hoff : ∀ t : ℝ, t ≠ 0 → p (γ t) ∉ N.graph := fun t ht h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact ht (hcore t j hj).1
  have hflip : ∀ᶠ t in 𝓝 (0 : ℝ),
      (N.family hp).configuration.side D (γ t) = decide (0 < t) := by
    filter_upwards [γ.continuous.continuousAt.eventually (Necklace.eventually_side_wall hD)]
      with t ht
    rw [ht, hγp']
    refine decide_eq_decide.2 ?_
    rw [← sign_eq_one_iff, N.sign_height, sign_eq_one_iff]
  refine ⟨⟨γ (-1), hoff _ (by norm_num)⟩, ⟨γ 1, hoff _ one_ne_zero⟩, ?_, fun U hU => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := ((hflip.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num))).exists
    obtain ⟨b, hb, hb'⟩ := ((hflip.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
    have h1 := TwoSidedFamily.side_eq_of_isPreconnected (D := D) γ.continuous
      (isPreconnected_Iio (a := (0 : ℝ))) (fun t ht h => hoff t (ne_of_lt ht)
        (mem_iUnion.2 ⟨_, D.proj_mem h⟩))
      (show (-1 : ℝ) ∈ Iio 0 by norm_num) (show a ∈ Iio (0 : ℝ) from ha'.2)
    have h2 := TwoSidedFamily.side_eq_of_isPreconnected (D := D) γ.continuous
      (isPreconnected_Ioi (a := (0 : ℝ))) (fun t ht h => hoff t (ne_of_gt ht)
        (mem_iUnion.2 ⟨_, D.proj_mem h⟩))
      (show (1 : ℝ) ∈ Ioi 0 by norm_num) (show b ∈ Ioi (0 : ℝ) from hb'.1)
    show (N.family hp).configuration.side D (γ (-1)) ≠ (N.family hp).configuration.side D (γ 1)
    rw [h1, h2, ha, hb, decide_eq_false (not_lt.2 ha'.2.le), decide_eq_true hb'.1]
    exact Bool.false_ne_true
  · refine TwoSidedFamily.side_eq_of_isPreconnected (D := U) γ.continuous isPreconnected_univ
      (fun t _ h => ?_) (mem_univ (-1)) (mem_univ 1)
    obtain ⟨rfl, hj⟩ := hcore t U.1.1 (U.proj_mem h)
    exact hU (TwoSidedFamily.Wall.eq_of_mem hj h hD)

variable (N hp) in
/-- **The walls over a necklace of five circles or more form a hyperbolic wall space.** -/
theorem isHyperbolic_walls (hn : 5 ≤ n) :
    WallSpace.IsHyperbolic (deckTransformations p) (placeSide N hp) fun D => D.1.1 where
  side_smul g D v := side_smul (F := N.family hp) g (D := D) (x := v.1) (place_notMem v D)
  sort_smul _ _ := rfl
  finite i x y := by
    have : NeZero n := ⟨by omega⟩
    exact (finite_setOf_side_ne_points x.1 y.1).subset fun D hD => hD.2
  thin D := by
    obtain ⟨L, -, hLp, hr⟩ := exists_line D
    exact exists_transversal D hLp hr (s := 1 / 4) (by
      rw [show 2 * π * (1 / 4 : ℝ) = π / 2 by ring, Real.sin_pi_div_two]
      exact one_ne_zero)
  not_cross U V h := by
    by_cases e : U = V
    · subst e
      intro hc
      obtain ⟨v, hv, hv'⟩ := hc true false
      exact Bool.noConfusion (hv.symm.trans hv')
    · exact not_cross_of_disjoint (disjoint_of_sort_eq h e)
  no_rectangle U U' T T' hs ht hU hT h1 h2 h3 h4 := by
    have key : ∀ {A B : (N.family hp).Wall}, WallSpace.Cross (placeSide N hp) A B →
        (A.1.2 ∩ B.1.2).Nonempty := fun {A B} h =>
      not_disjoint_iff_nonempty_inter.1 fun hd => not_cross_of_disjoint hd h
    exact false_of_rectangle hn (disjoint_of_sort_eq hs hU) (disjoint_of_sort_eq ht hT)
      (key h1) (key h3) (key h2) (key h4)

end NormalSurfaces.Conjugacy

end
