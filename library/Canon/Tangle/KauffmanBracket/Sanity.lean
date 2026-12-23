/-
Tests for the Kauffman bracket of tangle diagrams.
-/
import Canon.Tangle.KauffmanBracket
import Canon.Lemmas.Tangle.ExampleCodes
import Canon.Lemmas.Tangle.LinkCode
import Canon.Lemmas.Tangle.LinkBracket
import Canon.Lemmas.Tangle.PlanarResolve
import Canon.Lemmas.Diagram.SwitchCount
import Canon.Lemmas.Diagram.DetachSmooth
import Canon.LinkPoly.UnnormalizedJones
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Basic

/-!
# Tests for the Kauffman bracket of tangle diagrams

Resolutions, their pairings and closed curves, the bracket and the normalised bracket are computed
on the example codes of `Canon.Lemmas.Tangle.ExampleCodes`, and on the braid of three strands
before and after a third move.
-/

namespace TangleB

namespace PD

open Example LaurentPolynomial

variable {a b : ℕ}

/-! ### Resolutions of a crossing -/

/-- At a crossing whose strand through the ends `1` and `3` is in front, the `0`-resolution joins
the end `1` to the end `0` and the end `3` to the end `2`; the `1`-resolution joins `1` to `2` and
`3` to `0`. -/
theorem smooth_crossing_true :
    (crossing true).smooth (fun _ => false) (0, 1) = (0, 0) ∧
      (crossing true).smooth (fun _ => false) (0, 3) = (0, 2) ∧
      (crossing true).smooth (fun _ => true) (0, 1) = (0, 2) ∧
      (crossing true).smooth (fun _ => true) (0, 3) = (0, 0) := by
  decide

/-- At a crossing whose strand through the ends `0` and `2` is in front, the `0`-resolution joins
the end `0` to the end `3` and the end `2` to the end `1`. -/
theorem smooth_crossing_false :
    (crossing false).smooth (fun _ => false) (0, 0) = (0, 3) ∧
      (crossing false).smooth (fun _ => false) (0, 2) = (0, 1) ∧
      (crossing false).smooth (fun _ => true) (0, 0) = (0, 1) ∧
      (crossing false).smooth (fun _ => true) (0, 2) = (0, 3) := by
  decide

/-- The arcs of a resolution pair the four ends at each crossing: joining twice returns to the
same end. -/
theorem smooth_smooth (D : PD a b) (s : D.State) (x : D.Crossing × ZMod 4) :
    D.smooth s (D.smooth s x) = x := by
  obtain ⟨c, i⟩ := x
  have h : ∀ (i : ZMod 4) (v t : Bool),
      (if (decide (i = 1 ∨ i = 3) == v) = t then
        (if (decide (i + 1 = 1 ∨ i + 1 = 3) == v) = t then i + 1 + 1 else i + 1 - 1)
      else (if (decide (i - 1 = 1 ∨ i - 1 = 3) == v) = t then i - 1 + 1 else i - 1 - 1)) = i := by
    decide
  have h' := h i (D.oddOver c) (s c)
  unfold smooth isOver
  by_cases hc : (decide (i = 1 ∨ i = 3) == D.oddOver c) = s c
  · rw [if_pos hc] at h'
    simp only [hc, if_true]
    by_cases hc' : (decide (i + 1 = 1 ∨ i + 1 = 3) == D.oddOver c) = s c
    · rw [if_pos hc'] at h'
      simp only [hc', if_true, h']
    · rw [if_neg hc'] at h'
      simp only [hc', if_false, h']
  · rw [if_neg hc] at h'
    simp only [hc, if_false]
    by_cases hc' : (decide (i - 1 = 1 ∨ i - 1 = 3) == D.oddOver c) = s c
    · rw [if_pos hc'] at h'
      simp only [hc', if_true, h']
    · rw [if_neg hc'] at h'
      simp only [hc', if_false, h']

/-- The arcs of a resolution join neighbouring ends at a crossing: an end is joined to an end of
the other strand through the same crossing. -/
theorem smooth_fst_and_isOver (D : PD a b) (s : D.State) (x : D.Crossing × ZMod 4) :
    (D.smooth s x).1 = x.1 ∧ D.isOver (D.smooth s x) = !D.isOver x := by
  obtain ⟨c, i⟩ := x
  have h : ∀ (i : ZMod 4) (v : Bool),
      (decide (i + 1 = 1 ∨ i + 1 = 3) == v) = !(decide (i = 1 ∨ i = 3) == v) ∧
      (decide (i - 1 = 1 ∨ i - 1 = 3) == v) = !(decide (i = 1 ∨ i = 3) == v) := by decide
  unfold smooth isOver
  by_cases hc : (decide (i = 1 ∨ i = 3) == D.oddOver c) = s c
  · simp only [hc, if_true, true_and]
    exact hc ▸ (h i (D.oddOver c)).1
  · simp only [hc, if_false, true_and]
    exact (h i (D.oddOver c)).2

/-- The two resolutions of a crossing differ: they join an end to different ends. -/
theorem smooth_ne_of_ne (D : PD a b) (s t : D.State) (x : D.Crossing × ZMod 4) (h : s x.1 ≠ t x.1) :
    D.smooth s x ≠ D.smooth t x := by
  obtain ⟨c, i⟩ := x
  have h4 : ∀ i : ZMod 4, i + 1 ≠ i - 1 := by decide
  have e1 : D.smooth s (c, i) = if D.isOver (c, i) = s c then (c, i + 1) else (c, i - 1) := rfl
  have e2 : D.smooth t (c, i) = if D.isOver (c, i) = t c then (c, i + 1) else (c, i - 1) := rfl
  rw [e1, e2]
  by_cases hc : D.isOver (c, i) = s c
  · have hc' : ¬ D.isOver (c, i) = t c := fun e => h (hc.symm.trans e)
    rw [if_pos hc, if_neg hc']
    exact fun e => h4 i (congrArg Prod.snd e)
  · have hc' : D.isOver (c, i) = t c := by
      revert hc h
      cases D.isOver (c, i) <;> cases s c <;> cases t c <;> simp
    rw [if_neg hc, if_pos hc']
    exact fun e => h4 i (congrArg Prod.snd e).symm

/-- A diagram with `k` crossings has `2 ^ k` resolutions. -/
theorem card_state (D : PD a b) : Fintype.card D.State = 2 ^ D.numCrossings := by
  simp [State, Crossing]

/-! ### Pairings and closed curves of resolutions -/

/-- The `0`-resolution of the crossing with the strand from the lower left to the upper right in
front joins each bottom end point to the top end point above it; its `1`-resolution joins the two
bottom end points, and the two top end points. -/
theorem partner_crossing_true :
    (crossing true).partner (fun _ => false) = TemperleyLiebB.idPartner 2 ∧
      (crossing true).partner (fun _ => true) (Sum.inl 0) = Sum.inl 1 ∧
      (crossing true).partner (fun _ => true) (Sum.inr 0) = Sum.inr 1 := by
  decide

/-- For the crossing with the other strand in front the two resolutions change their roles. -/
theorem partner_crossing_false :
    (crossing false).partner (fun _ => true) = TemperleyLiebB.idPartner 2 ∧
      (crossing false).partner (fun _ => false) (Sum.inl 0) = Sum.inl 1 ∧
      (crossing false).partner (fun _ => false) (Sum.inr 0) = Sum.inr 1 := by
  decide

/-- No resolution of one crossing has a closed curve. -/
theorem numCircles_crossing : ∀ ov s, (crossing ov).numCircles s = 0 := by
  decide

/-- Every resolution of the curl joins the bottom end point to the top end point.  For the
positive curl the `0`-resolution cuts off a closed curve and the `1`-resolution does not; for the
negative curl it is the other way round. -/
theorem resolve_curl :
    (∀ ov s, (curl ov).partner s = TemperleyLiebB.idPartner 1) ∧
      (curl true).numCircles (fun _ => false) = 1 ∧ (curl true).numCircles (fun _ => true) = 0 ∧
      (curl false).numCircles (fun _ => false) = 0 ∧
      (curl false).numCircles (fun _ => true) = 1 := by
  decide

/-- The resolutions of two strands that cross twice: one of the four joins each bottom end point
to the top end point above it, the other three join the two bottom end points; one of these
three has a closed curve between the two crossings. -/
theorem resolve_bigon :
    (∀ s, bigon.partner s = if s = ![false, true] then TemperleyLiebB.idPartner 2
      else (crossing true).partner fun _ => true) ∧
      ∀ s, bigon.numCircles s = if s = ![true, false] then 1 else 0 := by
  decide

/-- The resolutions of the diagram of the Hopf link: two closed curves if both crossings are
resolved in the same way, one otherwise. -/
theorem numCircles_hopf : ∀ s, hopf.numCircles s = if s 0 = s 1 then 2 else 1 := by
  decide

/-- A diagram without crossings has one resolution; its closed curves are the closed components
of the diagram. -/
theorem numCircles_circles (k : ℕ) (s : (circles k).State) : (circles k).numCircles s = k :=
  rfl

/-- Two disjoint closed curves without crossings are the two closed curves of the only
resolution. -/
theorem numCircles_circles_two : (circles 2).numCircles (fun c => c.elim0) = 2 := by
  decide

/-- The only resolution of vertical strands joins each bottom end point to the top end point
above it. -/
theorem partner_strands (n : ℕ) (s : (strands n).State) :
    (strands n).partner s = TemperleyLiebB.idPartner n := by
  funext p
  cases p <;> rfl

/-- The curves of every resolution of these diagrams pair the end points without crossing each
other. -/
theorem isDiagram_partner :
    (∀ ov s, TemperleyLiebB.IsDiagram ((crossing ov).partner s)) ∧
      (∀ ov s, TemperleyLiebB.IsDiagram ((curl ov).partner s)) ∧
      (∀ s, TemperleyLiebB.IsDiagram (bigon.partner s)) ∧
      ∀ s, TemperleyLiebB.IsDiagram (hopf.partner s) := by
  decide

/-- The curves of every resolution of a diagram code pair the end points without crossing each
other: the diagram is drawn in the strip. -/
theorem isDiagram_partner_of_code (D : PD a b) (s : D.State) :
    TemperleyLiebB.IsDiagram (D.partner s) :=
  D.partner_isDiagram s

/-! ### The pairing of the end points is never a default value -/

section

open TemperleyLiebB

/-- Joining two different points of a pairing without fixed points at these two points gives a
pairing again, in which these two points have become fixed points and no others. -/
theorem splice_involutive_and_fixed {W : Type*} [DecidableEq W] (σ : W → W) (y y' : W)
    (hσ : ∀ w, σ (σ w) = w) (hy : σ y ≠ y) (hy' : σ y' ≠ y') (hne : y ≠ y') :
    (∀ w, splice σ y y' (splice σ y y' w) = w) ∧
      ∀ w, splice σ y y' w = w ↔ (σ w = w ∨ w = y ∨ w = y') := by
  have inj : ∀ u v, σ u = σ v → u = v := fun u v h => by rw [← hσ u, ← hσ v, h]
  refine ⟨fun w => ?_, fun w => ?_⟩
  · by_cases h1 : w = y ∨ w = y'
    · have e : splice σ y y' w = w := by unfold splice; rw [if_pos h1]
      rw [e, e]
    · have hw1 : w ≠ y := fun e => h1 (Or.inl e)
      have hw2 : w ≠ y' := fun e => h1 (Or.inr e)
      by_cases h2 : σ w = y
      · have e : splice σ y y' w = σ y' := by unfold splice; rw [if_neg h1, if_pos h2]
        have n1 : σ y' ≠ y := fun h => hw2 (inj _ _ (h2.trans h.symm))
        have n2 : ¬ (σ y' = y ∨ σ y' = y') := fun h => h.elim n1 hy'
        have n3 : σ (σ y') ≠ y := by rw [hσ]; exact fun h => hne h.symm
        rw [e]
        unfold splice
        rw [if_neg n2, if_neg n3, if_pos (hσ y'), ← h2, hσ]
      · by_cases h3 : σ w = y'
        · have e : splice σ y y' w = σ y := by unfold splice; rw [if_neg h1, if_neg h2, if_pos h3]
          have n1 : σ y ≠ y' := fun h => hw1 (inj _ _ (by rw [h3, ← h]))
          have n2 : ¬ (σ y = y ∨ σ y = y') := fun h => h.elim hy n1
          rw [e]
          unfold splice
          rw [if_neg n2, if_pos (hσ y), ← h3, hσ]
        · have e : splice σ y y' w = σ w := by
            unfold splice; rw [if_neg h1, if_neg h2, if_neg h3]
          have n2 : ¬ (σ w = y ∨ σ w = y') := fun h => h.elim h2 h3
          have n3 : σ (σ w) ≠ y := by rw [hσ]; exact hw1
          have n4 : σ (σ w) ≠ y' := by rw [hσ]; exact hw2
          rw [e]
          unfold splice
          rw [if_neg n2, if_neg n3, if_neg n4, hσ]
  · by_cases h1 : w = y ∨ w = y'
    · have e : splice σ y y' w = w := by unfold splice; rw [if_pos h1]
      exact ⟨fun _ => Or.inr h1, fun _ => e⟩
    · have hw1 : w ≠ y := fun e => h1 (Or.inl e)
      have hw2 : w ≠ y' := fun e => h1 (Or.inr e)
      by_cases h2 : σ w = y
      · have e : splice σ y y' w = σ y' := by unfold splice; rw [if_neg h1, if_pos h2]
        rw [e]
        constructor
        · intro h
          have : y' = σ w := by rw [← h, hσ]
          exact absurd (h2.symm.trans this.symm) hne
        · rintro (h | h | h)
          · exact absurd (h2.symm.trans h) (fun e => hw1 e.symm)
          · exact absurd h hw1
          · exact absurd h hw2
      · by_cases h3 : σ w = y'
        · have e : splice σ y y' w = σ y := by unfold splice; rw [if_neg h1, if_neg h2, if_pos h3]
          rw [e]
          constructor
          · intro h
            have : y = σ w := by rw [← h, hσ]
            exact absurd (this.trans h3) hne
          · rintro (h | h | h)
            · exact absurd (h3.symm.trans h) (fun e => hw2 e.symm)
            · exact absurd h hw1
            · exact absurd h hw2
        · have e : splice σ y y' w = σ w := by
            unfold splice; rw [if_neg h1, if_neg h2, if_neg h3]
          rw [e]
          exact ⟨fun h => Or.inl h, fun h => h.elim id fun h' => absurd h' h1⟩

/-- Joining, one pair after the other, pairwise different points that are not fixed points of a
pairing gives a pairing whose fixed points are the old ones and the points that were joined. -/
theorem foldl_joinStep_involutive_and_fixed {W : Type*} [DecidableEq W] (L : List (W × W)) :
    ∀ (σ : W → W) (n : ℕ), (∀ w, σ (σ w) = w) →
      (L.flatMap fun y => [y.1, y.2]).Nodup → (∀ y ∈ L, σ y.1 ≠ y.1 ∧ σ y.2 ≠ y.2) →
      (∀ w, (L.foldl joinStep (σ, n)).1 ((L.foldl joinStep (σ, n)).1 w) = w) ∧
        ∀ w, (L.foldl joinStep (σ, n)).1 w = w ↔ (σ w = w ∨ ∃ y ∈ L, w = y.1 ∨ w = y.2) := by
  induction L with
  | nil =>
    intro σ n hσ _ _
    exact ⟨hσ, fun w => ⟨fun h => Or.inl h, fun h => h.elim id fun ⟨y, hy, _⟩ => by cases hy⟩⟩
  | cons y L ih =>
    intro σ n hσ hL hfix
    rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append,
      List.nodup_cons, List.nodup_cons] at hL
    obtain ⟨hy1, hy2, hL⟩ := hL
    have hne : y.1 ≠ y.2 := fun h => hy1 (by rw [h]; exact List.mem_cons_self)
    obtain ⟨hinv, hfixed⟩ := splice_involutive_and_fixed σ y.1 y.2 hσ
      (hfix y List.mem_cons_self).1 (hfix y List.mem_cons_self).2 hne
    have hmem : ∀ z ∈ L, z.1 ∈ (L.flatMap fun y => [y.1, y.2]) ∧
        z.2 ∈ (L.flatMap fun y => [y.1, y.2]) := fun z hz =>
      ⟨List.mem_flatMap.2 ⟨z, hz, List.mem_cons_self⟩,
        List.mem_flatMap.2 ⟨z, hz, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩
    have hfix' : ∀ z ∈ L, splice σ y.1 y.2 z.1 ≠ z.1 ∧ splice σ y.1 y.2 z.2 ≠ z.2 := by
      intro z hz
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases (hfixed z.1).1 h with h | h | h
        · exact (hfix z (List.mem_cons_of_mem _ hz)).1 h
        · exact hy1 (List.mem_cons_of_mem _ (h ▸ (hmem z hz).1))
        · exact hy2 (h ▸ (hmem z hz).1)
      · rcases (hfixed z.2).1 h with h | h | h
        · exact (hfix z (List.mem_cons_of_mem _ hz)).2 h
        · exact hy1 (List.mem_cons_of_mem _ (h ▸ (hmem z hz).2))
        · exact hy2 (h ▸ (hmem z hz).2)
    obtain ⟨h1, h2⟩ := ih (splice σ y.1 y.2) (if σ y.1 = y.2 then n + 1 else n) hinv hL hfix'
    rw [List.foldl_cons]
    refine ⟨h1, fun w => ?_⟩
    rw [show joinStep (σ, n) y = (splice σ y.1 y.2, if σ y.1 = y.2 then n + 1 else n) from rfl,
      h2 w, hfixed w]
    constructor
    · rintro ((h | h) | ⟨z, hz, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨y, List.mem_cons_self, h⟩
      · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, h⟩
    · rintro (h | ⟨z, hz, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨z, hz, h⟩

/-- The curves of a resolution of any code pair the end points: the curve that starts at an end
point ends at another end point, never at a crossing, and followed from there it returns.  So
the value given to `TangleB.PD.partner` for a curve that would end at a crossing is never
used. -/
theorem resolve_inr_eq_inr_partner (D : PD a b) (s : D.State) (p : Fin a ⊕ Fin b) :
    (D.resolve s).1 (Sum.inr p) = Sum.inr (D.partner s p) ∧ D.partner s p ≠ p ∧
      D.partner s (D.partner s p) = p := by
  have h4 : ∀ i : ZMod 4, i + 1 ≠ i ∧ i - 1 ≠ i ∧ i + 1 ≠ i + 2 ∧ i - 1 ≠ i + 2 := by decide
  have hsm : ∀ (c : D.Crossing) (i : ZMod 4),
      D.smooth s (c, i) = (c, i + 1) ∨ D.smooth s (c, i) = (c, i - 1) := by
    intro c i
    unfold smooth
    by_cases h : D.isOver (c, i) = s c
    · exact Or.inl (if_pos h)
    · exact Or.inr (if_neg h)
  have hsne : ∀ (c : D.Crossing) (i : ZMod 4),
      D.smooth s (c, i) ≠ (c, i) ∧ D.smooth s (c, i) ≠ (c, i + 2) := by
    intro c i
    rcases hsm c i with h | h <;> rw [h]
    · exact ⟨fun e => (h4 i).1 (congrArg Prod.snd e), fun e => (h4 i).2.2.1 (congrArg Prod.snd e)⟩
    · exact ⟨fun e => (h4 i).2.1 (congrArg Prod.snd e), fun e => (h4 i).2.2.2 (congrArg Prod.snd e)⟩
  have hinj : ∀ x y, D.smooth s x = D.smooth s y → x = y := fun x y h => by
    rw [← smooth_smooth D s x, ← smooth_smooth D s y, h]
  -- the ends that are joined
  have hflat : ((D.joins s).flatMap fun y => [y.1, y.2]) =
      (List.finRange D.numCrossings).flatMap fun c =>
        [(Sum.inl (c, 0) : D.Dart), Sum.inl (D.smooth s (c, 0)), Sum.inl (c, 2),
          Sum.inl (D.smooth s (c, 2))] := by
    unfold joins
    rw [List.flatMap_assoc]
    rfl
  have hnd : ((D.joins s).flatMap fun y => [y.1, y.2]).Nodup := by
    rw [hflat, List.nodup_flatMap]
    constructor
    · intro c _
      have h02 : (0 : ZMod 4) ≠ 2 := by decide
      have e02 : ((c, 0) : D.Crossing × ZMod 4) ≠ (c, 2) := fun e => h02 (congrArg Prod.snd e)
      have n1 := (hsne c 0).1
      have n2 := (hsne c 0).2
      have n3 := (hsne c 2).1
      have n4 := (hsne c 2).2
      rw [show (0 : ZMod 4) + 2 = 2 from rfl] at n2
      rw [show (2 : ZMod 4) + 2 = 0 from rfl] at n4
      have n5 : D.smooth s (c, 0) ≠ D.smooth s (c, 2) := fun e => e02 (hinj _ _ e)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        Sum.inl.injEq, List.nodup_nil, and_true, not_false_eq_true]
      exact ⟨⟨fun e => n1 e.symm, e02, fun e => n4 e.symm⟩, ⟨n2, n5⟩, fun e => n3 e.symm⟩
    · refine List.Nodup.pairwise_of_forall_ne (List.nodup_finRange _) ?_
      intro c _ c' _ hcc'
      have hfst : ∀ (c : D.Crossing) (x : D.Dart),
          x ∈ [(Sum.inl (c, 0) : D.Dart), Sum.inl (D.smooth s (c, 0)), Sum.inl (c, 2),
            Sum.inl (D.smooth s (c, 2))] → ∃ i, x = Sum.inl (c, i) := by
        intro c x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · rcases hsm c 0 with h | h <;> exact ⟨_, congrArg Sum.inl h⟩
        · exact ⟨2, rfl⟩
        · rcases hsm c 2 with h | h <;> exact ⟨_, congrArg Sum.inl h⟩
      intro x hx hx'
      obtain ⟨i, rfl⟩ := hfst c _ hx
      obtain ⟨j, e⟩ := hfst c' _ hx'
      exact absurd (congrArg Prod.fst (Sum.inl.inj e)) hcc'
  have hall : ∀ x : D.Crossing × ZMod 4, ∃ y ∈ D.joins s,
      (Sum.inl x : D.Dart) = y.1 ∨ (Sum.inl x : D.Dart) = y.2 := by
    have key : ∀ (c : D.Crossing) (i : ZMod 4), i = 0 ∨ i = 2 →
        ∃ y ∈ D.joins s,
          y = ((Sum.inl (c, i) : D.Dart), (Sum.inl (D.smooth s (c, i)) : D.Dart)) := by
      intro c i hi
      refine ⟨_, ?_, rfl⟩
      unfold joins
      rw [List.mem_flatMap]
      refine ⟨c, List.mem_finRange c, ?_⟩
      rcases hi with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
    have h4' : ∀ i : ZMod 4,
        (i = 0 ∨ i = 2) ∨ ((i + 1 = 0 ∨ i + 1 = 2) ∧ (i - 1 = 0 ∨ i - 1 = 2)) := by
      decide
    rintro ⟨c, i⟩
    rcases h4' i with hi | ⟨hi1, hi2⟩
    · obtain ⟨y, hy, rfl⟩ := key c i hi
      exact ⟨_, hy, Or.inl rfl⟩
    · rcases hsm c i with h | h
      · obtain ⟨y, hy, rfl⟩ := key c (i + 1) hi1
        refine ⟨_, hy, Or.inr ?_⟩
        rw [← h, smooth_smooth]
      · obtain ⟨y, hy, rfl⟩ := key c (i - 1) hi2
        refine ⟨_, hy, Or.inr ?_⟩
        rw [← h, smooth_smooth]
  have hinl : ∀ y ∈ D.joins s, ∃ x x', y = ((Sum.inl x : D.Dart), (Sum.inl x' : D.Dart)) := by
    intro y hy
    unfold joins at hy
    rw [List.mem_flatMap] at hy
    obtain ⟨c, _, hy⟩ := hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
  obtain ⟨hinv, hfixed⟩ := foldl_joinStep_involutive_and_fixed (D.joins s) D.edge D.loops
    D.edge_edge hnd fun y _ => ⟨D.edge_ne _, D.edge_ne _⟩
  change (∀ w, (D.resolve s).1 ((D.resolve s).1 w) = w) at hinv
  change (∀ w, (D.resolve s).1 w = w ↔ _) at hfixed
  -- end points are not fixed, ends at crossings are
  have hcross : ∀ x : D.Crossing × ZMod 4, (D.resolve s).1 (Sum.inl x) = Sum.inl x := fun x =>
    (hfixed _).2 (Or.inr (hall x))
  have hend : ∀ q : Fin a ⊕ Fin b, ∃ q', (D.resolve s).1 (Sum.inr q) = Sum.inr q' ∧ q' ≠ q := by
    intro q
    rcases hq : (D.resolve s).1 (Sum.inr q) with x | q'
    · have := hinv (Sum.inr q)
      rw [hq, hcross x] at this
      cases this
    · refine ⟨q', rfl, fun e => ?_⟩
      subst e
      rcases (hfixed _).1 hq with h | ⟨y, hy, h⟩
      · exact D.edge_ne _ h
      · obtain ⟨x, x', rfl⟩ := hinl y hy
        rcases h with h | h <;> cases h
  obtain ⟨q, hq, hqp⟩ := hend p
  have e1 : D.partner s p = q := by
    unfold partner
    rw [hq]
    rfl
  have e2 : D.partner s q = p := by
    unfold partner
    have := hinv (Sum.inr p)
    rw [hq] at this
    rw [this]
    rfl
  rw [e1]
  exact ⟨hq, hqp, e2⟩

end

/-! ### The bracket -/

/-- The crossingless pairing of `1 + 1` points by one vertical arc. -/
def one11 : TemperleyLiebB.Diagram 1 1 :=
  ⟨TemperleyLiebB.idPartner 1, by decide⟩

/-- The crossingless pairing of `2 + 2` points by two vertical arcs. -/
def one22 : TemperleyLiebB.Diagram 2 2 :=
  ⟨TemperleyLiebB.idPartner 2, by decide⟩

/-- The crossingless pairing of `2 + 2` points by an arc joining the two bottom points and an arc
joining the two top points. -/
def cupCap : TemperleyLiebB.Diagram 2 2 :=
  ⟨Sum.map (Equiv.swap 0 1) (Equiv.swap 0 1), by decide⟩

/-- The empty pairing of no points. -/
def empty00 : TemperleyLiebB.Diagram 0 0 :=
  ⟨id, by decide⟩

/-- There are exactly two crossingless pairings of two bottom and two top points. -/
theorem diagram22_cases (τ : TemperleyLiebB.Diagram 2 2) : τ = one22 ∨ τ = cupCap := by
  revert τ; decide

/-- The coefficient of a crossingless pairing `τ` in the bracket: the sum, over the resolutions
whose curves pair the end points as `τ` does, of `(-q⁻¹)` to the number of `1`-resolutions times
`q + q⁻¹` to the number of closed curves. -/
theorem bracket_apply (D : PD a b) (τ : TemperleyLiebB.Diagram a b) :
    D.bracket τ = ∑ s ∈ Finset.univ.filter (fun s : D.State => D.partner s = τ.1),
      (-T (-1)) ^ (Finset.univ.filter fun c => s c = true).card *
        (T 1 + T (-1)) ^ D.numCircles s := by
  classical
  unfold bracket
  rw [Finsupp.finsetSum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : TemperleyLiebB.IsDiagram (D.partner s)
  · rw [dif_pos h, Finsupp.single_apply]
    have e : D.pairing s h = τ ↔ D.partner s = τ.1 :=
      ⟨fun e => by rw [← e]; rfl, fun e => Subtype.ext e⟩
    by_cases h' : D.partner s = τ.1
    · rw [if_pos (e.mpr h'), if_pos h']
    · rw [if_neg (fun x => h' (e.mp x)), if_neg h']
  · rw [dif_neg h, Finsupp.zero_apply, if_neg]
    intro e
    exact h (e ▸ τ.2)

/-- The coefficient of a crossingless pairing `τ` in the bracket, read off the curves of the
resolutions themselves: a resolution contributes when its curve from every end point `p` ends at
the end point `τ p`.  The value that `TangleB.PD.partner` has for a curve ending at a crossing does
not enter, as there is no such curve. -/
theorem bracket_apply_resolve (D : PD a b) (τ : TemperleyLiebB.Diagram a b) :
    D.bracket τ = ∑ s ∈ Finset.univ.filter (fun s : D.State =>
        ∀ p, (D.resolve s).1 (Sum.inr p) = Sum.inr (τ.1 p)),
      (-T (-1)) ^ (Finset.univ.filter fun c => s c = true).card *
        (T 1 + T (-1)) ^ (D.resolve s).2 := by
  classical
  have h : ∀ s : D.State, D.partner s = τ.1 ↔
      ∀ p, (D.resolve s).1 (Sum.inr p) = Sum.inr (τ.1 p) := by
    intro s
    constructor
    · intro e p
      rw [(resolve_inr_eq_inr_partner D s p).1, e]
    · intro e
      funext p
      have hp := (resolve_inr_eq_inr_partner D s p).1
      rw [e p] at hp
      exact (Sum.inr_injective hp).symm
  rw [bracket_apply]
  exact Finset.sum_congr (Finset.filter_congr fun s _ => h s) fun s _ => rfl

/-- In the ring of Laurent polynomials, `q * q⁻¹ = 1`. -/
theorem T_one_mul_T_neg_one : (T 1 : LaurentPolynomial ℤ) * T (-1) = 1 := by
  rw [← T_add]
  exact T_zero

/-- The number of `1`-resolutions of the resolution that is `0` at every crossing. -/
theorem card_true_const_false (D : PD a b) :
    (Finset.univ.filter fun _ : D.Crossing => false = true).card = 0 := by
  simp

/-- The number of `1`-resolutions of the resolution that is `1` at every crossing. -/
theorem card_true_const_true (D : PD a b) :
    (Finset.univ.filter fun _ : D.Crossing => true = true).card = D.numCrossings := by
  simp

/-- The bracket of `n` vertical strands is the identity pairing. -/
theorem bracket_strands (n : ℕ) (τ : TemperleyLiebB.Diagram n n) :
    (strands n).bracket τ = if τ.1 = TemperleyLiebB.idPartner n then 1 else 0 := by
  classical
  rw [bracket_apply]
  have h0 : ∀ s : (strands n).State, s = fun c => c.elim0 := fun s => funext fun c => c.elim0
  by_cases h : τ.1 = TemperleyLiebB.idPartner n
  · rw [if_pos h, Finset.sum_eq_single (fun c => c.elim0)]
    · have hc : (Finset.univ.filter fun c : (strands n).Crossing =>
          (fun c : (strands n).Crossing => c.elim0) c = true) = ∅ := by
        ext c; exact c.elim0
      rw [hc]
      simp [numCircles, resolve, joins]
    · intro s _ hs
      exact absurd (h0 s) hs
    · intro h'
      refine absurd ?_ h'
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (partner_strands n _).trans h.symm⟩
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [Finset.mem_filter] at hs
    exact absurd (hs.2.symm.trans (partner_strands n s)) h

/-- A closed curve has the value `q + q⁻¹`: the bracket of `k` disjoint closed curves is
`(q + q⁻¹) ^ k` times the empty pairing. -/
theorem bracket_circles (k : ℕ) : (circles k).bracket empty00 = (T 1 + T (-1)) ^ k := by
  classical
  rw [bracket_apply, Finset.sum_eq_single (fun c => c.elim0)]
  · have hc : (Finset.univ.filter fun c : (circles k).Crossing =>
        (fun c : (circles k).Crossing => c.elim0) c = true) = ∅ := by
      ext c; exact c.elim0
    rw [hc, numCircles_circles]
    simp
  · intro s _ hs
    exact absurd (funext fun c => c.elim0) hs
  · intro h'
    refine absurd ?_ h'
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, funext fun p => ?_⟩
    rcases p with p | p <;> exact p.elim0

/-- The bracket of a crossing with the strand from the lower left to the upper right in front:
the two vertical arcs, minus `q⁻¹` times the pairing of the two bottom points and the two top
points. -/
theorem bracket_crossing_true :
    (crossing true).bracket one22 = 1 ∧ (crossing true).bracket cupCap = -T (-1) := by
  constructor
  · rw [bracket_apply, show (Finset.univ.filter fun s : (crossing true).State =>
      (crossing true).partner s = one22.1) = {fun _ => false} from by decide, Finset.sum_singleton,
      numCircles_crossing]
    simp
  · rw [bracket_apply, show (Finset.univ.filter fun s : (crossing true).State =>
      (crossing true).partner s = cupCap.1) = {fun _ => true} from by decide, Finset.sum_singleton,
      numCircles_crossing]
    simp

/-- The bracket of a crossing with the strand from the lower right to the upper left in front:
the pairing of the two bottom points and the two top points, minus `q⁻¹` times the two vertical
arcs. -/
theorem bracket_crossing_false :
    (crossing false).bracket one22 = -T (-1) ∧ (crossing false).bracket cupCap = 1 := by
  constructor
  · rw [bracket_apply, show (Finset.univ.filter fun s : (crossing false).State =>
      (crossing false).partner s = one22.1) = {fun _ => true} from by decide, Finset.sum_singleton,
      numCircles_crossing]
    simp
  · rw [bracket_apply, show (Finset.univ.filter fun s : (crossing false).State =>
      (crossing false).partner s = cupCap.1) = {fun _ => false} from by decide,
      Finset.sum_singleton, numCircles_crossing]
    simp

/-- The bracket of a strand with a positive curl is `q` times the strand. -/
theorem bracket_curl_true : (curl true).bracket one11 = T 1 := by
  rw [bracket_apply, show (Finset.univ.filter fun s : (curl true).State =>
    (curl true).partner s = one11.1) = {fun _ => false, fun _ => true} from by decide,
    Finset.sum_pair (by decide), resolve_curl.2.1, resolve_curl.2.2.1]
  simp

/-- The bracket of a strand with a negative curl is `-q⁻²` times the strand. -/
theorem bracket_curl_false : (curl false).bracket one11 = -T (-2) := by
  rw [bracket_apply, show (Finset.univ.filter fun s : (curl false).State =>
    (curl false).partner s = one11.1) = {fun _ => false, fun _ => true} from by decide,
    Finset.sum_pair (by decide), resolve_curl.2.2.2.1, resolve_curl.2.2.2.2]
  have h2 : (T (-2) : LaurentPolynomial ℤ) = T (-1) * T (-1) := by rw [← T_add]; rfl
  rw [card_true_const_false, card_true_const_true, h2]
  linear_combination (-1 : LaurentPolynomial ℤ) * T_one_mul_T_neg_one

/-- No resolution of a diagram code is left out of its bracket: the curves of every resolution
pair the end points without crossing, so the bracket is the sum of the weighted pairings of all
resolutions. -/
theorem bracket_eq_sum (D : PD a b) :
    D.bracket = ∑ s : D.State, Finsupp.single (D.pairing s (isDiagram_partner_of_code D s))
      ((-T (-1)) ^ (Finset.univ.filter fun c => s c = true).card *
        (T 1 + T (-1)) ^ D.numCircles s) :=
  Finset.sum_congr rfl fun s _ => dif_pos (isDiagram_partner_of_code D s)

/-- The bracket of two strands that cross twice, one being in front at both crossings, is `-q⁻¹`
times the two vertical arcs: the three resolutions that join the two bottom end points cancel. -/
theorem bracket_bigon : bigon.bracket one22 = -T (-1) ∧ bigon.bracket cupCap = 0 := by
  constructor
  · rw [bracket_apply, show (Finset.univ.filter fun s : bigon.State =>
      bigon.partner s = one22.1) = {![false, true]} from by decide, Finset.sum_singleton,
      show (Finset.univ.filter fun c : bigon.Crossing => ![false, true] c = true).card = 1
        from by decide,
      show bigon.numCircles ![false, true] = 0 from by decide]
    simp
  · rw [bracket_apply, show (Finset.univ.filter fun s : bigon.State =>
      bigon.partner s = cupCap.1) = {![false, false], ![true, true], ![true, false]} from by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      show (Finset.univ.filter fun c : bigon.Crossing => ![false, false] c = true).card = 0
        from by decide,
      show (Finset.univ.filter fun c : bigon.Crossing => ![true, true] c = true).card = 2
        from by decide,
      show (Finset.univ.filter fun c : bigon.Crossing => ![true, false] c = true).card = 1
        from by decide,
      show bigon.numCircles ![false, false] = 0 from by decide,
      show bigon.numCircles ![true, true] = 0 from by decide,
      show bigon.numCircles ![true, false] = 1 from by decide]
    linear_combination (-1 : LaurentPolynomial ℤ) * T_one_mul_T_neg_one

/-- The bracket of the diagram of the Hopf link is `q² + 1 + q⁻² + q⁻⁴`. -/
theorem bracket_hopf : hopf.bracket empty00 = T 2 + 1 + T (-2) + T (-4) := by
  rw [bracket_apply, show (Finset.univ.filter fun s : hopf.State =>
      hopf.partner s = empty00.1) = {![false, false], ![false, true], ![true, false], ![true, true]}
      from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    show (Finset.univ.filter fun c : hopf.Crossing => ![false, false] c = true).card = 0
      from by decide,
    show (Finset.univ.filter fun c : hopf.Crossing => ![false, true] c = true).card = 1
      from by decide,
    show (Finset.univ.filter fun c : hopf.Crossing => ![true, false] c = true).card = 1
      from by decide,
    show (Finset.univ.filter fun c : hopf.Crossing => ![true, true] c = true).card = 2
      from by decide,
    show hopf.numCircles ![false, false] = 2 from by decide,
    show hopf.numCircles ![false, true] = 1 from by decide,
    show hopf.numCircles ![true, false] = 1 from by decide,
    show hopf.numCircles ![true, true] = 2 from by decide]
  have h2 : (T 2 : LaurentPolynomial ℤ) = T 1 * T 1 := by rw [← T_add]; rfl
  have h2' : (T (-2) : LaurentPolynomial ℤ) = T (-1) * T (-1) := by rw [← T_add]; rfl
  have h4 : (T (-4) : LaurentPolynomial ℤ) = T (-1) * T (-1) * (T (-1) * T (-1)) := by
    rw [← T_add, ← T_add]; rfl
  rw [h2, h2', h4]
  linear_combination (T 1 * T (-1) + 1 + 2 * T (-1) ^ 2 : LaurentPolynomial ℤ) *
    T_one_mul_T_neg_one

/-- Joining pairs of points counts the closed curves on top of those that were there at the
start. -/
theorem foldl_joinStep_add {W : Type*} [DecidableEq W] (L : List (W × W)) (σ : W → W) (n k : ℕ) :
    L.foldl TemperleyLiebB.joinStep (σ, n + k) =
      ((L.foldl TemperleyLiebB.joinStep (σ, n)).1,
        (L.foldl TemperleyLiebB.joinStep (σ, n)).2 + k) := by
  induction L generalizing σ n with
  | nil => rfl
  | cons y L ih =>
    have e : TemperleyLiebB.joinStep (σ, n + k) y =
        ((TemperleyLiebB.joinStep (σ, n) y).1, (TemperleyLiebB.joinStep (σ, n) y).2 + k) := by
      unfold TemperleyLiebB.joinStep
      by_cases h : σ y.1 = y.2
      · simp only [h, if_true]
        congr 1
        omega
      · simp only [h, if_false]
    rw [List.foldl_cons, List.foldl_cons, e, ih]

/-- A closed component without crossings multiplies the bracket by `q + q⁻¹`: the bracket of a
diagram with `k` more such components is `(q + q⁻¹) ^ k` times the bracket of the diagram. -/
theorem bracket_loops_add (D : PD a b) (k : ℕ) :
    ({ D with loops := D.loops + k } : PD a b).bracket =
      (T 1 + T (-1) : LaurentPolynomial ℤ) ^ k • D.bracket := by
  classical
  have hr : ∀ s : D.State, ({ D with loops := D.loops + k } : PD a b).resolve s =
      ((D.resolve s).1, (D.resolve s).2 + k) := fun s => foldl_joinStep_add _ _ _ _
  have hp : ∀ s : D.State, ({ D with loops := D.loops + k } : PD a b).partner s = D.partner s :=
    fun s => by
      funext p
      unfold partner
      rw [hr]
  have hc : ∀ s : D.State, ({ D with loops := D.loops + k } : PD a b).numCircles s =
      D.numCircles s + k := fun s => by
    unfold numCircles
    rw [hr]
  unfold bracket
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : TemperleyLiebB.IsDiagram (D.partner s)
  · have h' : TemperleyLiebB.IsDiagram (({ D with loops := D.loops + k } : PD a b).partner s) := by
      rw [hp]
      exact h
    rw [dif_pos h, dif_pos h', Finsupp.smul_single, hc, smul_eq_mul]
    have e : ({ D with loops := D.loops + k } : PD a b).pairing s h' = D.pairing s h :=
      Subtype.ext (hp s)
    rw [e]
    congr 1
    rw [pow_add]
    ring
  · have h' : ¬ TemperleyLiebB.IsDiagram (({ D with loops := D.loops + k } : PD a b).partner s) := by
      rw [hp]
      exact h
    rw [dif_neg h, dif_neg h', smul_zero]

/-! ### The normalised bracket -/

/-- The value of the two resolutions at the ends of a crossing, in terms of the position of the
end. -/
theorem smooth_const (D : PD a b) (t : Bool) (c : D.Crossing) (i : ZMod 4) :
    D.smooth (fun _ => t) (c, i) =
      (c, if (decide (i = 1 ∨ i = 3) == D.oddOver c) = t then i + 1 else i - 1) := by
  unfold smooth isOver
  by_cases h : (decide (i = 1 ∨ i = 3) == D.oddOver c) = t
  · simp only [h, if_true]
  · simp only [h, if_false]

/-- At every crossing of an oriented diagram exactly one of the two resolutions respects the
orientation, so every crossing is counted either by `x(D)` or by `y(D)`. -/
theorem xCount_add_yCount (D : PD a b) (o : D.Orientation) :
    D.xCount o + D.yCount o = D.numCrossings := by
  classical
  have key : ∀ (g : ZMod 4 → Bool) (ov : Bool), g 2 = !g 0 → g 3 = !g 1 →
      ((∀ i : ZMod 4, g (if (decide (i = 1 ∨ i = 3) == ov) = false then i + 1 else i - 1) = !g i) ↔
        ¬ ∀ i : ZMod 4,
          g (if (decide (i = 1 ∨ i = 3) == ov) = true then i + 1 else i - 1) = !g i) := by
    decide
  have h : ∀ c : D.Crossing,
      (∀ i : ZMod 4, o.out (Sum.inl (D.smooth (fun _ => false) (c, i))) = !o.out (Sum.inl (c, i))) ↔
        ¬ ∀ i : ZMod 4,
          o.out (Sum.inl (D.smooth (fun _ => true) (c, i))) = !o.out (Sum.inl (c, i)) := by
    intro c
    simp only [smooth_const]
    exact key (fun i => o.out (Sum.inl (c, i))) (D.oddOver c) (o.out_opp (c, 0)) (o.out_opp (c, 1))
  unfold xCount yCount
  simp only [h]
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D.Crossing))
    (fun c => ∀ i : ZMod 4,
      o.out (Sum.inl (D.smooth (fun _ => true) (c, i))) = !o.out (Sum.inl (c, i)))
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this

/-- Every crossing of an oriented diagram is counted by exactly one of `x(D)` and `y(D)`: its
`1`-resolution respects the orientation if and only if its `0`-resolution does not.  So
`y(D) = n - x(D)` for a diagram with `n` crossings, and the normalised bracket is
`K(D) = (-1) ^ x(D) * q ^ (3 * x(D) - n) * ⟨D⟩`. -/
theorem normalizedBracket_eq_of_xCount (D : PD a b) (o : D.Orientation) :
    (∀ c : D.Crossing,
      (∀ i : ZMod 4, o.out (Sum.inl (D.smooth (fun _ => true) (c, i))) = !o.out (Sum.inl (c, i))) ↔
        ¬ ∀ i : ZMod 4,
          o.out (Sum.inl (D.smooth (fun _ => false) (c, i))) = !o.out (Sum.inl (c, i))) ∧
      D.normalizedBracket o =
        ((-1 : LaurentPolynomial ℤ) ^ D.xCount o *
          T (3 * (D.xCount o : ℤ) - D.numCrossings)) • D.bracket := by
  have key : ∀ (g : ZMod 4 → Bool) (ov : Bool), g 2 = !g 0 → g 3 = !g 1 →
      ((∀ i : ZMod 4, g (if (decide (i = 1 ∨ i = 3) == ov) = true then i + 1 else i - 1) = !g i) ↔
        ¬ ∀ i : ZMod 4,
          g (if (decide (i = 1 ∨ i = 3) == ov) = false then i + 1 else i - 1) = !g i) := by
    decide
  refine ⟨fun c => ?_, ?_⟩
  · simp only [smooth_const]
    exact key (fun i => o.out (Sum.inl (c, i))) (D.oddOver c) (o.out_opp (c, 0)) (o.out_opp (c, 1))
  · have hxy := xCount_add_yCount D o
    have e : 2 * (D.xCount o : ℤ) - D.yCount o = 3 * (D.xCount o : ℤ) - D.numCrossings := by
      omega
    unfold normalizedBracket
    rw [e]

/-- The crossing of two strands directed upwards is counted by `y(D)` when the strand from the
lower left to the upper right is in front (a positive crossing) and by `x(D)` otherwise.
Reversing one of the two strands exchanges the two cases. -/
theorem count_crossing :
    (crossing true).yCount (crossingOrient true true) = 1 ∧
      (crossing true).xCount (crossingOrient true true) = 0 ∧
      (crossing false).yCount (crossingOrient false true) = 0 ∧
      (crossing false).xCount (crossingOrient false true) = 1 ∧
      (crossing true).xCount (crossingOrient true false) = 1 ∧
      (crossing false).yCount (crossingOrient false false) = 1 := by
  decide

/-- The crossing of the curl is counted by `y(D)` when it is positive and by `x(D)` when it is
negative. -/
theorem count_curl :
    (curl true).yCount (curlUp true) = 1 ∧ (curl true).xCount (curlUp true) = 0 ∧
      (curl false).yCount (curlUp false) = 0 ∧ (curl false).xCount (curlUp false) = 1 := by
  decide

/-- Of the two crossings of a strand pushed over another one, one is counted by `x(D)` and the
other by `y(D)`; both crossings of the diagram of the Hopf link are counted by `y(D)`. -/
theorem count_bigon_hopf :
    bigon.xCount bigonUp = 1 ∧ bigon.yCount bigonUp = 1 ∧
      hopf.xCount hopfUp = 0 ∧ hopf.yCount hopfUp = 2 := by
  decide

/-- The coefficients of the normalised bracket are those of the bracket times
`(-1) ^ x(D) * q ^ (2 * x(D) - y(D))`. -/
theorem normalizedBracket_apply (D : PD a b) (o : D.Orientation) (τ : TemperleyLiebB.Diagram a b) :
    D.normalizedBracket o τ =
      (-1 : LaurentPolynomial ℤ) ^ D.xCount o * T (2 * (D.xCount o : ℤ) - D.yCount o) *
        D.bracket τ := by
  unfold normalizedBracket
  rw [Finsupp.smul_apply, smul_eq_mul]

/-- A curl does not change the normalised bracket: the normalised bracket of a strand with a
curl, positive or negative, is the vertical arc, as for the strand without the curl. -/
theorem normalizedBracket_curl :
    (curl true).normalizedBracket (curlUp true) one11 = 1 ∧
      (curl false).normalizedBracket (curlUp false) one11 = 1 := by
  constructor
  · rw [normalizedBracket_apply, count_curl.1, count_curl.2.1, bracket_curl_true]
    have e : (2 * ((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = -1 := by norm_num
    rw [e, pow_zero, one_mul, ← T_add]
    exact T_zero
  · rw [normalizedBracket_apply, count_curl.2.2.1, count_curl.2.2.2, bracket_curl_false]
    have e : (2 * ((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) = 2 := by norm_num
    rw [e, pow_one, neg_one_mul, neg_mul_neg, ← T_add]
    exact T_zero

/-- Pushing a strand over another one does not change the normalised bracket: for two strands
that cross twice it is the pairing by two vertical arcs, as for two strands that do not cross. -/
theorem normalizedBracket_bigon :
    bigon.normalizedBracket bigonUp one22 = 1 ∧ bigon.normalizedBracket bigonUp cupCap = 0 := by
  constructor
  · rw [normalizedBracket_apply, count_bigon_hopf.1, count_bigon_hopf.2.1, bracket_bigon.1]
    have e : (2 * ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = 1 := by norm_num
    rw [e, pow_one, neg_one_mul, neg_mul_neg, ← T_add]
    exact T_zero
  · rw [normalizedBracket_apply, bracket_bigon.2, mul_zero]

/-- The two strands that cross twice, the left one directed upwards and the right one
downwards. -/
def bigonUpDown : bigon.Orientation where
  out := fun d => match d with
    | Sum.inl (0, 0) => true
    | Sum.inl (0, 1) => true
    | Sum.inl (0, 2) => false
    | Sum.inl (0, 3) => false
    | Sum.inl (1, 0) => false
    | Sum.inl (1, 1) => false
    | Sum.inl (1, 2) => true
    | Sum.inl (1, 3) => true
    | Sum.inr (Sum.inl 0) => true
    | Sum.inr (Sum.inl 1) => false
    | Sum.inr (Sum.inr 0) => false
    | Sum.inr (Sum.inr 1) => true
  out_edge := by decide
  out_opp := by decide
  loopDir := fun i => i.elim0

/-- Of the two crossings of a strand pushed over another one that runs in the opposite direction,
one is counted by `x(D)` and the other by `y(D)`, as for two strands that run in the same
direction. -/
theorem count_bigonUpDown : bigon.xCount bigonUpDown = 1 ∧ bigon.yCount bigonUpDown = 1 := by
  decide

/-- Pushing a strand over another one that runs in the opposite direction does not change the
normalised bracket either: it is again the pairing by two vertical arcs. -/
theorem normalizedBracket_bigonUpDown :
    bigon.normalizedBracket bigonUpDown one22 = 1 ∧
      bigon.normalizedBracket bigonUpDown cupCap = 0 := by
  constructor
  · rw [normalizedBracket_apply, count_bigonUpDown.1, count_bigonUpDown.2, bracket_bigon.1]
    have e : (2 * ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = 1 := by norm_num
    rw [e, pow_one, neg_one_mul, neg_mul_neg, ← T_add]
    exact T_zero
  · rw [normalizedBracket_apply, bracket_bigon.2, mul_zero]

/-- The normalised bracket of a positive crossing of two strands directed upwards is `q⁻¹` times
the two vertical arcs minus `q⁻²` times the other pairing; for a negative crossing it is `q` times
the two vertical arcs minus `q²` times the other pairing. -/
theorem normalizedBracket_crossing :
    (crossing true).normalizedBracket (crossingOrient true true) one22 = T (-1) ∧
      (crossing true).normalizedBracket (crossingOrient true true) cupCap = -T (-2) ∧
      (crossing false).normalizedBracket (crossingOrient false true) one22 = T 1 ∧
      (crossing false).normalizedBracket (crossingOrient false true) cupCap = -T 2 := by
  have e1 : (2 * ((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = -1 := by norm_num
  have e2 : (2 * ((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) = 2 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [normalizedBracket_apply, count_crossing.1, count_crossing.2.1, bracket_crossing_true.1,
      e1, pow_zero, one_mul, mul_one]
  · rw [normalizedBracket_apply, count_crossing.1, count_crossing.2.1, bracket_crossing_true.2,
      e1, pow_zero, one_mul, mul_neg, ← T_add]
    rfl
  · rw [normalizedBracket_apply, count_crossing.2.2.1, count_crossing.2.2.2.1,
      bracket_crossing_false.1, e2, pow_one, neg_one_mul, neg_mul_neg, ← T_add]
    rfl
  · rw [normalizedBracket_apply, count_crossing.2.2.1, count_crossing.2.2.2.1,
      bracket_crossing_false.2, e2, pow_one, neg_one_mul, mul_one]

/-- The normalised bracket of the diagram of the Hopf link with two positive crossings is
`1 + q⁻² + q⁻⁴ + q⁻⁶`. -/
theorem normalizedBracket_hopf :
    hopf.normalizedBracket hopfUp empty00 = 1 + T (-2) + T (-4) + T (-6) := by
  rw [normalizedBracket_apply, count_bigon_hopf.2.2.1, count_bigon_hopf.2.2.2, bracket_hopf]
  have e : (2 * ((0 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) = -2 := by norm_num
  rw [e, pow_zero, one_mul, mul_add, mul_add, mul_add, mul_one, ← T_add, ← T_add, ← T_add]
  exact congrArg (· + T (-2) + T (-4) + T (-6)) T_zero

/-! ### The third move -/

/-- The arcs of a second braid of three strands with three crossings: the crossing `0` of the two
right strands at the bottom, the crossing `1` of the two left strands in the middle, and the
crossing `2` of the two right strands at the top. -/
def braidMovedEdge : (Fin 3 × ZMod 4) ⊕ (Fin 3 ⊕ Fin 3) → (Fin 3 × ZMod 4) ⊕ (Fin 3 ⊕ Fin 3)
  | Sum.inl (0, 0) => Sum.inr (Sum.inl 2)
  | Sum.inl (0, 1) => Sum.inl (2, 0)
  | Sum.inl (0, 2) => Sum.inl (1, 0)
  | Sum.inl (0, 3) => Sum.inr (Sum.inl 1)
  | Sum.inl (1, 0) => Sum.inl (0, 2)
  | Sum.inl (1, 1) => Sum.inl (2, 3)
  | Sum.inl (1, 2) => Sum.inr (Sum.inr 0)
  | Sum.inl (1, 3) => Sum.inr (Sum.inl 0)
  | Sum.inl (2, 0) => Sum.inl (0, 1)
  | Sum.inl (2, 1) => Sum.inr (Sum.inr 2)
  | Sum.inl (2, 2) => Sum.inr (Sum.inr 1)
  | Sum.inl (2, 3) => Sum.inl (1, 1)
  | Sum.inr (Sum.inl 0) => Sum.inl (1, 3)
  | Sum.inr (Sum.inl 1) => Sum.inl (0, 3)
  | Sum.inr (Sum.inl 2) => Sum.inl (0, 0)
  | Sum.inr (Sum.inr 0) => Sum.inl (1, 2)
  | Sum.inr (Sum.inr 1) => Sum.inl (2, 2)
  | Sum.inr (Sum.inr 2) => Sum.inl (2, 1)

/-- The braid `braid` after a third move: the strand from the lower left to the upper right, which
is in front of the other two, has been moved across their crossing.  Again the strand from the
lower left to the upper right is in front at each of the three crossings. -/
abbrev braidMoved : PD 3 3 where
  numCrossings := 3
  edge := braidMovedEdge
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => true
  loops := 0
  planar := by decide +kernel

/-- The braid with its three strands directed upwards. -/
def braidUp : braid.Orientation where
  out := fun d => match d with
    | Sum.inl (_, 0) => false
    | Sum.inl (_, 1) => true
    | Sum.inl (_, 2) => true
    | Sum.inl (_, 3) => false
    | Sum.inr (Sum.inl _) => true
    | Sum.inr (Sum.inr _) => false
  out_edge := by decide
  out_opp := by decide
  loopDir := fun i => i.elim0

/-- The braid after the third move with its three strands directed upwards. -/
def braidMovedUp : braidMoved.Orientation where
  out := fun d => match d with
    | Sum.inl (_, 0) => false
    | Sum.inl (_, 1) => true
    | Sum.inl (_, 2) => true
    | Sum.inl (_, 3) => false
    | Sum.inr (Sum.inl _) => true
    | Sum.inr (Sum.inr _) => false
  out_edge := by decide
  out_opp := by decide
  loopDir := fun i => i.elim0

/-- The crossingless pairing of `3 + 3` points by three vertical arcs. -/
def one33 : TemperleyLiebB.Diagram 3 3 :=
  ⟨TemperleyLiebB.idPartner 3, by decide⟩

/-- The crossingless pairing of `3 + 3` points by an arc joining the two left bottom points, an
arc joining the two left top points, and a vertical arc on the right. -/
def left33 : TemperleyLiebB.Diagram 3 3 :=
  ⟨fun p => match p with
    | Sum.inl 0 => Sum.inl 1
    | Sum.inl 1 => Sum.inl 0
    | Sum.inl 2 => Sum.inr 2
    | Sum.inr 0 => Sum.inr 1
    | Sum.inr 1 => Sum.inr 0
    | Sum.inr 2 => Sum.inl 2, by decide⟩

/-- The crossingless pairing of `3 + 3` points by an arc joining the two right bottom points, an
arc joining the two right top points, and a vertical arc on the left. -/
def right33 : TemperleyLiebB.Diagram 3 3 :=
  ⟨fun p => match p with
    | Sum.inl 0 => Sum.inr 0
    | Sum.inl 1 => Sum.inl 2
    | Sum.inl 2 => Sum.inl 1
    | Sum.inr 0 => Sum.inl 0
    | Sum.inr 1 => Sum.inr 2
    | Sum.inr 2 => Sum.inr 1, by decide⟩

/-- The crossingless pairing of `3 + 3` points by an arc joining the two right bottom points, an
arc joining the two left top points, and an arc from the left bottom point to the right top
point. -/
def rightLeft33 : TemperleyLiebB.Diagram 3 3 :=
  ⟨fun p => match p with
    | Sum.inl 0 => Sum.inr 2
    | Sum.inl 1 => Sum.inl 2
    | Sum.inl 2 => Sum.inl 1
    | Sum.inr 0 => Sum.inr 1
    | Sum.inr 1 => Sum.inr 0
    | Sum.inr 2 => Sum.inl 0, by decide⟩

/-- The crossingless pairing of `3 + 3` points by an arc joining the two left bottom points, an
arc joining the two right top points, and an arc from the right bottom point to the left top
point. -/
def leftRight33 : TemperleyLiebB.Diagram 3 3 :=
  ⟨fun p => match p with
    | Sum.inl 0 => Sum.inl 1
    | Sum.inl 1 => Sum.inl 0
    | Sum.inl 2 => Sum.inr 0
    | Sum.inr 0 => Sum.inl 2
    | Sum.inr 1 => Sum.inr 2
    | Sum.inr 2 => Sum.inr 1, by decide⟩

/-- The coefficient of a crossingless pairing `τ` in the bracket as a sum over all resolutions:
a resolution contributes when its curves pair the end points as `τ` does. -/
theorem bracket_apply_sum (D : PD a b) (τ : TemperleyLiebB.Diagram a b) :
    D.bracket τ = ∑ s : D.State,
      (-T (-1)) ^ (Finset.univ.filter fun c => s c = true).card *
        (T 1 + T (-1)) ^ D.numCircles s * (if D.partner s = τ.1 then 1 else 0) := by
  rw [bracket_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun s _ => (mul_boole _ _).symm

/-- The bracket of the braid: the three vertical arcs, minus `q⁻¹` times each of the two pairings
with one vertical arc, plus `q⁻²` times each of the two pairings without a vertical arc.  Four of
the eight resolutions join the two left bottom points and the two left top points; one of them
has a closed curve, and together they contribute `-q⁻¹`. -/
theorem bracket_braid :
    braid.bracket = Finsupp.single one33 1 -
      (T (-1) : LaurentPolynomial ℤ) • (Finsupp.single left33 1 + Finsupp.single right33 1) +
      (T (-2) : LaurentPolynomial ℤ) •
        (Finsupp.single rightLeft33 1 + Finsupp.single leftRight33 1) := by
  refine Finsupp.ext fun τ => ?_
  rw [bracket_apply_sum,
    show (Finset.univ : Finset braid.State) = {![false, false, false], ![false, false, true],
      ![false, true, false], ![false, true, true], ![true, false, false], ![true, false, true],
      ![true, true, false], ![true, true, true]} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide),
    show braid.partner ![false, false, false] = one33.1 from by decide,
    show (Finset.univ.filter fun c : braid.Crossing =>
      ![false, false, false] c = true).card = 0 from by decide,
    show braid.numCircles ![false, false, false] = 0 from by decide,
    show braid.partner ![false, false, true] = left33.1 from by decide,
    show (Finset.univ.filter fun c : braid.Crossing =>
      ![false, false, true] c = true).card = 1 from by decide,
    show braid.numCircles ![false, false, true] = 0 from by decide,
    show braid.partner ![false, true, false] = right33.1 from by decide,
    show (Finset.univ.filter fun c : braid.Crossing =>
      ![false, true, false] c = true).card = 1 from by decide,
    show braid.numCircles ![false, true, false] = 0 from by decide,
    show braid.partner ![false, true, true] = rightLeft33.1 from by decide,
    show (Finset.univ.filter fun c : braid.Crossing =>
      ![false, true, true] c = true).card = 2 from by decide,
    show braid.numCircles ![false, true, true] = 0 from by decide,
    show braid.partner ![true, false, false] = left33.1 from by decide,
    show (Finset.univ.filter fun c : braid.Crossing =>
      ![true, false, false] c = true).card = 1 from by decide,
    show braid.numCircles ![true, false, false] = 0 from by decide,
    show braid.partner ![true, false, true] = left33.1 from by decide,
    show (Finset.univ.filter fun c : braid.Crossing =>
      ![true, false, true] c = true).card = 2 from by decide,
    show braid.numCircles ![true, false, true] = 1 from by decide,
    show braid.partner ![true, true, false] = leftRight33.1 from by decide,
    show (Finset.univ.filter fun c : braid.Crossing =>
      ![true, true, false] c = true).card = 2 from by decide,
    show braid.numCircles ![true, true, false] = 0 from by decide,
    show braid.partner ![true, true, true] = left33.1 from by decide,
    show (Finset.univ.filter fun c : braid.Crossing =>
      ![true, true, true] c = true).card = 3 from by decide,
    show braid.numCircles ![true, true, true] = 0 from by decide]
  have hs : ∀ (σ : TemperleyLiebB.Diagram 3 3) (c : LaurentPolynomial ℤ),
      Finsupp.single σ c τ = c * (if σ.1 = τ.1 then 1 else 0) := fun σ c => by
    rw [Finsupp.single_apply, mul_boole]
    exact if_congr ⟨fun e => e ▸ rfl, fun e => Subtype.ext e⟩ rfl rfl
  have h2 : (T (-2) : LaurentPolynomial ℤ) = T (-1) * T (-1) := by rw [← T_add]; rfl
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hs, h2]
  linear_combination (T (-1) * (if left33.1 = τ.1 then 1 else 0) : LaurentPolynomial ℤ) *
    T_one_mul_T_neg_one

/-- The bracket of the braid after the third move has the same five coefficients.  Here four of
the eight resolutions join the two right bottom points and the two right top points. -/
theorem bracket_braidMoved :
    braidMoved.bracket = Finsupp.single one33 1 -
      (T (-1) : LaurentPolynomial ℤ) • (Finsupp.single left33 1 + Finsupp.single right33 1) +
      (T (-2) : LaurentPolynomial ℤ) •
        (Finsupp.single rightLeft33 1 + Finsupp.single leftRight33 1) := by
  refine Finsupp.ext fun τ => ?_
  rw [bracket_apply_sum,
    show (Finset.univ : Finset braidMoved.State) = {![false, false, false], ![false, false, true],
      ![false, true, false], ![false, true, true], ![true, false, false], ![true, false, true],
      ![true, true, false], ![true, true, true]} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide),
    show braidMoved.partner ![false, false, false] = one33.1 from by decide,
    show (Finset.univ.filter fun c : braidMoved.Crossing =>
      ![false, false, false] c = true).card = 0 from by decide,
    show braidMoved.numCircles ![false, false, false] = 0 from by decide,
    show braidMoved.partner ![false, false, true] = right33.1 from by decide,
    show (Finset.univ.filter fun c : braidMoved.Crossing =>
      ![false, false, true] c = true).card = 1 from by decide,
    show braidMoved.numCircles ![false, false, true] = 0 from by decide,
    show braidMoved.partner ![false, true, false] = left33.1 from by decide,
    show (Finset.univ.filter fun c : braidMoved.Crossing =>
      ![false, true, false] c = true).card = 1 from by decide,
    show braidMoved.numCircles ![false, true, false] = 0 from by decide,
    show braidMoved.partner ![false, true, true] = leftRight33.1 from by decide,
    show (Finset.univ.filter fun c : braidMoved.Crossing =>
      ![false, true, true] c = true).card = 2 from by decide,
    show braidMoved.numCircles ![false, true, true] = 0 from by decide,
    show braidMoved.partner ![true, false, false] = right33.1 from by decide,
    show (Finset.univ.filter fun c : braidMoved.Crossing =>
      ![true, false, false] c = true).card = 1 from by decide,
    show braidMoved.numCircles ![true, false, false] = 0 from by decide,
    show braidMoved.partner ![true, false, true] = right33.1 from by decide,
    show (Finset.univ.filter fun c : braidMoved.Crossing =>
      ![true, false, true] c = true).card = 2 from by decide,
    show braidMoved.numCircles ![true, false, true] = 1 from by decide,
    show braidMoved.partner ![true, true, false] = rightLeft33.1 from by decide,
    show (Finset.univ.filter fun c : braidMoved.Crossing =>
      ![true, true, false] c = true).card = 2 from by decide,
    show braidMoved.numCircles ![true, true, false] = 0 from by decide,
    show braidMoved.partner ![true, true, true] = right33.1 from by decide,
    show (Finset.univ.filter fun c : braidMoved.Crossing =>
      ![true, true, true] c = true).card = 3 from by decide,
    show braidMoved.numCircles ![true, true, true] = 0 from by decide]
  have hs : ∀ (σ : TemperleyLiebB.Diagram 3 3) (c : LaurentPolynomial ℤ),
      Finsupp.single σ c τ = c * (if σ.1 = τ.1 then 1 else 0) := fun σ c => by
    rw [Finsupp.single_apply, mul_boole]
    exact if_congr ⟨fun e => e ▸ rfl, fun e => Subtype.ext e⟩ rfl rfl
  have h2 : (T (-2) : LaurentPolynomial ℤ) = T (-1) * T (-1) := by rw [← T_add]; rfl
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hs, h2]
  linear_combination (T (-1) * (if right33.1 = τ.1 then 1 else 0) : LaurentPolynomial ℤ) *
    T_one_mul_T_neg_one

/-- The third move does not change the bracket. -/
theorem bracket_braid_eq_braidMoved : braid.bracket = braidMoved.bracket :=
  bracket_braid.trans bracket_braidMoved.symm

/-- All three crossings of each braid with its strands directed upwards are counted by `y(D)`. -/
theorem count_braid :
    braid.xCount braidUp = 0 ∧ braid.yCount braidUp = 3 ∧
      braidMoved.xCount braidMovedUp = 0 ∧ braidMoved.yCount braidMovedUp = 3 := by
  decide

/-- The normalised bracket of the braid with its strands directed upwards is `q⁻³` times its
bracket. -/
theorem normalizedBracket_braid :
    braid.normalizedBracket braidUp = (T (-3) : LaurentPolynomial ℤ) • braid.bracket := by
  unfold normalizedBracket
  rw [count_braid.1, count_braid.2.1, pow_zero, one_mul]
  rfl

/-- The third move does not change the normalised bracket: the braid and the braid after the third
move, with their strands directed upwards, have the same normalised bracket. -/
theorem normalizedBracket_braid_eq_braidMoved :
    braid.normalizedBracket braidUp = braidMoved.normalizedBracket braidMovedUp := by
  unfold normalizedBracket
  rw [count_braid.1, count_braid.2.1, count_braid.2.2.1, count_braid.2.2.2,
    bracket_braid_eq_braidMoved]

/-! ### Diagrams without end points are link diagrams -/

/-- A resolution of a diagram without end points has as many closed curves as the same state of
its link diagram code has circles. -/
theorem numCircles_toLinkCode (D : PD 0 0) (s : D.State) :
    D.numCircles s = D.toLinkCode.numCircles s := by
  rw [← numCircles_toRaw]
  exact D.toRaw.numCircles_eq_numCircles_toLinkCode D.isPlanar_toRaw s

/-- The bracket of a diagram without end points is the Kauffman bracket of its link diagram code
with `q` replaced by `q⁻¹`, as the coefficient of the empty pairing: a `1`-resolution has the
weight `-q⁻¹` here and the weight `-q` there. -/
theorem bracket_eq_invert_qBracket (D : PD 0 0) :
    D.bracket = Finsupp.single empty00 (invert (LinkPoly.qBracket D.toLinkCode)) := by
  rw [← bracket_toRaw]
  exact D.toRaw.bracket_eq_single_invert_qBracket D.isPlanar_toRaw empty00

/-- The local writhe of a crossing of the link diagram code, in terms of the tangle diagram. -/
theorem sign_toLinkCode (D : PD 0 0) (o : D.Orientation) (c : D.Crossing) :
    D.toLinkCode.sign o.toLinkCode c =
      if (o.out (Sum.inl (c, 0)) == o.out (Sum.inl (c, 1))) != D.oddOver c then 1 else -1 :=
  D.toRaw.sign_toLinkCode_eq D.isPlanar_toRaw o.toRaw c

/-- In a diagram without end points, `y(D)` is the number of positive crossings of the link
diagram code and `x(D)` the number of its negative crossings. -/
theorem yCount_xCount_eq_card_sign (D : PD 0 0) (o : D.Orientation) :
    D.yCount o = (Finset.univ.filter fun c => D.toLinkCode.sign o.toLinkCode c = 1).card ∧
      D.xCount o = (Finset.univ.filter fun c => D.toLinkCode.sign o.toLinkCode c = -1).card := by
  rw [← yCount_toRaw, ← xCount_toRaw]
  exact D.toRaw.yCount_xCount_eq_card_sign_toLinkCode D.isPlanar_toRaw o.toRaw

/-- The normalised bracket of an oriented diagram without end points is the unnormalised Jones
polynomial of its link diagram code with `q` replaced by `q⁻¹`, as the coefficient of the empty
pairing. -/
theorem normalizedBracket_eq_invert_unnormalizedJones (D : PD 0 0) (o : D.Orientation) :
    D.normalizedBracket o =
      Finsupp.single empty00 (invert (LinkPoly.unnormalizedJones D.toLinkCode o.toLinkCode)) := by
  rw [← normalizedBracket_toRaw]
  exact D.toRaw.normalizedBracket_eq_single_invert_unnormalizedJones D.isPlanar_toRaw o.toRaw
    empty00

end PD

end TangleB
