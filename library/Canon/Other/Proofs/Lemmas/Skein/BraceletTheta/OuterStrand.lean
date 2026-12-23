import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Density.ShearWalk

/-!
# Outermost turns of a loop

A strand that runs outside another at a corner turns with it, and so does the nearest one on that
side at the next face, unless the first turns to that side alone. So if a class of strands contains
every strand that runs along a loop through the same sides for ever, the loop has a turn to either
side at which all strands outside it in the corner are of the class.

## Main definitions

* `Canon.TriangleGluing.strandStep`: a spot carried across its face and the next edge.
* `Canon.TriangleGluing.turnPlace`: the place of a spot, counted towards one of the two turns.

## Main results

* `Canon.TriangleGluing.exists_turnPlace_nonneg`
* `Canon.TriangleGluing.exists_turn_outer`
-/

noncomputable section

open Function

namespace Canon.TriangleGluing

variable {E F : Type*} {G : TriangleGluing E F} {c : F × Fin 3 → ℕ}
  (hc : G.IsCornerData fun k => (c k : ℤ))

/-- A spot carried along its strand across the face and the next edge. -/
def strandStep (q : Spot c) : Spot c := glueSpot hc (otherEnd c q)

/-- The place of a spot, counted towards the turn to the next side if `b` and to the previous one
otherwise: it is non-negative exactly if the strand takes that turn, and then it is the number of
strands outside it in the corner. -/
def turnPlace (b : Bool) (q : Spot c) : ℤ :=
  cond b (shearPlace c q).2 (-1 - (shearPlace c q).2)

/-- Spots on one side that take the same turn leave over the same side. -/
theorem shearExit_eq_of_turnPlace {b : Bool} {q r : Spot c} (h : r.1 = q.1)
    (hs : 0 ≤ turnPlace b r ↔ 0 ≤ turnPlace b q) :
    shearExit (shearPlace c r) = shearExit (shearPlace c q) := by
  have h0 : 0 ≤ (shearPlace c r).2 ↔ 0 ≤ (shearPlace c q).2 := by
    cases b <;> simp only [turnPlace, cond_true, cond_false] at hs <;> omega
  have h1 : (shearPlace c r).1 = (shearPlace c q).1 := h
  simp only [shearExit, h0, h1]

/-- Spots of one side at the same place are equal. -/
theorem eq_of_turnPlace_eq {b : Bool} {q r : Spot c} (h : r.1 = q.1)
    (hp : turnPlace b r = turnPlace b q) : r = q := by
  refine Spot.ext h ?_
  cases b <;> simp only [turnPlace, shearPlace, cond_true, cond_false, h] at hp <;> omega

/-- Between two spots of a side there is a spot at each place. -/
theorem exists_turnPlace_eq {b : Bool} {q r : Spot c} (h : r.1 = q.1) {z : ℤ}
    (h₁ : turnPlace b r ≤ z) (h₂ : z ≤ turnPlace b q) :
    ∃ t : Spot c, t.1 = q.1 ∧ turnPlace b t = z := by
  have hq := q.2.2
  have hr : (r.2 : ℕ) < c q.1 + c (prevSide q.1) := r.2.2.trans_eq (by rw [h])
  cases b <;> simp only [turnPlace, shearPlace, cond_true, cond_false, h] at h₁ h₂
  · refine ⟨⟨q.1, ⟨((c (prevSide q.1) : ℤ) - 1 - z).toNat, by omega⟩⟩, rfl, ?_⟩
    simp only [turnPlace, shearPlace, cond_false]
    omega
  · refine ⟨⟨q.1, ⟨((c (prevSide q.1) : ℤ) + z).toNat, by omega⟩⟩, rfl, ?_⟩
    simp only [turnPlace, shearPlace, cond_true]
    omega

variable [Finite F]

/-- Spots of one side that leave over the same interior edge arrive on one side, as far apart as
they were. -/
theorem turnPlace_strandStep {b : Bool} {q r : Spot c} (h : r.1 = q.1)
    (hexit : shearExit (shearPlace c r) = shearExit (shearPlace c q))
    (hq : ¬G.IsBoundarySide (shearExit (shearPlace c q))) :
    (strandStep hc r).1 = (strandStep hc q).1 ∧
      turnPlace b (strandStep hc r) - turnPlace b (strandStep hc q) =
        turnPlace b r - turnPlace b q := by
  have h₁ := shearPlace_otherEnd c r
  have h₂ := shearPlace_otherEnd c q
  have hr₁ : (otherEnd c r).1 = shearExit (shearPlace c q) := (congrArg Prod.fst h₁).trans hexit
  have hq₁ : (otherEnd c q).1 = shearExit (shearPlace c q) := congrArg Prod.fst h₂
  have hnr : G.glueSide (otherEnd c r).1 ≠ (otherEnd c r).1 := fun e =>
    hq (hr₁ ▸ glueSide_eq_self_iff.1 e)
  have hnq : G.glueSide (otherEnd c q).1 ≠ (otherEnd c q).1 := fun e =>
    hq (hq₁ ▸ glueSide_eq_self_iff.1 e)
  have hv₁ := congrArg Prod.snd h₁
  have hv₂ := congrArg Prod.snd h₂
  have hrlt : ((otherEnd c r).2 : ℕ) < c (shearExit (shearPlace c q)) +
      c (prevSide (shearExit (shearPlace c q))) := (otherEnd c r).2.2.trans_eq (by rw [hr₁])
  have hqlt : ((otherEnd c q).2 : ℕ) < c (shearExit (shearPlace c q)) +
      c (prevSide (shearExit (shearPlace c q))) := (otherEnd c q).2.2.trans_eq (by rw [hq₁])
  refine ⟨by simp only [strandStep, glueSpot_fst, hr₁, hq₁], ?_⟩
  cases b <;>
    simp only [turnPlace, cond_true, cond_false, strandStep, shearPlace, glueSpot_fst,
      glueSpot_val hc hnr, glueSpot_val hc hnq, hr₁, hq₁, h] at hv₁ hv₂ hrlt hqlt ⊢ <;>
    omega

variable {q : Spot c}

/-- An endless strand turns to either side, as no fan is endless. -/
theorem exists_turnPlace_nonneg (hG : ∀ k, ¬Relation.TransGen G.NextCorner k k) (b : Bool)
    (hint : ∀ i, ¬G.IsBoundarySide (shearExit (shearPlace c ((strandStep hc)^[i] q)))) :
    ∃ i, 0 ≤ turnPlace b ((strandStep hc)^[i] q) := by
  by_contra hne
  push Not at hne
  set turn : F × Fin 3 → F × Fin 3 := cond b prevSide nextSide
  have hexit : ∀ i, shearExit (shearPlace c ((strandStep hc)^[i] q)) =
      turn ((strandStep hc)^[i] q).1 := fun i => by
    have := hne i
    cases b <;> simp only [turnPlace, cond_true, cond_false] at this
    · exact if_pos (by omega)
    · exact if_neg (by omega)
  have hfst : ∀ i, ((strandStep hc)^[i] q).1 = (G.glueSide ∘ turn)^[i] q.1 := fun i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ← ih, strandStep, glueSpot_fst,
        show (otherEnd c ((strandStep hc)^[i] q)).1 = _ from
          congrArg Prod.fst (shearPlace_otherEnd c _), hexit i, comp_apply]
  obtain ⟨i, -, hi⟩ := exists_isBoundarySide_turn hG turn (by cases b <;> simp [turn]) q.1
  exact hint i (by rwa [hexit i, hfst i])

/-- **An outermost turn.** If a class of strands contains all strands that follow the loop of `q`
through the same sides, then the loop takes each turn somewhere with only strands of the class
outside it in the corner. -/
theorem exists_turn_outer (hG : ∀ k, ¬Relation.TransGen G.NextCorner k k) (b : Bool)
    (A : Spot c → Prop) (hA : ∀ r, A (strandStep hc r) ↔ A r) {n : ℕ} (hn : 0 < n)
    (hper : (strandStep hc)^[n] q = q)
    (hint : ∀ i, ¬G.IsBoundarySide (shearExit (shearPlace c ((strandStep hc)^[i] q))))
    (hmem : ∀ r, (∀ i, ((strandStep hc)^[i] r).1 = ((strandStep hc)^[i] q).1) → A r) :
    ∃ i, 0 ≤ turnPlace b ((strandStep hc)^[i] q) ∧
      ∀ r, r.1 = ((strandStep hc)^[i] q).1 → 0 ≤ turnPlace b r →
        turnPlace b r < turnPlace b ((strandStep hc)^[i] q) → A r := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨i₀, hi₀⟩ := exists_turnPlace_nonneg hc hG b hint
  set Q : ℕ → Spot c := fun i => (strandStep hc)^[i] q with hQ
  -- the nearest strand outside the class
  let P : ℕ → Spot c → Prop := fun i r => r.1 = (Q i).1 ∧ ¬A r ∧
    turnPlace b r < turnPlace b (Q i) ∧
    ∀ t : Spot c, t.1 = (Q i).1 → turnPlace b r < turnPlace b t →
      turnPlace b t < turnPlace b (Q i) → A t
  have hstep : ∀ i r, P i r → P (i + 1) (strandStep hc r) := by
    rintro i r ⟨h₁, h₂, h₃, h₄⟩
    have hsign : 0 ≤ turnPlace b r ↔ 0 ≤ turnPlace b (Q i) := by
      refine ⟨fun h => by omega, fun h => ?_⟩
      obtain ⟨t, ht₁, ht₂, ht₃, ht₄⟩ := hne i h
      by_contra hneg
      exact ht₄ (h₄ t ht₁ (by omega) ht₃)
    have hexit := shearExit_eq_of_turnPlace h₁ hsign
    obtain ⟨e₁, e₂⟩ := turnPlace_strandStep hc (b := b) h₁ hexit (hint i)
    have hQs : Q (i + 1) = strandStep hc (Q i) := iterate_succ_apply' _ i q
    rw [← hQs] at e₁ e₂
    refine ⟨e₁, fun h => h₂ ((hA r).1 h), by omega, fun t ht₁ ht₂ ht₃ => ?_⟩
    obtain ⟨t₀, g₁, g₂⟩ := exists_turnPlace_eq (b := b) h₁
      (z := turnPlace b t - turnPlace b (Q (i + 1)) + turnPlace b (Q i)) (by omega) (by omega)
    have hsign₀ : 0 ≤ turnPlace b t₀ ↔ 0 ≤ turnPlace b (Q i) := by omega
    obtain ⟨f₁, f₂⟩ := turnPlace_strandStep hc (b := b) g₁
      (shearExit_eq_of_turnPlace g₁ hsign₀) (hint i)
    rw [← hQs] at f₁ f₂
    rw [eq_of_turnPlace_eq (b := b) (r := t) (f₁ ▸ ht₁ : t.1 = (strandStep hc t₀).1) (by omega),
      hA]
    exact h₄ t₀ g₁ (by omega) (by omega)
  obtain ⟨r₁, hr₁, hr₁pos, hr₁lt, hr₁A⟩ := hne i₀ hi₀
  have : Finite (Spot c) := inferInstance
  obtain ⟨r, ⟨hr, hrA, hrlt⟩, hmax⟩ := Set.Finite.exists_maximalFor (turnPlace b)
    {r : Spot c | r.1 = (Q i₀).1 ∧ ¬A r ∧ turnPlace b r < turnPlace b (Q i₀)} (Set.toFinite _)
    ⟨r₁, hr₁, hr₁A, hr₁lt⟩
  have hP₀ : P i₀ r := ⟨hr, hrA, hrlt, fun t ht₁ ht₂ ht₃ => by
    by_contra htA
    exact absurd (hmax (j := t) ⟨ht₁, htA, ht₃⟩ ht₂.le) (not_le.2 ht₂)⟩
  have hPi : ∀ j, P (i₀ + j) ((strandStep hc)^[j] r) := fun j => by
    induction j with
    | zero => exact hP₀
    | succ j ih => rw [iterate_succ_apply', ← Nat.add_assoc]; exact hstep _ _ ih
  -- follow it back to the start of the loop
  obtain ⟨m, k, hmk⟩ : ∃ m k, i₀ + m = k * n :=
    ⟨i₀ * n - i₀, i₀, by
      have : i₀ ≤ i₀ * n := Nat.le_mul_of_pos_right _ hn
      omega⟩
  refine (hPi m).2.1 (hmem _ fun i => ?_)
  rw [← iterate_add_apply, (hPi (i + m)).1]
  show ((strandStep hc)^[i₀ + (i + m)] q).1 = ((strandStep hc)^[i] q).1
  rw [show i₀ + (i + m) = i + k * n by omega, iterate_add_apply,
    show (strandStep hc)^[k * n] q = q from (IsPeriodicPt.const_mul hper k)]

end Canon.TriangleGluing

end
