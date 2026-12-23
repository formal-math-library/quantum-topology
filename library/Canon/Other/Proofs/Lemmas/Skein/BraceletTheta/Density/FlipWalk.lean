import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Density.FlipReach
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# A flip creates no loop

Walks pass through the square of a flipped edge from the same outer side to the same outer side
with places moved by the shift of the side, whichever diagonal cuts it. So if the walks of an
exponent have no loop, neither have those of the exponent mutated at a flip.

## Main results

* `Canon.TriangleGluing.IsFlip.forall_not_walksFor`
-/

noncomputable section

open Function

namespace Canon.TriangleGluing

variable {E F F' : Type*} {G : TriangleGluing E F} {G' : TriangleGluing E F'}
  {x : E → ℤ} {h : F × Fin 3} {σ : F × Fin 3 ≃ F' × Fin 3}

/-- A state of a walk seen after the flip. -/
def flipState (G : TriangleGluing E F) (x : E → ℤ) (h : F × Fin 3)
    (σ : F × Fin 3 ≃ F' × Fin 3) (p : (F × Fin 3) × ℤ) : (F' × Fin 3) × ℤ :=
  (σ p.1, p.2 - G.flipShift x h p.1)

lemma flipState_injective : Injective (G.flipState x h σ) := fun p q e => by
  have h₁ := σ.injective (congrArg Prod.fst e)
  have h₂ := congrArg Prod.snd e
  simp only [flipState, h₁, sub_left_inj] at h₂
  exact Prod.ext h₁ h₂

lemma shearExit_of_nonneg {p : (F × Fin 3) × ℤ} (hp : 0 ≤ p.2) : shearExit p = nextSide p.1 :=
  if_pos hp

lemma shearExit_of_neg {p : (F × Fin 3) × ℤ} (hp : p.2 < 0) : shearExit p = prevSide p.1 :=
  if_neg (not_le.2 hp)

lemma WalksFor.add {k l : ℕ} {p : (F × Fin 3) × ℤ} (h₁ : G.WalksFor x k p)
    (h₂ : G.WalksFor x l ((G.shearStep x)^[k] p)) : G.WalksFor x (k + l) p := fun i hi => by
  rcases lt_or_ge i k with hik | hik
  · exact h₁ i hik
  · have := h₂ (i - k) (by omega)
    rwa [← iterate_add_apply, show i - k + k = i by omega] at this

namespace IsFlipSides

variable (H : G.IsFlipSides G' h σ) [Finite F] [Finite F']
include H

omit [Finite F] [Finite F'] in
/-- Through the square and out: from an outer side both walks reach the same outer side, in at
most one step each, with places that differ by its shift. -/
lemma exists_passage (p : (F × Fin 3) × ℤ) (hp : G.side p.1.1 p.1.2 ≠ G.side h.1 h.2) :
    ∃ k k' : ℕ, ∃ u M, G.side u.1 u.2 ≠ G.side h.1 h.2 ∧
      G.WalksFor (fun e => -x e) k p ∧
      shearExit ((G.shearStep fun e => -x e)^[k] p) = u ∧
      ((G.shearStep fun e => -x e)^[k] p).2 = M ∧
      shearExit ((G'.shearStep fun e => -G.flipExponent (G.side h.1 h.2) x e)^[k']
        (G.flipState x h σ p)) = σ u ∧
      ((G'.shearStep fun e => -G.flipExponent (G.side h.1 h.2) x e)^[k']
        (G.flipState x h σ p)).2 = M + G.flipShift x h u := by
  set f := G.shearStep fun e => -x e with hf
  set f' := G'.shearStep fun e => -G.flipExponent (G.side h.1 h.2) x e with hf'
  have key : ∀ {k : F × Fin 3}, G.IsFlipSides G' k σ → G.side k.1 k.2 = G.side h.1 h.2 →
      (∀ s, G.flipShift x k s = G.flipShift x h s) → p.1 = nextSide k ∨ p.1 = prevSide k →
      ∃ i i' : ℕ, ∃ u M, G.side u.1 u.2 ≠ G.side h.1 h.2 ∧ G.WalksFor (fun e => -x e) i p ∧
        shearExit (f^[i] p) = u ∧ (f^[i] p).2 = M ∧
        shearExit (f'^[i'] (G.flipState x h σ p)) = σ u ∧
        (f'^[i'] (G.flipState x h σ p)).2 = M + G.flipShift x h u := by
    intro k K hk hδ hpk
    have hn : ∀ u : F × Fin 3, nextSide u ≠ u ∧ prevSide u ≠ u := fun u => by
      constructor <;> intro e <;> simpa [nextSide, prevSide] using congrArg Prod.snd e
    have hne : ∀ t, t ≠ k → t ≠ G.glueSide k → G.side t.1 t.2 ≠ G.side h.1 h.2 :=
      fun t e₁ e₂ e => (side_eq_side_iff.1 (hk ▸ e)).elim e₁ e₂
    have ha := hne (nextSide k) (hn k).1 fun e => K.fst_ne (congrArg Prod.fst e).symm
    have hb := hne (prevSide k) (hn k).2 fun e => K.fst_ne (congrArg Prod.fst e).symm
    have hc := hne (nextSide (G.glueSide k))
      (fun e => K.fst_ne (show (nextSide (G.glueSide k)).1 = k.1 from congrArg Prod.fst e)) (hn _).1
    have hd := hne (prevSide (G.glueSide k))
      (fun e => K.fst_ne (show (prevSide (G.glueSide k)).1 = k.1 from congrArg Prod.fst e)) (hn _).2
    have d₁ := K.flipShift_next (x := x)
    have d₂ := K.symm.flipShift_next (x := x)
    rw [hδ, hδ, hk] at d₁
    rw [flipShift_glueSide, flipShift_glueSide, hδ, hδ, side_glueSide, hk] at d₂
    have hkb : ¬G.IsBoundarySide k := K.not_isBoundarySide
    have hin : ∀ q, shearExit q = k → f q = (G.glueSide k, q.2 - x (G.side h.1 h.2)) :=
      fun q hq => by
        rw [hf, shearStep, hq, hk, sub_eq_add_neg]
    have hout : ∀ q, shearExit q = σ (G.glueSide k) →
        f' q = (σ k, q.2 + x (G.side h.1 h.2)) := fun q hq => by
      rw [hf', shearStep, hq, K.glueSide_apply, involutive_glueSide, K.side_eq, side_glueSide, hk,
        flipExponent, if_pos rfl, neg_neg]
    have hout' : ∀ q, shearExit q = σ k →
        f' q = (σ (G.glueSide k), q.2 + x (G.side h.1 h.2)) := fun q hq => by
      rw [hf', shearStep, hq, K.glueSide_apply, K.side_eq, hk, flipExponent, if_pos rfl, neg_neg]
    have hwalk : shearExit p = k → G.WalksFor (fun e => -x e) 1 p := fun hq i hi => by
      obtain rfl : i = 0 := by omega
      rw [iterate_zero_apply, hq]
      exact hkb
    obtain ⟨s, m⟩ := p
    rcases hpk with e | e <;> simp only at e <;> subst e
    · -- the side after the flipped one
      simp only [flipState, d₁.1]
      have n₁ : nextSide (σ (nextSide k)) = σ k := K.next_next
      have n₂ : prevSide (σ (nextSide k)) = σ (prevSide (G.glueSide k)) :=
        prev_of_next K.next_prev_glue
      rcases le_or_gt 0 m with hm | hm
      · refine ⟨0, 1, prevSide k, m, hb, (fun i hi => absurd hi (by omega)), ?_, rfl, ?_⟩
        · rw [iterate_zero_apply, shearExit_of_nonneg hm, nextSide_nextSide]
        rw [iterate_one, hout' _ (by rw [shearExit_of_nonneg (by simp only; omega)]; exact n₁),
          d₁.2]
        refine ⟨?_, by simp only; omega⟩
        rw [shearExit_of_nonneg (by simp only; omega)]
        exact K.next_glue
      have hexit : shearExit (nextSide k, m) = k := by
        rw [shearExit_of_neg hm, prevSide_nextSide]
      rcases le_or_gt 0 (m - x (G.side h.1 h.2)) with hm' | hm'
      · refine ⟨1, 1, nextSide (G.glueSide k), m - x (G.side h.1 h.2), hc, hwalk hexit, ?_, ?_, ?_⟩
        · rw [iterate_one, hin _ hexit, shearExit_of_nonneg hm']
        · rw [iterate_one, hin _ hexit]
        rw [iterate_one, hout' _ (by rw [shearExit_of_nonneg (by simp only; omega)]; exact n₁),
          d₂.1]
        refine ⟨?_, by simp only; omega⟩
        rw [shearExit_of_neg (by simp only; omega)]
        exact prev_of_next K.next_next_glue
      · refine ⟨1, 0, prevSide (G.glueSide k), m - x (G.side h.1 h.2), hd, hwalk hexit, ?_, ?_, ?_⟩
        · rw [iterate_one, hin _ hexit, shearExit_of_neg hm']
        · rw [iterate_one, hin _ hexit]
        rw [iterate_zero_apply, d₂.2]
        refine ⟨?_, by simp only; omega⟩
        rw [shearExit_of_neg (by simp only; omega)]
        exact n₂
    · -- the side before the flipped one
      simp only [flipState, d₁.2]
      have n₁ : nextSide (σ (prevSide k)) = σ (nextSide (G.glueSide k)) := K.next_prev
      have n₂ : prevSide (σ (prevSide k)) = σ (G.glueSide k) := prev_of_next K.next_glue
      rcases lt_or_ge m 0 with hm | hm
      · refine ⟨0, 1, nextSide k, m, ha, (fun i hi => absurd hi (by omega)), ?_, rfl, ?_⟩
        · rw [iterate_zero_apply, shearExit_of_neg hm, prevSide_prevSide]
        rw [iterate_one, hout _ (by rw [shearExit_of_neg (by simp only; omega)]; exact n₂), d₁.1]
        refine ⟨?_, by simp only; omega⟩
        rw [shearExit_of_neg (by simp only; omega)]
        exact prev_of_next K.next_next
      have hexit : shearExit (prevSide k, m) = k := by
        rw [shearExit_of_nonneg hm, nextSide_prevSide]
      rcases le_or_gt 0 (m - x (G.side h.1 h.2)) with hm' | hm'
      · refine ⟨1, 0, nextSide (G.glueSide k), m - x (G.side h.1 h.2), hc, hwalk hexit, ?_, ?_, ?_⟩
        · rw [iterate_one, hin _ hexit, shearExit_of_nonneg hm']
        · rw [iterate_one, hin _ hexit]
        rw [iterate_zero_apply, d₂.1]
        refine ⟨?_, by simp only; omega⟩
        rw [shearExit_of_nonneg (by simp only; omega)]
        exact n₁
      · refine ⟨1, 1, prevSide (G.glueSide k), m - x (G.side h.1 h.2), hd, hwalk hexit, ?_, ?_, ?_⟩
        · rw [iterate_one, hin _ hexit, shearExit_of_neg hm']
        · rw [iterate_one, hin _ hexit]
        rw [iterate_one, hout _ (by rw [shearExit_of_neg (by simp only; omega)]; exact n₂), d₂.2]
        refine ⟨?_, by simp only; omega⟩
        rw [shearExit_of_nonneg (by simp only; omega)]
        exact K.next_self
  have hcases : ∀ (k t : F × Fin 3), t.1 = k.1 → t ≠ k → t = nextSide k ∨ t = prevSide k := by
    intro k t e hne
    rcases (show ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2 by decide) k.2 t.2 with e' | e' | e'
    exacts [absurd (Prod.ext e e') hne, .inl (Prod.ext e e'), .inr (Prod.ext e e')]
  have hph : p.1 ≠ h := fun e => hp (by rw [e])
  have hpg : p.1 ≠ G.glueSide h := fun e => hp (by rw [e, side_glueSide])
  by_cases h₁ : p.1.1 = h.1
  · exact key H rfl (fun _ => rfl) (hcases h p.1 h₁ hph)
  by_cases h₂ : p.1.1 = (G.glueSide h).1
  · exact key H.symm (side_glueSide h) (fun s => flipShift_glueSide s) (hcases _ p.1 h₂ hpg)
  have hne : ∀ t : F × Fin 3, t.1 = p.1.1 → G.side t.1 t.2 ≠ G.side h.1 h.2 := fun t e e' =>
    (side_eq_side_iff.1 e').elim (fun e₃ => h₁ (e₃ ▸ e.symm)) fun e₃ => h₂ (e₃ ▸ e.symm)
  have hexit : shearExit (G.flipState x h σ p) = σ (shearExit p) := by
    simp only [flipState, flipShift_eq_zero h₁ h₂, sub_zero, shearExit]
    split_ifs
    · exact H.next_other p.1 h₁ h₂
    · exact prev_of_next (by rw [H.next_other (prevSide p.1) h₁ h₂, nextSide_prevSide])
  have hu : (shearExit p).1 = p.1.1 := by
    unfold shearExit
    split_ifs <;> rfl
  refine ⟨0, 0, shearExit p, p.2, hne _ hu, fun i hi => absurd hi (by omega), rfl, rfl, hexit, ?_⟩
  rw [iterate_zero_apply, flipShift_eq_zero (hu ▸ h₁) (hu ▸ h₂)]
  simp only [flipState, flipShift_eq_zero h₁ h₂, sub_zero, add_zero]

/-- From an outer side an endless walk after the flip shadows one of before. -/
lemma exists_shadow {p : (F × Fin 3) × ℤ} (hp : G.side p.1.1 p.1.2 ≠ G.side h.1 h.2)
    (hall : ∀ i, ¬G'.IsBoundarySide (shearExit
      ((G'.shearStep fun e => -G.flipExponent (G.side h.1 h.2) x e)^[i]
        (G.flipState x h σ p)))) :
    ∃ k k' : ℕ, ∃ q, 0 < k ∧ G.side q.1.1 q.1.2 ≠ G.side h.1 h.2 ∧
      G.WalksFor (fun e => -x e) k p ∧ (G.shearStep fun e => -x e)^[k] p = q ∧
      (G'.shearStep fun e => -G.flipExponent (G.side h.1 h.2) x e)^[k'] (G.flipState x h σ p) =
        G.flipState x h σ q := by
  obtain ⟨k, k', u, M, hu, hw, he, hM, he', hM'⟩ := H.exists_passage (x := x) p hp
  have hb : ¬G.IsBoundarySide u := fun hb => hall k' (by rwa [he', H.isBoundarySide_iff])
  refine ⟨k + 1, k' + 1, _, Nat.succ_pos _, ?_, hw.add (fun i hi => ?_), rfl, ?_⟩
  · rw [iterate_succ_apply', shearStep, he]
    rwa [side_glueSide]
  · obtain rfl : i = 0 := by omega
    rwa [iterate_zero_apply, he]
  · rw [iterate_succ_apply', iterate_succ_apply', shearStep, shearStep, he', he, H.glueSide_apply,
      H.side_eq, hM', hM, flipExponent_side hb hu]
    simp only [flipState, Prod.mk.injEq, true_and]
    ring

end IsFlipSides

/-- **A flip creates no loop.** -/
theorem IsFlip.forall_not_walksFor [Finite F] [Finite F'] {i : E} (hf : G.IsFlip G' i)
    (hloop : ∀ p n, 0 < n → (G.shearStep fun e => -x e)^[n] p = p →
      ¬G.WalksFor (fun e => -x e) n p) :
    ∀ p n, 0 < n → (G'.shearStep fun e => -G.flipExponent i x e)^[n] p = p →
      ¬G'.WalksFor (fun e => -G.flipExponent i x e) n p := by
  intro p n hn hper hw
  obtain ⟨h, σ, rfl, H⟩ := hf.exists_isFlipSides
  set f' := G'.shearStep fun e => -G.flipExponent (G.side h.1 h.2) x e with hf'
  have hall : ∀ i, ¬G'.IsBoundarySide (shearExit (f'^[i] p)) := fun i => by
    rw [← IsPeriodicPt.iterate_mod_apply hper]
    exact hw _ (Nat.mod_lt _ hn)
  -- some place of the loop is on an outer side
  obtain ⟨j, q₀, hq₀, hjq⟩ : ∃ j q, G.side q.1.1 q.1.2 ≠ G.side h.1 h.2 ∧
      f'^[j] p = G.flipState x h σ q := by
    have hex : ∀ r : (F' × Fin 3) × ℤ, G'.side r.1.1 r.1.2 ≠ G.side h.1 h.2 →
        ∃ q, G.side q.1.1 q.1.2 ≠ G.side h.1 h.2 ∧ r = G.flipState x h σ q := fun r hr => by
      refine ⟨(σ.symm r.1, r.2 + G.flipShift x h (σ.symm r.1)), ?_, ?_⟩
      · rwa [← H.side_eq, σ.apply_symm_apply]
      · simp [flipState]
    by_cases hp : G'.side p.1.1 p.1.2 = G.side h.1 h.2
    · refine ⟨1, hex _ ?_⟩
      rw [iterate_one, hf', shearStep]
      simp only [side_glueSide]
      have key : ∀ {k : F × Fin 3}, G.IsFlipSides G' k σ → G.side k.1 k.2 = G.side h.1 h.2 →
          p.1 = σ k → G'.side (shearExit p).1 (shearExit p).2 ≠ G.side h.1 h.2 := by
        intro k K hk hpk e
        have hexit : ∀ t, shearExit p = σ t → G.side t.1 t.2 = G.side h.1 h.2 := fun t ht => by
          rw [← e, ht, K.side_eq]
        have hn : ∀ u : F × Fin 3, nextSide u ≠ u ∧ prevSide u ≠ u := fun u => by
          constructor <;> intro e <;> simpa [nextSide, prevSide] using congrArg Prod.snd e
        rcases le_or_gt 0 p.2 with h0 | h0
        · have := hexit (prevSide (G.glueSide k))
            (by rw [shearExit_of_nonneg h0, hpk, K.next_self])
          rw [← hk] at this
          rcases side_eq_side_iff.1 this with e₁ | e₁
          · exact K.fst_ne (show (prevSide (G.glueSide k)).1 = k.1 from congrArg Prod.fst e₁)
          · exact (hn _).2 e₁
        · have := hexit (nextSide k)
            (by rw [shearExit_of_neg h0, hpk, IsFlipSides.prev_of_next K.next_next])
          rw [← hk] at this
          rcases side_eq_side_iff.1 this with e₁ | e₁
          · exact (hn _).1 e₁
          · exact K.fst_ne (congrArg Prod.fst e₁).symm
      obtain ⟨s, hs⟩ := σ.surjective p.1
      rw [← hs, H.side_eq] at hp
      rcases side_eq_side_iff.1 hp with rfl | rfl
      exacts [key H rfl hs.symm, key H.symm (side_glueSide h) hs.symm]
    · exact ⟨0, hex _ hp⟩
  let S : Set ((F × Fin 3) × ℤ) :=
    {q | G.side q.1.1 q.1.2 ≠ G.side h.1 h.2 ∧ ∃ l, f'^[l] p = G.flipState x h σ q}
  have hfin : S.Finite := by
    refine ((Set.finite_range fun l : Fin n => f'^[l] p).preimage
      (flipState_injective (G := G) (x := x) (h := h) (σ := σ)).injOn).subset ?_
    rintro q ⟨-, l, hl⟩
    exact ⟨⟨l % n, Nat.mod_lt _ hn⟩, (IsPeriodicPt.iterate_mod_apply hper l).trans hl⟩
  have hstep : ∀ q : S, ∃ r : S, ∃ k, 0 < k ∧ G.WalksFor (fun e => -x e) k q.1 ∧
      (G.shearStep fun e => -x e)^[k] q.1 = r.1 := by
    rintro ⟨q, hq, l, hl⟩
    obtain ⟨k, k', r, hk, hr, hkw, hkr, hkr'⟩ := H.exists_shadow (x := x) hq fun i => by
      rw [← hl, ← iterate_add_apply]
      exact hall _
    exact ⟨⟨r, hr, k' + l, by rw [iterate_add_apply, hl, hkr']⟩, k, hk, hkw, hkr⟩
  choose next hnext using hstep
  let seq : ℕ → S := fun l => next^[l] ⟨q₀, hq₀, j, hjq⟩
  have hwalk : ∀ l d, ∃ k, d ≤ k ∧ G.WalksFor (fun e => -x e) k (seq l).1 ∧
      (G.shearStep fun e => -x e)^[k] (seq l).1 = (seq (l + d)).1 := by
    intro l d
    induction d with
    | zero => exact ⟨0, le_rfl, fun i hi => absurd hi (by omega), rfl⟩
    | succ d ih =>
      obtain ⟨k, hdk, hkw, hk⟩ := ih
      obtain ⟨k₂, hk₂, hw₂, he₂⟩ := hnext (seq (l + d))
      refine ⟨k + k₂, by omega, hkw.add (by rwa [hk]), ?_⟩
      rw [show l + (d + 1) = (l + d) + 1 from rfl, add_comm k k₂, iterate_add_apply, hk, he₂]
      simp only [seq, iterate_succ_apply']
  have : Finite S := hfin
  obtain ⟨a, b, hab, e⟩ := Finite.exists_ne_map_eq_of_infinite seq
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm e.symm (by omega)
  obtain ⟨k, hk, hkw, hke⟩ := hwalk a (b - a)
  rw [show a + (b - a) = b by omega, ← e] at hke
  exact hloop _ k (by omega) hke hkw

end Canon.TriangleGluing

end
