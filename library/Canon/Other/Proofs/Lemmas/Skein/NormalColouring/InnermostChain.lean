import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.BoundaryChain
import Mathlib.Data.Nat.Find
import Mathlib.Order.Interval.Set.Defs

/-!
# Innermost strands parallel to the boundary

A chain may pass a boundary edge over segments at the first corner of its face. Started at the last
such place it carries an innermost strand: at each boundary edge that it passes there is no segment
at either end of the edge, and it comes to no corner twice.

## Main results

* `Canon.TriangleGluing.HasBoundaryChain.exists_innermost`
-/

noncomputable section

namespace Canon.TriangleGluing

variable {E F : Type*} [Finite F] {G : TriangleGluing E F} {c : F × Fin 3 → ℕ}

/-- **A chain gives an innermost one.** It starts at the segments of a first corner `r`, goes
through the corners `k 0, …, k L` without repetition, and the boundary edges it passes have no
segment at their two corners. -/
theorem HasBoundaryChain.exists_innermost (h : G.HasBoundaryChain c) :
    ∃ (r : F × Fin 3) (L : ℕ) (k : ℕ → F × Fin 3), G.IsBoundarySide (nextSide r) ∧ 0 < c r ∧
      G.NextCorner r (k 0) ∧ G.IsBoundarySide (k L) ∧ 0 < c (k L) ∧
      (∀ j < L, G.CarryStep c (k j) (k (j + 1)) ∧
        (G.IsBoundarySide (k j) → c (prevSide (k j)) = 0)) ∧
      Set.InjOn k (Set.Iic L) := by
  classical
  obtain ⟨l, hl, hcl, r₀, d, hr₀, hcr₀, hd, hpath⟩ := h
  let P : F × Fin 3 → ℕ → Prop := fun x L => ∃ (r : F × Fin 3) (k : ℕ → F × Fin 3),
    G.IsBoundarySide (nextSide r) ∧ 0 < c r ∧ G.NextCorner r (k 0) ∧ k L = x ∧
      ∀ j < L, G.CarryStep c (k j) (k (j + 1)) ∧
        (G.IsBoundarySide (k j) → c (prevSide (k j)) = 0)
  have hex : ∃ L, P l L := by
    clear hl hcl
    induction hpath with
    | refl => exact ⟨0, r₀, fun _ => d, hr₀, hcr₀, hd, rfl, fun j hj => absurd hj j.not_lt_zero⟩
    | @tail a b _ hab ih =>
      obtain ⟨L, r, k, hr, hcr, hk0, rfl, hk⟩ := ih
      by_cases hnew : G.IsBoundarySide (k L) ∧ 0 < c (prevSide (k L))
      · -- start again behind the boundary edge that is passed
        refine ⟨0, prevSide (k L), fun _ => b, by rw [nextSide_prevSide]; exact hnew.1, hnew.2,
          ?_, rfl, fun j hj => absurd hj j.not_lt_zero⟩
        exact hab.1.2.elim (fun h => h.2) fun h =>
          absurd hnew.1 (not_isBoundarySide_of_nextCorner h).2
      · refine ⟨L + 1, r, fun j => if j ≤ L then k j else b, hr, hcr, by simpa using hk0,
          by simp, fun j hj => ?_⟩
        rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hjL
        · simpa [show ¬j + 1 ≤ j by omega] using
            And.intro hab fun hb => Nat.eq_zero_of_not_pos fun hp => hnew ⟨hb, hp⟩
        · simpa [hjL.le, show j + 1 ≤ L by omega] using hk j hjL
  obtain ⟨r, k, hr, hcr, hk0, hkL, hk⟩ := Nat.find_spec hex
  set L := Nat.find hex with hLdef
  refine ⟨r, L, k, hr, hcr, hk0, hkL.symm ▸ hl, hkL.symm ▸ hcl, hk, fun i hi j hj he => ?_⟩
  by_contra hne
  wlog hij : i < j generalizing i j
  · exact this j hj i hi he.symm (Ne.symm hne) (by omega)
  -- without the corners between them the path would be shorter
  simp only [Set.mem_Iic] at hi hj
  refine Nat.find_min hex (m := L - (j - i)) (by omega)
    ⟨r, fun m => if m ≤ i then k m else k (m + (j - i)), hr, hcr, by simpa using hk0, ?_,
      fun m hm => ?_⟩
  · beta_reduce
    by_cases h : L - (j - i) ≤ i
    · rw [if_pos h, show L - (j - i) = i by omega, he, show j = L by omega, hkL]
    · rw [if_neg h, Nat.sub_add_cancel (by omega), hkL]
  · rcases lt_trichotomy m i with h | rfl | h
    · simpa [h.le, show m + 1 ≤ i by omega] using hk m (by omega)
    · have hcore := hk j (by omega)
      simp only [le_refl, if_true, if_neg (show ¬m + 1 ≤ m by omega), he]
      rwa [show m + 1 + (j - m) = j + 1 by omega]
    · simpa [show ¬m ≤ i by omega, show ¬m + 1 ≤ i by omega,
        show m + 1 + (j - i) = m + (j - i) + 1 by omega] using hk (m + (j - i)) (by omega)

end Canon.TriangleGluing

end
