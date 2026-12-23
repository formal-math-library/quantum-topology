import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.BoundaryStates

/-!
# Signings with raised segments

In a signing with raised segments only these forbid coming in negative and going out positive.
Some of them are upper, as are all segments ending on the boundary, and an upper segment goes on
in upper ones. All segments of a face on the boundary are raised. Then the coordinates at the
first corners are still non-negative, and when they vanish the negative upper places form a flat
signing.

## Main definitions

* `Canon.TriangleGluing.IsRaisedSigning`

## Main results

* `Canon.TriangleGluing.IsRaisedSigning.first_coordinate_nonneg`
* `Canon.TriangleGluing.IsRaisedSigning.isFlatSigning`
* `Canon.TriangleGluing.IsRaisedSigning.signingExponent_le`,
  `Canon.TriangleGluing.IsRaisedSigning.iff_hugSigning`
-/

noncomputable section

open Finset

namespace Canon.TriangleGluing

variable {E F : Type*} (G : TriangleGluing E F)

/-- Negative places `N` for upper places `U` and raised segments `R`, each segment at a corner
named by the place at which it goes out. -/
structure IsRaisedSigning (c : F × Fin 3 → ℕ) (U R N : F × Fin 3 → ℕ → Prop) : Prop where
  glue : ∀ k d, G.NextCorner k d → ∀ p < sideCount c k,
    (N k p ↔ N (nextSide d) (sideCount c k - 1 - p))
  boundary : ∀ h, G.IsBoundarySide h → ∀ p < sideCount c h, ¬N h p
  out_of_in : ∀ k, ∀ j < c k, R k j → N (nextSide k) (sideCount c (nextSide k) - 1 - j) → N k j
  upper_glue : ∀ k d, G.NextCorner k d → ∀ p < sideCount c k,
    (U k p ↔ U (nextSide d) (sideCount c k - 1 - p))
  upper_boundary : ∀ h, G.IsBoundarySide h → ∀ p < sideCount c h, U h p
  upper_iff : ∀ k, ∀ j < c k, (U (nextSide k) (sideCount c (nextSide k) - 1 - j) ↔ U k j)
  raised_of_upper : ∀ k, ∀ j < c k, U k j → R k j
  raised_of_boundary : ∀ k, G.IsBoundarySide (nextSide k) →
    ∀ l : F × Fin 3, l.1 = k.1 → ∀ j < c l, R l j

namespace IsRaisedSigning

variable {G} {c H : F × Fin 3 → ℕ} {U R N : F × Fin 3 → ℕ → Prop}
  (hN : G.IsRaisedSigning c U R N)
include hN

/-- In a face on the boundary all segments behave as in a signing. -/
theorem out_of_in_of_boundary {k : F × Fin 3} (hk : G.IsBoundarySide (nextSide k)) :
    ∀ l : F × Fin 3, l.1 = k.1 → ∀ j < c l,
      N (nextSide l) (sideCount c (nextSide l) - 1 - j) → N l j := fun l hl j hj =>
  hN.out_of_in l j hj (hN.raised_of_boundary k hk l hl j hj)

/-- The coordinates at first corners are non-negative. -/
theorem first_coordinate_nonneg {k : F × Fin 3} (hk : G.IsBoundarySide (nextSide k)) :
    0 ≤ signingExponent c N k + signingExponent c N (nextSide k) -
      signingExponent c N (prevSide k) := by
  classical
  rw [two_mul_first_of_face (hN.boundary _ hk) (hN.out_of_in_of_boundary hk)]
  positivity

/-- With vanishing coordinates at the first corners the negative upper places are a flat
signing. -/
theorem isFlatSigning (h0 : ∀ k, G.IsBoundarySide (nextSide k) →
      signingExponent c N k + signingExponent c N (nextSide k) =
        signingExponent c N (prevSide k)) :
    G.IsFlatSigning c fun h p => N h p ∧ U h p where
  glue k d hd p hp := and_congr (hN.glue k d hd p hp) (hN.upper_glue k d hd p hp)
  boundary h hh p hp hn := hN.boundary h hh p hp hn.1
  out_of_in k j hj := fun ⟨hn, hu⟩ =>
    have hu' := (hN.upper_iff k j hj).1 hu
    ⟨hN.out_of_in k j hj (hN.raised_of_upper k j hj hu') hn, hu'⟩
  first k hk j hj :=
    ⟨(first_and_middle_of_face (hN.boundary _ hk) (hN.out_of_in_of_boundary hk) (h0 k hk)).1 j hj,
      (hN.upper_iff k j hj).1
        (hN.upper_boundary _ hk _ (by rw [sideCount_nextSide]; omega))⟩
  middle k hk j hj := fun ⟨hn, hu⟩ => by
    have hk' : G.IsBoundarySide (nextSide (nextSide k)) := by rwa [nextSide_nextSide]
    have := (first_and_middle_of_face (hN.boundary _ hk') (hN.out_of_in_of_boundary hk')
      (h0 _ hk')).2 j
    rw [prevSide_nextSide] at this
    exact ⟨this hj hn, (hN.upper_iff k j hj).2 hu⟩

omit hN in
open scoped Classical in
/-- The upper negative places give an exponent no smaller. -/
theorem signingExponent_le_and (h : F × Fin 3) :
    signingExponent c N h ≤ signingExponent c (fun h p => N h p ∧ U h p) h := by
  unfold signingExponent
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left
    (Int.ofNat_le.2 (card_le_card fun p hp => ?_)) (by norm_num)) _
  simp only [mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1⟩

/-- With vanishing coordinates the exponents are at most the signed exponent. -/
theorem signingExponent_le [Finite F] (hG : G.HasNoEar) (hc : G.IsCornerData fun k => (c k : ℤ))
    (hH : G.IsHug c H) (h0 : ∀ k, G.IsBoundarySide (nextSide k) →
      signingExponent c N k + signingExponent c N (nextSide k) =
        signingExponent c N (prevSide k)) (h : F × Fin 3) :
    signingExponent c N h ≤ G.signedSide c H h :=
  (signingExponent_le_and h).trans ((hN.isFlatSigning h0).signingExponent_le hG hc hH h)

open scoped Classical in
/-- Only the turning strands, all upper, reach the signed exponent. -/
theorem iff_hugSigning [Finite F] (hG : G.HasNoEar) (hc : G.IsCornerData fun k => (c k : ℤ))
    (hH : G.IsHug c H) (heq : ∀ h, signingExponent c N h = G.signedSide c H h)
    {h : F × Fin 3} {p : ℕ} (hp : p < sideCount c h) :
    (N h p ↔ G.hugSigning c H h p) ∧ (N h p → U h p) := by
  have h0 : ∀ k, G.IsBoundarySide (nextSide k) →
      signingExponent c N k + signingExponent c N (nextSide k) =
        signingExponent c N (prevSide k) := fun k hk => by
    simp only [heq, ← signingExponent_hugSigning c H]
    exact (hH.isFlatSigning_hugSigning hG hc).toIsSigning.isFlatSigning_iff.1
      (hH.isFlatSigning_hugSigning hG hc) k hk
  have hflat := hN.isFlatSigning h0
  have hM : ∀ h, signingExponent c (fun h p => N h p ∧ U h p) h = G.signedSide c H h := fun h =>
    le_antisymm (hflat.signingExponent_le hG hc hH h)
      ((heq h).ge.trans (signingExponent_le_and h))
  have hiff := hflat.eq_hugSigning hG hc hH hM hp
  have he := (hM h).trans (heq h).symm
  unfold signingExponent at he
  have hsub : ((range (sideCount c h)).filter fun p => N h p ∧ U h p) ⊆
      (range (sideCount c h)).filter (N h) := fun q hq => by
    simp only [mem_filter] at hq ⊢
    exact ⟨hq.1, hq.2.1⟩
  have hcard : ((range (sideCount c h)).filter (N h)).card ≤
      ((range (sideCount c h)).filter fun p => N h p ∧ U h p).card := by
    have he' := sub_right_injective he
    simp only [mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false, Nat.cast_inj] at he'
    convert he'.ge
  have hset := eq_of_subset_of_card_le hsub hcard
  have hNU : N h p → N h p ∧ U h p := fun hn =>
    (mem_filter.1 (hset.superset (mem_filter.2 ⟨mem_range.2 hp, hn⟩))).2
  exact ⟨⟨fun hn => hiff.1 (hNU hn), fun hs => (hiff.2 hs).1⟩, fun hn => (hNU hn).2⟩

end IsRaisedSigning

end Canon.TriangleGluing
