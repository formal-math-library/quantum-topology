import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.BoundaryChain
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Find

/-!
# Signings of a coloured gluing

The strands of a colouring cross each side at places counted from the vertex of its corner: the
segment `j` of the corner `k` leaves through place `j` of the side `k`, having come in through
place `T - 1 - j` of the side after it, with `T` crossings there. A signing says which places are
negative; it agrees across edges, is positive on the boundary and no segment comes in negative and
goes out positive. It is flat when the exponent has coordinate zero at all first corners.

A colouring with a strand parallel to the boundary has no flat signing, and one with a hug has a
least one, with exponent the signed exponent.

## Main definitions

* `Canon.TriangleGluing.IsSigning`, `Canon.TriangleGluing.IsFlatSigning`
* `Canon.TriangleGluing.hugSigning`

## Main results

* `Canon.TriangleGluing.two_mul_first_of_face`, `Canon.TriangleGluing.first_and_middle_of_face`
* `Canon.TriangleGluing.IsSigning.first_coordinate_nonneg`
* `Canon.TriangleGluing.IsSigning.isFlatSigning_iff`
* `Canon.TriangleGluing.IsFlatSigning.not_hasBoundaryChain`
* `Canon.TriangleGluing.IsHug.isFlatSigning_hugSigning`
* `Canon.TriangleGluing.IsFlatSigning.signingExponent_le`,
  `Canon.TriangleGluing.IsFlatSigning.eq_hugSigning`
-/

noncomputable section

open Finset

namespace Canon.TriangleGluing

variable {E F : Type*} (G : TriangleGluing E F)

/-- The number of places on a side. -/
def sideCount (c : F × Fin 3 → ℕ) (h : F × Fin 3) : ℕ := c h + c (prevSide h)

/-- A signing of a coloured gluing, by its negative places. -/
structure IsSigning (c : F × Fin 3 → ℕ) (M : F × Fin 3 → ℕ → Prop) : Prop where
  glue : ∀ k d, G.NextCorner k d → ∀ p < sideCount c k,
    (M k p ↔ M (nextSide d) (sideCount c k - 1 - p))
  boundary : ∀ h, G.IsBoundarySide h → ∀ p < sideCount c h, ¬M h p
  out_of_in : ∀ k, ∀ j < c k, M (nextSide k) (sideCount c (nextSide k) - 1 - j) → M k j

/-- A flat signing: the segments at first corners go out negative, and those at middle corners
come in negative if they go out so. -/
structure IsFlatSigning (c : F × Fin 3 → ℕ) (M : F × Fin 3 → ℕ → Prop) : Prop
    extends G.IsSigning c M where
  first : ∀ k, G.IsBoundarySide (nextSide k) → ∀ j < c k, M k j
  middle : ∀ k, G.IsBoundarySide (prevSide k) → ∀ j < c k, M k j →
    M (nextSide k) (sideCount c (nextSide k) - 1 - j)

open scoped Classical in
/-- The exponent of a signing on a side: positive places less negative ones. -/
def signingExponent (c : F × Fin 3 → ℕ) (M : F × Fin 3 → ℕ → Prop) (h : F × Fin 3) : ℤ :=
  sideTotal c h - 2 * ((range (sideCount c h)).filter (M h)).card

/-- The negative places of the strands turning along the boundary. -/
def hugSigning (c H : F × Fin 3 → ℕ) (h : F × Fin 3) (p : ℕ) : Prop :=
  ¬G.IsBoundarySide h ∧ (p < G.hugOut c H h ∨ sideCount c h ≤ p + H (prevSide h))

variable {G} {c H : F × Fin 3 → ℕ} {M : F × Fin 3 → ℕ → Prop}

/-- The places on the next side are those of a corner and of its successor in the face. -/
theorem sideCount_nextSide (k : F × Fin 3) :
    sideCount c (nextSide k) = c (nextSide k) + c k := by rw [sideCount, prevSide_nextSide]

open scoped Classical in
/-- The negative places on a side, counted by the two corners. -/
theorem card_negative (h : F × Fin 3) :
    ((range (sideCount c h)).filter (M h)).card =
      ((range (c h)).filter (M h)).card +
        ((range (c (prevSide h))).filter fun i => M h (sideCount c h - 1 - i)).card := by
  rw [card_filter, card_filter, card_filter]
  unfold sideCount
  rw [sum_range_add, ← sum_range_reflect (fun i => if M h (c h + i) then 1 else 0)]
  refine congrArg _ (sum_congr rfl fun i hi => ?_)
  rw [show c h + (c (prevSide h) - 1 - i) = c h + c (prevSide h) - 1 - i by
    have := mem_range.1 hi; omega]

open scoped Classical in
/-- When the side after a corner is positive and no segment of the face comes in negative and goes
out positive, twice the coordinate at the corner counts its segments going out positive and those
of the corner before it that turn from positive to negative. -/
theorem two_mul_first_of_face {k : F × Fin 3}
    (h0 : ∀ p < sideCount c (nextSide k), ¬M (nextSide k) p)
    (hout : ∀ l : F × Fin 3, l.1 = k.1 → ∀ j < c l,
      M (nextSide l) (sideCount c (nextSide l) - 1 - j) → M l j) :
    signingExponent c M k + signingExponent c M (nextSide k) -
        signingExponent c M (prevSide k) =
      2 * (((range (c k)).filter fun j => ¬M k j).card +
        (((range (c (prevSide k))).filter (M (prevSide k))) \
          (range (c (prevSide k))).filter fun i => M k (sideCount c k - 1 - i)).card) := by
  have h1 : ((range (sideCount c (nextSide k))).filter (M (nextSide k))).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun p hp => h0 p (mem_range.1 hp)
  have hlast : ((range (c (nextSide k))).filter fun i =>
      M (prevSide k) (sideCount c (prevSide k) - 1 - i)).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro i hi hM
    have hi := mem_range.1 hi
    refine h0 i (by rw [sideCount]; omega) (hout (nextSide k) rfl i hi ?_)
    rwa [nextSide_nextSide]
  have hsub : ((range (c (prevSide k))).filter fun i => M k (sideCount c k - 1 - i)) ⊆
      (range (c (prevSide k))).filter (M (prevSide k)) := fun i hi => by
    simp only [mem_filter, mem_range] at hi ⊢
    exact ⟨hi.1, hout (prevSide k) rfl i hi.1 (by rw [nextSide_prevSide]; exact hi.2)⟩
  have hc1 := card_filter_add_card_filter_not (s := range (c k)) (M k)
  have hc2 := card_sdiff_add_card_eq_card hsub
  simp only [card_range] at hc1
  simp only [signingExponent, card_negative (M := M) k, card_negative (M := M) (prevSide k),
    prevSide_prevSide, hlast, h1, sideTotal, prevSide_nextSide]
  omega

open scoped Classical in
/-- If moreover the coordinate vanishes, the segments at the corner go out negative and those at
the corner before it come in negative when they go out so. -/
theorem first_and_middle_of_face {k : F × Fin 3}
    (h0 : ∀ p < sideCount c (nextSide k), ¬M (nextSide k) p)
    (hout : ∀ l : F × Fin 3, l.1 = k.1 → ∀ j < c l,
      M (nextSide l) (sideCount c (nextSide l) - 1 - j) → M l j)
    (heq : signingExponent c M k + signingExponent c M (nextSide k) =
      signingExponent c M (prevSide k)) :
    (∀ j < c k, M k j) ∧
      ∀ j < c (prevSide k), M (prevSide k) j → M k (sideCount c k - 1 - j) := by
  have h2 := two_mul_first_of_face h0 hout
  rw [sub_eq_zero.2 heq] at h2
  refine ⟨fun j hj => ?_, fun j hj hj' => ?_⟩ <;> by_contra hne
  · have : 0 < ((range (c k)).filter fun j => ¬M k j).card :=
      card_pos.2 ⟨j, mem_filter.2 ⟨mem_range.2 hj, hne⟩⟩
    omega
  · have : 0 < (((range (c (prevSide k))).filter (M (prevSide k))) \
        (range (c (prevSide k))).filter fun i => M k (sideCount c k - 1 - i)).card :=
      card_pos.2 ⟨j, mem_sdiff.2 ⟨mem_filter.2 ⟨mem_range.2 hj, hj'⟩,
        fun hj'' => hne (mem_filter.1 hj'').2⟩⟩
    omega

namespace IsSigning

variable (hM : G.IsSigning c M)
include hM

/-- A segment at a last corner comes in positive. -/
theorem not_in_of_last {l : F × Fin 3} (hl : G.IsBoundarySide l) {j : ℕ} (hj : j < c l) :
    ¬M (nextSide l) (sideCount c (nextSide l) - 1 - j) := fun h =>
  hM.boundary l hl j (by rw [sideCount]; omega) (hM.out_of_in l j hj h)

open scoped Classical in
/-- Twice the coordinate at a first corner counts the segments there going out positive and those
of the middle corner that turn from positive to negative. -/
theorem two_mul_first {k : F × Fin 3} (hk : G.IsBoundarySide (nextSide k)) :
    signingExponent c M k + signingExponent c M (nextSide k) -
        signingExponent c M (prevSide k) =
      2 * (((range (c k)).filter fun j => ¬M k j).card +
        (((range (c (prevSide k))).filter (M (prevSide k))) \
          (range (c (prevSide k))).filter fun i => M k (sideCount c k - 1 - i)).card) :=
  two_mul_first_of_face (hM.boundary _ hk) fun l _ => hM.out_of_in l

/-- **The coordinates at first corners are nonnegative.** -/
theorem first_coordinate_nonneg {k : F × Fin 3} (hk : G.IsBoundarySide (nextSide k)) :
    0 ≤ signingExponent c M k + signingExponent c M (nextSide k) -
      signingExponent c M (prevSide k) := by
  classical
  rw [hM.two_mul_first hk]
  positivity

/-- **Flatness.** A signing is flat exactly when all coordinates at first corners vanish. -/
theorem isFlatSigning_iff :
    G.IsFlatSigning c M ↔ ∀ k, G.IsBoundarySide (nextSide k) →
      signingExponent c M k + signingExponent c M (nextSide k) =
        signingExponent c M (prevSide k) := by
  classical
  refine ⟨fun hF k hk => sub_eq_zero.1 ?_, fun h =>
      ⟨hM, fun k hk j hj => ?_, fun k hk j hj hj' => ?_⟩⟩
  · rw [hM.two_mul_first hk,
      filter_eq_empty_iff.2 fun j hj => not_not.2 (hF.first k hk j (mem_range.1 hj)),
      sdiff_eq_empty_iff_subset.2 fun i hi => ?_]
    · simp
    · simp only [mem_filter, mem_range] at hi ⊢
      have := hF.middle (prevSide k) (by rwa [prevSide_prevSide]) i hi.1 hi.2
      rw [nextSide_prevSide] at this
      exact ⟨hi.1, this⟩
  · exact (first_and_middle_of_face (hM.boundary _ hk) (fun l _ => hM.out_of_in l) (h k hk)).1 j hj
  · have hk' : G.IsBoundarySide (nextSide (nextSide k)) := by rwa [nextSide_nextSide]
    have := (first_and_middle_of_face (hM.boundary _ hk') (fun l _ => hM.out_of_in l) (h _ hk')).2 j
    rw [prevSide_nextSide] at this
    exact this hj hj'

end IsSigning

/-- **A strand parallel to the boundary allows no flat signing**: it would have to be negative
from the first corner to its other end. -/
theorem IsFlatSigning.not_hasBoundaryChain [Finite F] (hM : G.IsFlatSigning c M)
    (hc : G.IsCornerData fun k => (c k : ℤ)) : ¬G.HasBoundaryChain c := by
  rintro ⟨l, hl, hcl, r, d, hr, hcr, hd, hpath⟩
  have hT : ∀ {k d}, G.NextCorner k d → sideCount c (nextSide d) = sideCount c k := fun h => by
    have := IsHug.sideTotal_eq hc h
    simp only [sideTotal, sideCount] at this ⊢
    omega
  have hglue : ∀ {k d}, G.NextCorner k d → 0 < sideCount c k → M k 0 →
      M (nextSide d) (sideCount c (nextSide d) - 1) := fun h h0 hM0 => by
    simpa [hT h] using (hM.glue _ _ h 0 h0).1 hM0
  suffices ∀ k, Relation.ReflTransGen (G.CarryStep c) d k →
      M (nextSide k) (sideCount c (nextSide k) - 1) from
    hM.not_in_of_last hl (j := 0) hcl (by simpa using this l hpath)
  intro k hk
  induction hk with
  | refl => exact hglue hd (by rw [sideCount]; omega) (hM.first r hr 0 hcr)
  | @tail a b _ hab ih =>
    obtain ⟨⟨ha, hstep⟩, hla, hna⟩ := hab
    rcases hstep with ⟨hba, h⟩ | h
    · obtain ⟨hca, hcn⟩ := hla hba
      have hT₁ : sideCount c (nextSide a) = c (nextSide a) := by
        rw [sideCount_nextSide, hca, add_zero]
      have hin := hM.middle (nextSide a) (by rwa [prevSide_nextSide]) (c (nextSide a) - 1)
        (by omega) (hT₁ ▸ ih)
      rw [nextSide_nextSide, show sideCount c (prevSide a) - 1 - (c (nextSide a) - 1) =
        c (prevSide a) by rw [sideCount, prevSide_prevSide]; omega] at hin
      refine hglue h (by rw [sideCount, prevSide_prevSide]; omega) ?_
      rcases Nat.eq_zero_or_pos (c (prevSide a)) with h0 | h0
      · rwa [h0] at hin
      · exact hM.first _ (by rwa [nextSide_prevSide]) 0 h0
    · have hca := hna (not_isBoundarySide_of_nextCorner h).2
      exact hglue h (by rw [sideCount]; omega) (hM.out_of_in a 0 hca (by simpa using ih))

namespace IsHug

variable [Finite F] (hH : G.IsHug c H)
include hH

/-- **The least flat signing.** The turning strands, negative, make a flat signing. -/
theorem isFlatSigning_hugSigning (hG : G.HasNoEar) (hc : G.IsCornerData fun k => (c k : ℤ)) :
    G.IsFlatSigning c (G.hugSigning c H) where
  glue k d h p hp := by
    have h' : G.NextCorner (nextSide d) (prevSide k) :=
      ⟨(congrArg (fun p : F × Fin 3 => G.side p.1 p.2) (nextSide_prevSide k)).trans h.1.symm,
        (nextSide_prevSide k).trans_ne h.2.symm⟩
    have hT := sideTotal_eq hc h
    obtain ⟨hnd, hnk⟩ := not_isBoundarySide_of_nextCorner h
    have e₁ := hH.step k d h
    have e₂ := hH.step _ _ h'
    simp only [hugSigning, hnd, hnk, not_false_eq_true, true_and, prevSide_nextSide]
    simp only [sideTotal, sideCount, prevSide_nextSide] at hT hp ⊢
    omega
  boundary h hb p _ hp := hp.1 hb
  out_of_in k j hj := by
    rintro ⟨hnk, hp⟩
    have hout : G.hugOut c H k = min (H k) (c k) := if_neg hnk
    rw [prevSide_nextSide] at hp
    simp only [sideCount, prevSide_nextSide] at hp
    by_cases hb : G.IsBoundarySide (prevSide k)
    · have hred := hH.reduced _ hb
      rw [hugOut, if_pos (by rwa [nextSide_nextSide]), nextSide_nextSide] at hp
      have hk : ¬G.IsBoundarySide k := by
        have := hG _ hb
        rwa [nextSide_prevSide] at this
      refine ⟨hk, ?_⟩
      simp only [hout, sideCount]
      omega
    · rw [hugOut, if_neg (by rwa [nextSide_nextSide])] at hp
      have hk : ¬G.IsBoundarySide k := fun hk => by
        have := hH.reduced k hk
        omega
      refine ⟨hk, Or.inl ?_⟩
      rw [hout]
      omega
  first k hk j hj := ⟨fun h => hG k h hk, Or.inl (by rw [hugOut, if_pos hk]; omega)⟩
  middle k hk j hj := by
    rintro ⟨hnk, hp⟩
    have hnn : ¬G.IsBoundarySide (nextSide k) := fun h => by
      refine hG _ h ?_
      rwa [nextSide_nextSide]
    have hred := hH.reduced _ hk
    refine ⟨hnn, ?_⟩
    rw [hugOut, if_neg hnn] at hp
    rw [hugOut, if_pos (by rwa [nextSide_nextSide]), nextSide_nextSide, prevSide_nextSide]
    simp only [sideCount, prevSide_nextSide] at hp ⊢
    omega

end IsHug

open scoped Classical in
/-- The exponent of the least flat signing is the signed exponent. -/
theorem signingExponent_hugSigning (c H : F × Fin 3 → ℕ) (h : F × Fin 3) :
    signingExponent c (G.hugSigning c H) h = G.signedSide c H h := by
  by_cases hb : G.IsBoundarySide h
  · simp [signingExponent, signedSide, hugSigning, hb]
  have hset : (range (sideCount c h)).filter (G.hugSigning c H h) = range (sideCount c h) \
      Ico (G.hugOut c H h) (sideCount c h - H (prevSide h)) := by
    ext p
    simp only [hugSigning, hb, mem_filter, mem_range, mem_sdiff, mem_Ico, not_false_eq_true,
      true_and]
    omega
  have hsub : Ico (G.hugOut c H h) (sideCount c h - H (prevSide h)) ⊆ range (sideCount c h) :=
    fun p hp => by
      simp only [mem_Ico, mem_range] at hp ⊢
      omega
  rw [signingExponent, hset, card_sdiff_of_subset hsub, signedSide, if_neg hb, Nat.card_Ico,
    card_range]
  simp only [sideHug, sideTotal, sideCount]
  omega

/-- **Flat signings contain the turning strands.** -/
theorem IsFlatSigning.of_hugSigning [Finite F] (hM : G.IsFlatSigning c M) (hG : G.HasNoEar)
    (hc : G.IsCornerData fun k => (c k : ℤ)) (hH : G.IsHug c H) {h : F × Fin 3} {p : ℕ}
    (hp : p < sideCount c h) (hs : G.hugSigning c H h p) : M h p := by
  classical
  have := Fintype.ofFinite F
  have hT : ∀ {k d}, G.NextCorner k d → sideCount c (nextSide d) = sideCount c k := fun h => by
    have := IsHug.sideTotal_eq hc h
    simp only [sideTotal, sideCount] at this ⊢
    omega
  -- `R d`: the negative places in a row at the vertex on the incoming side of `d`
  let R : F × Fin 3 → ℕ := fun d => Nat.findGreatest
    (fun n => ∀ q < n, M (nextSide d) (sideCount c (nextSide d) - 1 - q))
    (sideCount c (nextSide d))
  have hR : ∀ d, ∀ q < R d, M (nextSide d) (sideCount c (nextSide d) - 1 - q) := fun d =>
    Nat.findGreatest_spec (P := fun n => ∀ q < n, M (nextSide d) (sideCount c (nextSide d) - 1 - q))
      (m := 0) (Nat.zero_le _) fun q hq => absurd hq (Nat.not_lt_zero q)
  have hRle : ∀ d, R d ≤ sideCount c (nextSide d) := fun d => Nat.findGreatest_le _
  have hglue : ∀ {k d}, G.NextCorner k d → ∀ n ≤ sideCount c k, (∀ q < n, M k q) → n ≤ R d :=
    fun {k d} hkd n hn hq => Nat.le_findGreatest (by rwa [hT hkd]) fun q hqn => by
      rw [hT hkd]
      exact (hM.glue k d hkd q (hqn.trans_le hn)).1 (hq q hqn)
  have hR₁ : ∀ {k d}, G.NextCorner k d → G.IsBoundarySide (nextSide k) →
      c k + R (nextSide k) ≤ R d := fun {k d} hkd hk => by
    have h0 : 0 < R (nextSide k) → c (nextSide k) = 0 := fun h0 => Nat.eq_zero_of_not_pos
      fun hc0 => hM.not_in_of_last hk hc0 (hR _ 0 h0)
    have hle := hRle (nextSide k)
    simp only [nextSide_nextSide, sideCount, prevSide_prevSide] at hle
    refine hglue hkd _ (by simp only [sideCount]; omega) fun q hq => ?_
    rcases lt_or_ge q (c k) with hqc | hqc
    · exact hM.first k hk q hqc
    have hcn := h0 (by omega)
    have hin := hR (nextSide k) (q - c k) (by omega)
    rw [nextSide_nextSide, show sideCount c (prevSide k) - 1 - (q - c k) =
      c (prevSide k) - 1 - (q - c k) by rw [sideCount, prevSide_prevSide, hcn, add_zero]] at hin
    have := hM.middle (prevSide k) (by rwa [prevSide_prevSide]) _ (by omega) hin
    rwa [nextSide_prevSide, show sideCount c k - 1 - (c (prevSide k) - 1 - (q - c k)) = q by
      rw [sideCount]; omega] at this
  have hR₂ : ∀ {k d}, G.NextCorner k d → min (R k) (c k) ≤ R d := fun {k d} hkd =>
    hglue hkd _ (by rw [sideCount]; omega) fun q hq =>
      hM.out_of_in k q (by omega) (hR k q (by omega))
  suffices hle : ∀ d, H d ≤ R d by
    obtain ⟨hb, hs | hs⟩ := hs
    · obtain ⟨d, hd⟩ := exists_nextCorner hb
      rw [← hH.step h d hd] at hs
      have := hR d p (hs.trans_le (hle d))
      rw [hT hd] at this
      exact (hM.glue h d hd p hp).2 this
    · have := hR (prevSide h) (sideCount c h - 1 - p)
        ((show _ < H (prevSide h) by omega).trans_le (hle _))
      rwa [nextSide_prevSide, show sideCount c h - 1 - (sideCount c h - 1 - p) = p by omega] at this
  by_contra! hex
  obtain ⟨d₀, hd₀⟩ := hex
  set gap : F × Fin 3 → ℤ := fun d => H d - R d with hgap
  obtain ⟨d₁, -, hmax⟩ := univ.exists_max_image gap ⟨d₀, mem_univ _⟩
  obtain ⟨k₀, hk₀, hmin⟩ := (univ.filter fun d => gap d = gap d₁).exists_min_image H ⟨d₁, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hk₀ hmin
  have hpos : 0 < gap k₀ := by
    have := hmax d₀ (mem_univ _)
    simp only [hgap] at this hk₀ ⊢
    omega
  have hback : ∀ a b, G.BoundaryStep a b → gap b = gap k₀ → H b = H k₀ →
      gap a = gap k₀ ∧ H a = H k₀ ∧ (G.IsBoundarySide a → c a + c (prevSide a) = 0) := by
    intro a b hab hgb hHb
    have hga := hmax a (mem_univ _)
    have hma : gap a = gap d₁ → H k₀ ≤ H a := hmin a
    simp only [hgap] at hga hma hgb hk₀ hpos ⊢
    rcases hab.2 with ⟨hla, h⟩ | h
    · have hl : G.IsBoundarySide (nextSide (prevSide a)) := by rwa [nextSide_prevSide]
      have e₁ := hH.step _ b h
      have e₂ := hR₁ h hl
      rw [hugOut, if_pos hl, nextSide_prevSide] at e₁
      rw [nextSide_prevSide] at e₂
      have := hH.reduced a hla
      exact ⟨by omega, by omega, fun _ => by omega⟩
    · have e₁ := hH.step _ b h
      have e₂ := hR₂ h
      rw [hugOut, if_neg hab.1] at e₁
      exact ⟨by omega, by omega, fun ha => absurd ha (not_isBoundarySide_of_nextCorner h).2⟩
  obtain ⟨l, hkl, hl, hn⟩ := hH.grounded k₀ (by simp only [hgap] at hpos; omega)
  obtain ⟨x, hx⟩ : ∃ x, G.BoundaryStep l x := by
    obtain ⟨x, hx⟩ := exists_nextCorner (G := G) (k := prevSide l)
      fun h => hG _ h (by rwa [nextSide_prevSide])
    exact ⟨x, hG l hl, .inl ⟨hl, hx⟩⟩
  have hxk : Relation.ReflTransGen G.BoundaryStep x k₀ :=
    reflTransGen_boundaryStep_symm hG (hkl.tail hx)
  have hall : gap x = gap k₀ ∧ H x = H k₀ := by
    clear hx
    induction hxk using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨rfl, rfl⟩
    | @head a b hab _ ih => exact ⟨(hback a b hab ih.1 ih.2).1, (hback a b hab ih.1 ih.2).2.1⟩
  have := (hback l x hx hall.1 hall.2).2.2 hl
  omega

/-- **Upper bound.** The exponents of flat signings are at most the signed exponent. -/
theorem IsFlatSigning.signingExponent_le [Finite F] (hM : G.IsFlatSigning c M) (hG : G.HasNoEar)
    (hc : G.IsCornerData fun k => (c k : ℤ)) (hH : G.IsHug c H) (h : F × Fin 3) :
    signingExponent c M h ≤ G.signedSide c H h := by
  classical
  rw [← signingExponent_hugSigning c H h, signingExponent, signingExponent]
  have hsub : (range (sideCount c h)).filter (G.hugSigning c H h) ⊆
      (range (sideCount c h)).filter (M h) := fun p hp => by
    simp only [mem_filter, mem_range] at hp ⊢
    exact ⟨hp.1, hM.of_hugSigning hG hc hH hp.1 hp.2⟩
  have := card_le_card hsub
  omega

/-- **Only the least flat signing reaches the signed exponent.** -/
theorem IsFlatSigning.eq_hugSigning [Finite F] (hM : G.IsFlatSigning c M) (hG : G.HasNoEar)
    (hc : G.IsCornerData fun k => (c k : ℤ)) (hH : G.IsHug c H)
    (heq : ∀ h, signingExponent c M h = G.signedSide c H h) {h : F × Fin 3} {p : ℕ}
    (hp : p < sideCount c h) : M h p ↔ G.hugSigning c H h p := by
  classical
  refine ⟨fun h' => ?_, hM.of_hugSigning hG hc hH hp⟩
  have hsub : (range (sideCount c h)).filter (G.hugSigning c H h) ⊆
      (range (sideCount c h)).filter (M h) := fun q hq => by
    simp only [mem_filter, mem_range] at hq ⊢
    exact ⟨hq.1, hM.of_hugSigning hG hc hH hq.1 hq.2⟩
  have he := heq h
  rw [← signingExponent_hugSigning c H h, signingExponent, signingExponent] at he
  have hset := eq_of_subset_of_card_le hsub (by omega)
  exact (mem_filter.1 (hset.superset (mem_filter.2 ⟨mem_range.2 hp, h'⟩))).2

end Canon.TriangleGluing
