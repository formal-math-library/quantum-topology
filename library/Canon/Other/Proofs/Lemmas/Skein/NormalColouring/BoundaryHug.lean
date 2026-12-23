import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.CornerData
import Mathlib.Data.Finset.Max

/-!
# Segments turning along the boundary

On a gluing with at most one boundary side in each face, a hug of a colouring counts, at the side
before each corner, the strands that come from a boundary edge and have turned round the boundary
all the way; it exists when no strand does so up to its other end. Making these strands negative
gives the signed exponent, whose corner coordinates at the first corners vanish. It determines the
colouring.

Corners and directions are those of `Canon.TriangleGluing.NextCorner`: the corner `(f, n)` lies
between the side `n + 1` and, after it, the side `n`.

## Main definitions

* `Canon.TriangleGluing.IsHug`: the numbers of strands turning along the boundary.
* `Canon.TriangleGluing.signedSide`: the signed exponent on a side.

## Main results

* `Canon.TriangleGluing.IsHug.eq_of_signedSide_eq`: the signed exponent determines the colouring.
-/

noncomputable section

namespace Canon.TriangleGluing

variable {E F : Type*} (G : TriangleGluing E F)

/-- The side `h` lies on a boundary edge. -/
def IsBoundarySide (h : F × Fin 3) : Prop := G.IsBoundaryEdge (G.side h.1 h.2)

/-- Two sides of one face do not both lie on the boundary. -/
def HasNoEar : Prop := ∀ h, G.IsBoundarySide h → ¬G.IsBoundarySide (nextSide h)

open scoped Classical in
/-- The strands turning along the boundary that leave the corner `k`. -/
def hugOut (c H : F × Fin 3 → ℕ) (k : F × Fin 3) : ℕ :=
  if G.IsBoundarySide (nextSide k) then c k + H (nextSide k) else min (H k) (c k)

/-- A step along the boundary: to the next corner, or past a boundary edge to the corner after
the first corner there. -/
def BoundaryStep (a b : F × Fin 3) : Prop :=
  ¬G.IsBoundarySide (nextSide a) ∧
    (G.IsBoundarySide a ∧ G.NextCorner (prevSide a) b ∨ G.NextCorner a b)

/-- Numbers `H` of strands turning along the boundary on the first side of each corner of the
colouring `c`, none of which ends turning. -/
structure IsHug (c H : F × Fin 3 → ℕ) : Prop where
  eq_zero_of_first : ∀ k, G.IsBoundarySide (nextSide k) → H k = 0
  step : ∀ k d, G.NextCorner k d → H d = G.hugOut c H k
  le_of_last : ∀ k, G.IsBoundarySide k → H k ≤ c (nextSide k)
  reduced : ∀ k, G.IsBoundarySide k → c k = 0 ∨ H k = 0
  grounded : ∀ k, 0 < H k →
    ∃ l, Relation.ReflTransGen G.BoundaryStep k l ∧ G.IsBoundarySide l ∧ 0 < c l + c (prevSide l)

/-- The number of crossings with the edge of a side. -/
def sideTotal (c : F × Fin 3 → ℕ) (h : F × Fin 3) : ℤ := c h + c (prevSide h)

/-- The turning strands at both ends of the edge of a side. -/
def sideHug (c H : F × Fin 3 → ℕ) (h : F × Fin 3) : ℤ := H (prevSide h) + G.hugOut c H h

open scoped Classical in
/-- The exponent on a side of the greatest state in which the turning strands are negative. -/
def signedSide (c H : F × Fin 3 → ℕ) (h : F × Fin 3) : ℤ :=
  if G.IsBoundarySide h then sideTotal c h
  else sideTotal c h - 2 * min (sideTotal c h) (G.sideHug c H h)

/-- The strands counted twice on the edge of a side. -/
def hugOverlap (c H : F × Fin 3 → ℕ) (h : F × Fin 3) : ℤ :=
  max 0 (G.sideHug c H h - sideTotal c h)

/-- The turning strands on the first side of a corner that turn at that end only. -/
def hugOnce (c H : F × Fin 3 → ℕ) (k : F × Fin 3) : ℤ := H k - G.hugOverlap c H (nextSide k)

variable {G}

/-- A side glued to another is not on the boundary. -/
theorem not_isBoundarySide_of_side_eq [Finite F] {a b : F × Fin 3}
    (h : G.side a.1 a.2 = G.side b.1 b.2) (hne : a ≠ b) : ¬G.IsBoundarySide a := fun ha => by
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.1 ha
  exact hne ((hx.subset (show a ∈ G.incidences (G.side a.1 a.2) from rfl)).trans
    (hx.subset (show b ∈ G.incidences (G.side a.1 a.2) from h.symm)).symm)

/-- A corner whose second side is interior has a next one. -/
theorem exists_nextCorner {k : F × Fin 3} (hk : ¬G.IsBoundarySide k) :
    ∃ d, G.NextCorner k d := by
  obtain ⟨a, b, hab, hset⟩ :=
    Set.ncard_eq_two.1 ((G.ncard_incidences (G.side k.1 k.2)).resolve_left hk)
  have key : ∀ x : F × Fin 3, G.side x.1 x.2 = G.side k.1 k.2 → x ≠ k → ∃ d, G.NextCorner k d :=
    fun x hx hxk => ⟨prevSide x, by
      have h := nextSide_prevSide x
      exact ⟨(congrArg (fun p : F × Fin 3 => G.side p.1 p.2) h).trans hx, h.trans_ne hxk⟩⟩
  have ha : G.side a.1 a.2 = G.side k.1 k.2 := hset.superset (Set.mem_insert a {b})
  have hb : G.side b.1 b.2 = G.side k.1 k.2 :=
    hset.superset (Set.mem_insert_of_mem a (Set.mem_singleton b))
  rcases eq_or_ne a k with rfl | h
  exacts [key b hb hab.symm, key a ha h]

/-- The side after the next corner is on the same interior edge. -/
theorem not_isBoundarySide_of_nextCorner [Finite F] {k d : F × Fin 3} (h : G.NextCorner k d) :
    ¬G.IsBoundarySide (nextSide d) ∧ ¬G.IsBoundarySide k :=
  ⟨not_isBoundarySide_of_side_eq h.1 h.2, not_isBoundarySide_of_side_eq h.1.symm h.2.symm⟩

/-- The two previous sides of a side make its next one. -/
theorem prevSide_prevSide (h : F × Fin 3) : prevSide (prevSide h) = nextSide h := by
  simp only [prevSide, nextSide, add_assoc, show (2 : Fin 3) + 2 = 1 by decide]

/-- The next side of the next one is the previous one. -/
theorem nextSide_nextSide (h : F × Fin 3) : nextSide (nextSide h) = prevSide h := by
  simp only [prevSide, nextSide, add_assoc, show (1 : Fin 3) + 1 = 2 by decide]

namespace IsHug

variable {c H c' H' : F × Fin 3 → ℕ}

/-- The sums along the two sides of an interior edge agree. -/
theorem sideTotal_eq (hc : G.IsCornerData fun k => (c k : ℤ)) {k d : F × Fin 3}
    (h : G.NextCorner k d) : sideTotal c (nextSide d) = sideTotal c k := by
  simpa [sideTotal] using hc (nextSide d) k h.1

/-- The turning strands at the two ends of an edge are seen from both sides. -/
theorem sideHug_eq (hH : G.IsHug c H) {k d : F × Fin 3} (h : G.NextCorner k d) :
    G.sideHug c H (nextSide d) = G.sideHug c H k := by
  have h' : G.NextCorner (nextSide d) (prevSide k) := by
    have hk := nextSide_prevSide k
    exact ⟨(congrArg (fun p : F × Fin 3 => G.side p.1 p.2) hk).trans h.1.symm,
      hk.trans_ne h.2.symm⟩
  rw [sideHug, sideHug, prevSide_nextSide, hH.step _ _ h', hH.step _ _ h]
  exact add_comm _ _

/-- Passing to the next corner, the strands turning at one end only are those leaving. -/
theorem hugOnce_next (hH : G.IsHug c H) (hc : G.IsCornerData fun k => (c k : ℤ))
    {k d : F × Fin 3} (h : G.NextCorner k d) :
    G.hugOnce c H d = G.hugOut c H k - G.hugOverlap c H k := by
  rw [hugOnce, hH.step _ _ h, hugOverlap, hugOverlap, sideHug_eq hH h, sideTotal_eq hc h]

/-- In a face without boundary sides the strands turning once are found backwards from the signed
exponent. -/
theorem hugOnce_eq_max (k : F × Fin 3) (h₀ : ¬G.IsBoundarySide k)
    (h₁ : ¬G.IsBoundarySide (nextSide k)) (h₂ : ¬G.IsBoundarySide (prevSide k)) :
    2 * G.hugOnce c H k = max (2 * (G.hugOut c H k - G.hugOverlap c H k))
      (G.signedSide c H (prevSide k) - G.signedSide c H k - G.signedSide c H (nextSide k)) := by
  have h₃ : ¬G.IsBoundarySide (nextSide (nextSide k)) := by rwa [nextSide_nextSide]
  have h₄ : ¬G.IsBoundarySide (nextSide (prevSide k)) := by rwa [nextSide_prevSide]
  simp only [hugOnce, signedSide, if_neg h₀, if_neg h₁, if_neg h₂, hugOverlap, sideHug, sideTotal,
    hugOut, if_neg h₃, if_neg h₄, prevSide_nextSide, prevSide_prevSide]
  omega

/-- Beside a boundary side the strands turning once pass the middle corner unchanged, and the ends
on the boundary edge are taken off past it. -/
theorem hugOnce_last (hG : G.HasNoEar) (hH : G.IsHug c H) {l : F × Fin 3}
    (hl : G.IsBoundarySide l) :
    G.hugOnce c H (nextSide l) =
        G.hugOut c H (nextSide l) - G.hugOverlap c H (nextSide l) ∧
      G.hugOnce c H l = max 0 (G.hugOut c H (prevSide l) - G.hugOverlap c H (prevSide l) -
        G.signedSide c H l) := by
  have h₁ : ¬G.IsBoundarySide (nextSide l) := hG l hl
  have h₂ : ¬G.IsBoundarySide (prevSide l) := fun h => hG _ h (by rwa [nextSide_prevSide])
  have hz := hH.eq_zero_of_first (prevSide l) (by rwa [nextSide_prevSide])
  have hle := hH.le_of_last l hl
  have hred := hH.reduced l hl
  have h₃ : ¬G.IsBoundarySide (nextSide (nextSide l)) := by rwa [nextSide_nextSide]
  have h₄ : G.IsBoundarySide (nextSide (prevSide l)) := by rwa [nextSide_prevSide]
  have h₅ : G.IsBoundarySide (nextSide (nextSide (nextSide l))) := by
    rwa [nextSide_nextSide_nextSide]
  simp only [hugOnce, signedSide, if_pos hl, hugOverlap, sideHug, sideTotal, hugOut, if_neg h₁,
    if_neg h₃, if_pos h₄, if_pos h₅, nextSide_nextSide, nextSide_prevSide, prevSide_nextSide,
    prevSide_prevSide]
  omega

/-- The corner coordinate of the signed exponent at a first corner vanishes. -/
theorem signedSide_first (hG : G.HasNoEar) (hH : G.IsHug c H) {l : F × Fin 3}
    (hl : G.IsBoundarySide l) :
    G.signedSide c H (prevSide l) + G.signedSide c H l = G.signedSide c H (nextSide l) := by
  have h₁ : ¬G.IsBoundarySide (nextSide l) := hG l hl
  have h₂ : ¬G.IsBoundarySide (prevSide l) := fun h => hG _ h (by rwa [nextSide_prevSide])
  have hz := hH.eq_zero_of_first (prevSide l) (by rwa [nextSide_prevSide])
  have hle := hH.le_of_last l hl
  have hred := hH.reduced l hl
  have h₃ : ¬G.IsBoundarySide (nextSide (nextSide l)) := by rwa [nextSide_nextSide]
  have h₄ : G.IsBoundarySide (nextSide (prevSide l)) := by rwa [nextSide_prevSide]
  simp only [signedSide, if_pos hl, sideHug, sideTotal, hugOut, if_neg h₁, if_neg h₂,
    if_neg h₃, if_pos h₄, nextSide_prevSide, prevSide_nextSide, prevSide_prevSide]
  omega

/-- The number of crossings is found from the signed exponent and the strands turning once. -/
theorem sideTotal_eq_ite (h : F × Fin 3) (hb : ¬G.IsBoundarySide h) :
    sideTotal c h =
      if -(G.sideHug c H h - 2 * G.hugOverlap c H h) ≤ G.signedSide c H h then
        G.signedSide c H h + 2 * (G.sideHug c H h - 2 * G.hugOverlap c H h)
      else -G.signedSide c H h := by
  have : 0 ≤ sideTotal c h := by simp [sideTotal]; positivity
  simp only [signedSide, if_neg hb, hugOverlap]
  split_ifs <;> omega

/-- The turning strands at both ends less twice those counted twice, from the two corners. -/
theorem sideHug_sub_hugOverlap (hH : G.IsHug c H) (hc : G.IsCornerData fun k => (c k : ℤ))
    {k d : F × Fin 3} (h : G.NextCorner k d) :
    G.sideHug c H k - 2 * G.hugOverlap c H k =
      G.hugOnce c H (prevSide k) + G.hugOnce c H d := by
  rw [hugOnce_next hH hc h, hugOnce, nextSide_prevSide, sideHug]
  ring

/-- The strands turning once of a turning corner are at most all of them, and at least none. -/
theorem hugOnce_le (k : F × Fin 3) : G.hugOnce c H k ≤ H k := by
  simp [hugOnce, hugOverlap]

/-- The strands turning at one end only are not negative in number. -/
theorem hugOnce_nonneg (hH : G.IsHug c H) (k : F × Fin 3) :
    0 ≤ G.hugOnce c H k := by
  have := hH.le_of_last (prevSide k)
  simp only [hugOnce, hugOverlap, sideHug, prevSide_nextSide, sideTotal, hugOut,
    nextSide_prevSide] at *
  split_ifs with h
  · rw [nextSide_nextSide] at h ⊢
    have := this h
    omega
  · omega

/-- Passing past a corner, the strands turning once are found from the signed exponent: a
monotone map that does not enlarge differences, and takes off the ends on a boundary edge. -/
theorem exists_hugOnce_eq [Finite F] (hG : G.HasNoEar) (hH : G.IsHug c H)
    (hH' : G.IsHug c' H') (hc : G.IsCornerData fun k => (c k : ℤ))
    (hc' : G.IsCornerData fun k => (c' k : ℤ))
    (hs : ∀ h, G.signedSide c H h = G.signedSide c' H' h) {k : F × Fin 3}
    (hk : ¬G.IsBoundarySide (nextSide k)) :
    ∃ d, G.BoundaryStep k d ∧
      ((G.IsBoundarySide k ∧
        G.hugOnce c H k = max 0 (G.hugOnce c H d - sideTotal c k) ∧
        G.hugOnce c' H' k = max 0 (G.hugOnce c' H' d - sideTotal c k)) ∨
      (¬G.IsBoundarySide k ∧ ∃ b : ℤ,
        2 * G.hugOnce c H k = max (2 * G.hugOnce c H d) b ∧
        2 * G.hugOnce c' H' k = max (2 * G.hugOnce c' H' d) b) ∨
      (¬G.IsBoundarySide k ∧ G.hugOnce c H k = G.hugOnce c H d ∧
        G.hugOnce c' H' k = G.hugOnce c' H' d)) := by
  by_cases hl : G.IsBoundarySide k
  · obtain ⟨d, hd⟩ := exists_nextCorner (G := G) (k := prevSide k)
      fun h => hG _ h (by rwa [nextSide_prevSide])
    refine ⟨d, ⟨hk, .inl ⟨hl, hd⟩⟩, .inl ⟨hl, ?_, ?_⟩⟩
    · rw [(hugOnce_last hG hH hl).2, hugOnce_next hH hc hd]
      simp [signedSide, hl]
    · rw [(hugOnce_last hG hH' hl).2, hugOnce_next hH' hc' hd, ← hs k]
      simp [signedSide, hl]
  obtain ⟨d, hd⟩ := exists_nextCorner hl
  refine ⟨d, ⟨hk, .inr hd⟩, .inr ?_⟩
  by_cases hm : G.IsBoundarySide (prevSide k)
  · refine .inr ⟨hl, ?_, ?_⟩
    · rw [hugOnce_next hH hc hd]
      simpa using (hugOnce_last hG hH hm).1
    · rw [hugOnce_next hH' hc' hd]
      simpa using (hugOnce_last hG hH' hm).1
  · refine .inl ⟨hl, G.signedSide c H (prevSide k) - G.signedSide c H k -
      G.signedSide c H (nextSide k), ?_, ?_⟩
    · rw [hugOnce_next hH hc hd]
      exact hugOnce_eq_max k hl hk hm
    · rw [hugOnce_next hH' hc' hd, hs, hs, hs]
      exact hugOnce_eq_max k hl hk hm

/-- A step along the boundary is unique. -/
theorem boundaryStep_unique [Finite F] {a b b' : F × Fin 3} (h : G.BoundaryStep a b)
    (h' : G.BoundaryStep a b') : b = b' := by
  rcases h.2 with ⟨hl, hb⟩ | hb <;> rcases h'.2 with ⟨hl', hb'⟩ | hb'
  · exact G.nextCorner_rightUnique hb hb'
  · exact absurd hl (not_isBoundarySide_of_nextCorner hb').2
  · exact absurd hl' (not_isBoundarySide_of_nextCorner hb).2
  · exact G.nextCorner_rightUnique hb hb'

/-- The strands turning once are determined by the signed exponent. -/
theorem hugOnce_eq [Finite F] (hG : G.HasNoEar) (hH : G.IsHug c H) (hH' : G.IsHug c' H')
    (hc : G.IsCornerData fun k => (c k : ℤ)) (hc' : G.IsCornerData fun k => (c' k : ℤ))
    (hs : ∀ h, G.signedSide c H h = G.signedSide c' H' h) {k : F × Fin 3}
    (hk : ¬G.IsBoundarySide (nextSide k)) : G.hugOnce c H k = G.hugOnce c' H' k := by
  suffices ∀ {c H c' H' : F × Fin 3 → ℕ}, G.IsHug c H → G.IsHug c' H' →
      G.IsCornerData (fun k => (c k : ℤ)) → G.IsCornerData (fun k => (c' k : ℤ)) →
      (∀ h, G.signedSide c H h = G.signedSide c' H' h) → ∀ k, ¬G.IsBoundarySide (nextSide k) →
      G.hugOnce c H k ≤ G.hugOnce c' H' k from
    le_antisymm (this hH hH' hc hc' hs k hk) (this hH' hH hc' hc (fun h => (hs h).symm) k hk)
  intro c H c' H' hH hH' hc hc' hs k₀ hk₀
  by_contra! hlt
  classical
  have := Fintype.ofFinite F
  set K := Finset.univ.filter fun k : F × Fin 3 => ¬G.IsBoundarySide (nextSide k)
  obtain ⟨k₁, hk₁, hmax₁⟩ := K.exists_max_image
    (fun k => G.hugOnce c H k - G.hugOnce c' H' k) ⟨k₀, by simp [K, hk₀]⟩
  set D := G.hugOnce c H k₁ - G.hugOnce c' H' k₁ with hD
  have hDpos : 0 < D := by
    have := hmax₁ k₀ (by simp [K, hk₀])
    omega
  obtain ⟨k, hkS, hmax⟩ := (K.filter
    fun k => G.hugOnce c H k - G.hugOnce c' H' k = D).exists_max_image
    (G.hugOnce c H) ⟨k₁, by simp [hk₁, hD]⟩
  simp only [Finset.mem_filter, K, Finset.mem_univ, true_and] at hkS
  have hstep : ∀ a, ¬G.IsBoundarySide (nextSide a) → G.hugOnce c H a - G.hugOnce c' H' a = D →
      G.hugOnce c H a = G.hugOnce c H k → ∀ b, G.BoundaryStep a b →
      ¬G.IsBoundarySide (nextSide b) ∧ G.hugOnce c H b - G.hugOnce c' H' b = D ∧
        G.hugOnce c H b = G.hugOnce c H k ∧ (G.IsBoundarySide a → sideTotal c a = 0) := by
    intro a ha haD hak b hb
    have hb' : ¬G.IsBoundarySide (nextSide b) := by
      rcases hb.2 with ⟨-, h⟩ | h <;> exact (not_isBoundarySide_of_nextCorner h).1
    obtain ⟨d, hd, hcase⟩ := exists_hugOnce_eq hG hH hH' hc hc' hs ha
    obtain rfl := boundaryStep_unique hb hd
    have h0 : 0 ≤ sideTotal c a := by simp [sideTotal]; positivity
    have hle := hmax₁ b (by simp [K, hb'])
    have key : G.hugOnce c H b - G.hugOnce c' H' b = D ∧
        G.hugOnce c H a ≤ G.hugOnce c H b ∧
        (G.IsBoundarySide a → G.hugOnce c H a + sideTotal c a ≤ G.hugOnce c H b) := by
      rcases hcase with ⟨-, h₁, h₂⟩ | ⟨hna, e, h₁, h₂⟩ | ⟨hna, h₁, h₂⟩
      · exact ⟨by omega, by omega, fun _ => by omega⟩
      · exact ⟨by omega, by omega, fun h => absurd h hna⟩
      · exact ⟨by omega, by omega, fun h => absurd h hna⟩
    have hbk := hmax b (by simp [K, hb', key.1])
    exact ⟨hb', key.1, by omega, fun h => by have := key.2.2 h; omega⟩
  have hpath : ∀ a, Relation.ReflTransGen G.BoundaryStep k a → ¬G.IsBoundarySide (nextSide a) ∧
      G.hugOnce c H a - G.hugOnce c' H' a = D ∧ G.hugOnce c H a = G.hugOnce c H k := by
    intro a ha
    induction ha with
    | refl => exact ⟨hkS.1, hkS.2, rfl⟩
    | tail _ hb ih =>
      obtain ⟨h₁, h₂, h₃, -⟩ := hstep _ ih.1 ih.2.1 ih.2.2 _ hb
      exact ⟨h₁, h₂, h₃⟩
  have hpos : 0 < G.hugOnce c H k := by
    have := hugOnce_nonneg (G := G) hH' k
    omega
  have hHk : 0 < H k := by
    have := hugOnce_le (G := G) (c := c) (H := H) k
    omega
  obtain ⟨l, hl, hlb, hln⟩ := hH.grounded k hHk
  obtain ⟨h₁, h₂, h₃⟩ := hpath l hl
  obtain ⟨d, hd, -⟩ := exists_hugOnce_eq hG hH hH' hc hc' hs h₁
  have := (hstep l h₁ h₂ h₃ d hd).2.2.2 hlb
  simp only [sideTotal] at this
  omega

/-- **The signed exponent determines the colouring.** -/
theorem eq_of_signedSide_eq [Finite F] (hG : G.HasNoEar) (hH : G.IsHug c H) (hH' : G.IsHug c' H')
    (hc : G.IsCornerData fun k => (c k : ℤ)) (hc' : G.IsCornerData fun k => (c' k : ℤ))
    (hs : ∀ h, G.signedSide c H h = G.signedSide c' H' h) : c = c' := by
  have htot : ∀ h, sideTotal c h = sideTotal c' h := fun h => by
    by_cases hb : G.IsBoundarySide h
    · simpa [signedSide, hb] using hs h
    obtain ⟨d, hd⟩ := exists_nextCorner hb
    rw [sideTotal_eq_ite (G := G) (H := H) h hb, sideTotal_eq_ite (G := G) (H := H') h hb,
      sideHug_sub_hugOverlap hH hc hd, sideHug_sub_hugOverlap hH' hc' hd,
      hugOnce_eq hG hH hH' hc hc' hs (not_isBoundarySide_of_nextCorner hd).1,
      hugOnce_eq hG hH hH' hc hc' hs (by rwa [nextSide_prevSide]), hs h]
  funext k
  have h₁ := htot k
  have h₂ := htot (nextSide k)
  have h₃ := htot (prevSide k)
  simp only [sideTotal, prevSide_nextSide, prevSide_prevSide] at h₁ h₂ h₃
  omega

end IsHug

end Canon.TriangleGluing
