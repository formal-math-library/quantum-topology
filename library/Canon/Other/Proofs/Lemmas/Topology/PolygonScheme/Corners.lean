import Canon.Other.Proofs.Lemmas.Combinatorics.CyclicPairs
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Rigidity
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Words
import Mathlib.GroupTheory.Perm.List

/-!
# The corners of a separated polygon

A corner of a separated polygon is named by the side that starts at it. At most one glued side
ends there, and across it the corner is seen from the sheet shifted by its weight, the colour of
the corner, as another corner. So two corners of sheets are one point exactly when they are equal
or one is the other seen from across.

## Main definitions

* `Canon.PolygonScheme.nextSide`: the side after a side;
* `Canon.PolygonScheme.cornerColour`, `Canon.PolygonScheme.crossCorner`.

## Main results

* `Canon.PolygonScheme.IsSeparated.eq_or_cross_of_corner_eq`
-/

noncomputable section

open Set

namespace Canon

namespace PolygonScheme

variable {α : Type} {G : Type*} (P : PolygonScheme Unit α G)

open scoped Classical in
/-- The side after a side round the polygon; other sides stay. -/
def nextSide : Equiv.Perm (α × Bool) :=
  (P.word ()).formPerm

variable {P} in
theorem isGlued_iff {a : α × Bool} :
    P.IsGlued a ↔ a ∈ P.word () ∧ flipSide a ∈ P.word () :=
  ⟨fun ⟨⟨_, h⟩, _, h'⟩ => ⟨h, h'⟩, fun h => ⟨⟨(), h.1⟩, (), h.2⟩⟩

theorem nextSide_mem_iff {a : α × Bool} : P.nextSide a ∈ P.word () ↔ a ∈ P.word () := by
  classical exact List.formPerm_mem_iff_mem

theorem nextSide_symm_mem_iff {a : α × Bool} :
    P.nextSide.symm a ∈ P.word () ↔ a ∈ P.word () := by
  rw [← nextSide_mem_iff, Equiv.apply_symm_apply]

open scoped Classical in
/-- The weight of the glued side that ends at a corner. -/
def cornerColour [Group G] (c : α × Bool) : G :=
  if P.IsGlued c then P.weight c
  else if P.IsGlued (P.nextSide.symm c) then P.weight (P.nextSide.symm c) else 1

open scoped Classical in
/-- The corner seen from across the glued side that ends at it. -/
def crossCorner (c : α × Bool) : α × Bool :=
  if P.IsGlued c then P.nextSide (flipSide c)
  else if P.IsGlued (P.nextSide.symm c) then flipSide (P.nextSide.symm c) else c

namespace IsSeparated

variable {P} (hP : P.IsSeparated)
include hP

theorem isSide_nextSide {k : ℕ} {a : α × Bool} (hk : P.IsSide () k a) :
    P.IsSide () ((k + 1) % (P.word ()).length) (P.nextSide a) := by
  classical
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hk
  rw [IsSide, nextSide, List.formPerm_apply_getElem _ hP.nodup _ hlt]
  exact List.getElem?_eq_getElem _

/-- Neighbours round the polygon are a side and the next one. -/
theorem eq_nextSide_of_mem_zip {a b : α × Bool}
    (h : (a, b) ∈ (P.word ()).zip ((P.word ()).rotate 1)) :
    a ∈ P.word () ∧ b = P.nextSide a := by
  classical
  refine ⟨(mem_of_mem_zip_rotate_one h).1, ?_⟩
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 h
  rw [List.getElem_zip, Prod.mk.injEq, List.getElem_rotate] at e
  rw [nextSide, ← e.1, List.formPerm_apply_getElem _ hP.nodup, e.2]

theorem not_isGlued_nextSide {a : α × Bool} (ha : P.IsGlued a) : ¬P.IsGlued (P.nextSide a) := by
  intro hb
  rw [isGlued_iff] at ha hb
  obtain ⟨k, hk⟩ := List.getElem?_of_mem ha.1
  exact hP.separated hk (hP.isSide_nextSide hk) ha.2 hb.2

theorem not_isGlued_nextSide_symm {a : α × Bool} (ha : P.IsGlued a) :
    ¬P.IsGlued (P.nextSide.symm a) := fun h =>
  hP.not_isGlued_nextSide h (by rwa [Equiv.apply_symm_apply])

theorem crossCorner_crossCorner (c : α × Bool) : P.crossCorner (P.crossCorner c) = c := by
  classical
  by_cases hc : P.IsGlued c
  · have h1 : ¬P.IsGlued (P.nextSide (flipSide c)) := hP.not_isGlued_nextSide hc.flip
    simp [crossCorner, hc, h1, hc.flip]
  by_cases hp : P.IsGlued (P.nextSide.symm c)
  · simp [crossCorner, hc, hp, hp.flip]
  · simp [crossCorner, hc, hp]

theorem crossCorner_nextSide {a : α × Bool} (ha : P.IsGlued a) :
    P.crossCorner (P.nextSide a) = flipSide a := by
  simp [crossCorner, hP.not_isGlued_nextSide ha, ha]

variable [Group G]

theorem cornerColour_crossCorner (c : α × Bool) :
    P.cornerColour (P.crossCorner c) = (P.cornerColour c)⁻¹ := by
  classical
  by_cases hc : P.IsGlued c
  · have h1 : ¬P.IsGlued (P.nextSide (flipSide c)) := hP.not_isGlued_nextSide hc.flip
    simp [crossCorner, cornerColour, hc, h1, hc.flip]
  by_cases hp : P.IsGlued (P.nextSide.symm c)
  · simp [crossCorner, cornerColour, hc, hp, hp.flip]
  · simp [crossCorner, cornerColour, hc, hp]

/-- The end of a glued side colours its corner. -/
theorem cornerColour_nextSide {a : α × Bool} (ha : P.IsGlued a) :
    P.cornerColour (P.nextSide a) = P.weight a := by
  simp [cornerColour, hP.not_isGlued_nextSide ha, ha]

/-- A side ends where the next one starts. -/
theorem sidePt_one {a : α × Bool} (ha : a ∈ P.word ()) (g : G) :
    P.sidePt g a 1 = P.sidePt g (P.nextSide a) 0 := by
  obtain ⟨k, hk⟩ := List.getElem?_of_mem ha
  rw [hP.sidePt_eq hk, hP.sidePt_eq (hP.isSide_nextSide hk)]
  congr 1
  rw [polygonPoint_eq_polygonPoint_iff (by have := hP.two_le; omega)]
  refine ⟨((k + 1) / (P.word ()).length : ℕ), ?_⟩
  rw [Int.cast_natCast]
  have := congrArg (Nat.cast : ℕ → ℝ) (Nat.mod_add_div (k + 1) (P.word ()).length)
  push_cast at this
  linarith

/-- The two sides of one label have the same points, a weight apart. -/
theorem sidePt_flipSide {a : α × Bool} (ha : P.IsGlued a) (g : G) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    P.sidePt g a s = P.sidePt (g * P.weight a) (flipSide a) (1 - s) := by
  obtain ⟨k, hk⟩ := List.getElem?_of_mem (isGlued_iff.1 ha).1
  obtain ⟨l, hl⟩ := List.getElem?_of_mem (isGlued_iff.1 ha).2
  rw [hP.sidePt_eq hk, hP.sidePt_eq hl]
  exact P.pt_eq_of_isSide hk hl hs g

/-- Two corners of sheets that are one point are equal, or each is the other seen from across a
glued side. -/
theorem eq_or_cross_of_corner_eq {c c' : α × Bool} (hc : c ∈ P.word ()) (hc' : c' ∈ P.word ())
    {g g' : G} (h : P.sidePt g c 0 = P.sidePt g' c' 0) :
    (g = g' ∧ c = c') ∨ ((P.IsGlued c ∨ P.IsGlued (P.nextSide.symm c)) ∧
      g' = g * P.cornerColour c ∧ c' = P.crossCorner c) := by
  classical
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hc
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hc'
  rw [hP.sidePt_eq hi, hP.sidePt_eq hj, hP.pt_eq_pt_iff] at h
  set n := (P.word ()).length with hn
  have hn0 : n ≠ 0 := by have := hP.two_le; omega
  -- a corner on a side is one of its ends
  have key : ∀ {q k : ℕ} {e a : α × Bool} {t : ℝ}, P.IsSide () q e → P.IsSide () k a →
      t ∈ Icc (0 : ℝ) 1 → polygonPoint n ((q : ℝ) + 0) = polygonPoint n (k + t) →
      (t = 0 ∧ e = a) ∨ (t = 1 ∧ e = P.nextSide a) := by
    intro q k e a t hq hk ht he
    obtain ⟨m, hm⟩ := (polygonPoint_eq_polygonPoint_iff hn0).1 he
    have hd : ((((q : ℤ) - k - m * n : ℤ)) : ℝ) = t := by push_cast; linarith
    have h0 : (0 : ℤ) ≤ (q : ℤ) - k - m * n := by exact_mod_cast hd.symm ▸ ht.1
    have h1 : (q : ℤ) - k - m * n ≤ 1 := by exact_mod_cast hd.symm ▸ ht.2
    have hqn : (q : ℤ) < n := by exact_mod_cast hq.lt_length
    rcases (by omega : (q : ℤ) - k - m * n = 0 ∨ (q : ℤ) - k - m * n = 1) with h | h
    · have hqk : q = k := by
        have hq2 : (q : ℤ) % n = k % n := by
          rw [show (q : ℤ) = k + m * n by omega, Int.add_mul_emod_self_right]
        rw [Int.emod_eq_of_lt (by omega) hqn, Int.emod_eq_of_lt (by omega)
          (by exact_mod_cast hk.lt_length)] at hq2
        exact_mod_cast hq2
      subst hqk
      exact .inl ⟨by rw [← hd, h]; simp, Option.some_injective _ (hq.symm.trans hk)⟩
    · have hqk : q = (k + 1) % n := by
        have hq2 : (q : ℤ) % n = (k + 1 : ℤ) % n := by
          rw [show (q : ℤ) = (k + 1) + m * n by omega, Int.add_mul_emod_self_right]
        rw [Int.emod_eq_of_lt (by omega) hqn] at hq2
        exact_mod_cast hq2
      subst hqk
      exact .inr ⟨by rw [← hd, h]; simp,
        Option.some_injective _ (hq.symm.trans (hP.isSide_nextSide hk))⟩
  rcases h with ⟨hg, h⟩ | ⟨g₀, ⟨⟩, ⟨⟩, k, l, a, s, hk, hl, hs, hx, hy⟩
  · refine .inl ⟨hg, ?_⟩
    rcases key hi hj (t := 0) ⟨le_rfl, zero_le_one⟩ h with ⟨-, e⟩ | ⟨e, -⟩
    exacts [e, absurd e zero_ne_one]
  · right
    obtain rfl : g = g₀ := congrArg (fun p => p.1.1) hx
    obtain rfl : g' = g * P.weight a := congrArg (fun p => p.1.1) hy
    have ha : P.IsGlued a := isGlued_iff.2 ⟨hk.mem, hl.mem⟩
    rcases key hi hk hs (congrArg (fun p => p.2) hx) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases key hj hl (t := 1 - 0) (by simp) (congrArg (fun p => p.2) hy) with ⟨e, -⟩ | ⟨-, e⟩
      · norm_num at e
      · exact ⟨.inl ha, by simp [cornerColour, ha], by simp [crossCorner, ha, e]⟩
    · rcases key hj hl (t := 1 - 1) (by simp) (congrArg (fun p => p.2) hy) with ⟨-, e⟩ | ⟨e, -⟩
      · exact ⟨.inr (by rwa [Equiv.symm_apply_apply]), by rw [hP.cornerColour_nextSide ha],
          by rw [hP.crossCorner_nextSide ha, e]⟩
      · norm_num at e

end IsSeparated

end PolygonScheme

end Canon

end
