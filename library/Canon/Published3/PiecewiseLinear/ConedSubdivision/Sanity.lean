/-
Tests for the extension of a subdivision by coning.
-/
import Canon.Lemmas.PiecewiseLinear.RealSegment
import Canon.Published3.PiecewiseLinear.ConedSubdivision
import Mathlib.Tactic

/-!
# Tests for the subdivision by coning

* When the centres are interior points, the new simplices are spanned by the centres of increasing
  series of simplices of `K` and by a simplex of `B` in their boundaries.
* The simplices of the subdivision cover the space of `K`.
* A segment becomes the segment broken at its centre, and a complex that is subdivided already gets
  no new simplices.
-/

namespace Published3.ConedSubdivisionSanity

open Geometry

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K B : SimplicialComplex ℝ E} {Z : Set E}
  {c : Finset E → E}

/-- When the centres are interior points, a simplex of the subdivision is spanned by a simplex `r`
of `B`, or by none, and by the centres of an increasing series of simplices of `K` which do not lie
in `Z` and have `r` in their boundaries. -/
theorem isConedFace_iff
    (hc : ∀ t ∈ K.faces, ¬ convexHull ℝ (t : Set E) ⊆ Z →
      c t ∈ convexHull ℝ (t : Set E) ∧ ∀ u ⊂ t, c t ∉ convexHull ℝ (u : Set E)) {s : Finset E} :
    IsConedFace K B Z c s ↔ ∃ (r : Finset E) (S : Finset (Finset E)), (r = ∅ ∨ r ∈ B.faces) ∧
      (∀ t ∈ S, t ∈ K.faces ∧ ¬ convexHull ℝ (t : Set E) ⊆ Z ∧
        ∃ u ⊂ t, (r : Set E) ⊆ convexHull ℝ (u : Set E)) ∧
      IsChain (· ⊆ ·) (S : Set (Finset E)) ∧
      (s : Set E) = (r : Set E) ∪ c '' (S : Set (Finset E)) := by
  classical
  constructor
  · intro h
    induction h with
    | base hs => exact ⟨_, ∅, Or.inr hs, by simp, by simp, by simp⟩
    | empty => exact ⟨∅, ∅, Or.inl rfl, by simp, by simp, by simp⟩
    | @cone t u s s' ht hZ hu hs hsu hs' ih =>
      obtain ⟨r, S, hr, hS, hch, e⟩ := ih
      have key : ∀ t' ∈ S, t' ⊆ u := fun t' ht' => by
        obtain ⟨ht1, ht2, -⟩ := hS t' ht'
        have h1 : c t' ∈ convexHull ℝ (u : Set E) := hsu (e ▸ Or.inr ⟨t', ht', rfl⟩)
        have hu' : u ∈ K.faces := K.down_closed ht hu.1
          (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨_, h1⟩))
        have h2 := K.inter_subset_convexHull ht1 hu' ⟨(hc t' ht1 ht2).1, h1⟩
        by_contra h3
        refine (hc t' ht1 ht2).2 (t' ∩ u) ⟨Finset.inter_subset_left, fun h4 => h3 fun x hx =>
          (Finset.mem_inter.1 (h4 hx)).2⟩ ?_
        rwa [Finset.coe_inter]
      refine ⟨r, insert t S, hr, ?_, ?_, ?_⟩
      · rintro t' ht'
        rcases Finset.mem_insert.1 ht' with rfl | ht'
        · exact ⟨ht, hZ, u, hu, fun x hx => hsu (e ▸ Or.inl hx)⟩
        · exact hS t' ht'
      · rw [Finset.coe_insert]
        exact hch.insert fun t' ht' _ => Or.inr ((key t' ht').trans hu.1)
      · rw [hs', e, Finset.coe_insert, Set.image_insert_eq, Set.union_insert]
  · rintro ⟨r, S, hr, hS, hch, e⟩
    induction hn : S.card generalizing S s with
    | zero =>
      rw [Finset.card_eq_zero.1 hn, Finset.coe_empty, Set.image_empty, Set.union_empty,
        Finset.coe_inj] at e
      rcases hr with hr | hr
      · exact e ▸ hr ▸ .empty
      · exact e ▸ .base hr
    | succ n ih =>
      -- a nonempty increasing series has a greatest member
      have hmax : ∀ S' ⊆ S, S'.Nonempty → ∃ t ∈ S', ∀ t' ∈ S', t' ⊆ t := fun S' hS' hne => by
        obtain ⟨t, ht⟩ := S'.exists_maximal hne
        refine ⟨t, ht.prop, fun t' ht' => ?_⟩
        rcases hch.total (hS' ht.prop) (hS' ht') with h | h
        · exact ht.le_of_ge ht' h
        · exact h
      obtain ⟨t, ht, htmax⟩ := hmax S subset_rfl (Finset.card_pos.1 (hn ▸ n.succ_pos))
      obtain ⟨ht1, ht2, u, hu, hru⟩ := hS t ht
      have ih' := ih (s := r ∪ (S.erase t).image c) (S.erase t)
        (fun t' ht' => hS t' (Finset.mem_of_mem_erase ht')) (hch.mono (by simp)) (by simp)
        (by rw [Finset.card_erase_of_mem ht, hn]; rfl)
      have e' : (s : Set E) = insert (c t) ((r ∪ (S.erase t).image c : Finset E) : Set E) := by
        rw [e, Finset.coe_union, Finset.coe_image, ← Set.union_insert, ← Set.image_insert_eq,
          ← Finset.coe_insert, Finset.insert_erase ht]
      rcases (S.erase t).eq_empty_or_nonempty with h0 | h0
      · refine .cone ht1 ht2 hu ih' ?_ e'
        rwa [h0, Finset.image_empty, Finset.union_empty]
      · obtain ⟨t', ht', hmax'⟩ := hmax _ (Finset.erase_subset t S) h0
        have ht'' := Finset.mem_erase.1 ht'
        obtain ⟨-, -, u', hu', hru'⟩ := hS t' ht''.2
        refine .cone ht1 ht2 ((htmax t' ht''.2).ssubset_of_ne ht''.1) ih' ?_ e'
        rw [Finset.coe_union, Set.union_subset_iff, Finset.coe_image]
        refine ⟨hru'.trans (convexHull_mono hu'.1), ?_⟩
        rintro _ ⟨v, hv, rfl⟩
        have hv' := hS v (Finset.mem_of_mem_erase hv)
        exact convexHull_mono (hmax' v hv) (hc v hv'.1 hv'.2.1).1

/-- Every point of a simplex lies on a segment from a given point of the simplex to its boundary. -/
theorem exists_mem_segment {t : Finset E} {x p : E} (hx : x ∈ convexHull ℝ (t : Set E))
    (hp : p ∈ convexHull ℝ (t : Set E)) (hne : x ≠ p) :
    ∃ u ⊂ t, ∃ y ∈ convexHull ℝ (u : Set E), x ∈ segment ℝ p y := by
  classical
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
  obtain ⟨z, hz0, hz1, rfl⟩ := Finset.mem_convexHull'.1 hp
  obtain ⟨v, hv, hwz⟩ : ∃ v ∈ t, w v < z v := by
    by_contra! h
    have h1 := (Finset.sum_eq_sum_iff_of_le h).1 (hz1.trans hw1.symm)
    exact hne (Finset.sum_congr rfl fun v hv => by rw [h1 v hv])
  have hvT : v ∈ t.filter fun v => 0 < z v := Finset.mem_filter.2 ⟨hv, (hw0 v hv).trans_lt hwz⟩
  obtain ⟨v₀, hv₀, hmin⟩ := Finset.exists_min_image _ (fun v => w v / z v) ⟨v, hvT⟩
  have hv₀' := Finset.mem_filter.1 hv₀
  set a := w v₀ / z v₀ with ha
  have ha0 : 0 ≤ a := div_nonneg (hw0 _ hv₀'.1) hv₀'.2.le
  have ha1 : a < 1 := (hmin v hvT).trans_lt ((div_lt_one ((hw0 v hv).trans_lt hwz)).2 hwz)
  have hpos : ∀ v ∈ t, 0 ≤ w v - a * z v := fun v hv => by
    rcases (hz0 v hv).eq_or_lt with h | h
    · rw [← h, mul_zero, sub_zero]
      exact hw0 v hv
    · have h1 := (le_div_iff₀ h).1 (hmin v (Finset.mem_filter.2 ⟨hv, h⟩))
      linarith
  have hzero : w v₀ - a * z v₀ = 0 := by
    rw [ha, div_mul_cancel₀ _ hv₀'.2.ne', sub_self]
  refine ⟨t.erase v₀, Finset.erase_ssubset hv₀'.1,
    ∑ v ∈ t.erase v₀, ((1 - a)⁻¹ * (w v - a * z v)) • v, ?_, ?_⟩
  · refine Finset.mem_convexHull'.2 ⟨fun v => (1 - a)⁻¹ * (w v - a * z v), fun v hv => ?_, ?_, rfl⟩
    · exact mul_nonneg (inv_nonneg.2 (sub_nonneg.2 ha1.le)) (hpos v (Finset.mem_of_mem_erase hv))
    · rw [← Finset.mul_sum, Finset.sum_erase t (f := fun v => w v - a * z v) hzero,
        Finset.sum_sub_distrib, ← Finset.mul_sum, hw1,
        hz1, mul_one, inv_mul_cancel₀ (sub_ne_zero.2 ha1.ne')]
  · refine ⟨a, 1 - a, ha0, sub_nonneg.2 ha1.le, add_sub_cancel _ _, ?_⟩
    rw [Finset.sum_erase _ (by rw [hzero, mul_zero, zero_smul]), Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_smul, smul_smul, mul_inv_cancel_left₀ (sub_ne_zero.2 ha1.ne'), ← add_smul]
    congr 1
    ring

/-- Every point of a simplex of `K` lies in a simplex of the subdivision that is contained in this
simplex. -/
theorem exists_isConedFace (hc : ∀ t ∈ K.faces, c t ∈ convexHull ℝ (t : Set E))
    (hB : ∀ t ∈ K.faces, convexHull ℝ (t : Set E) ⊆ Z → ∀ x ∈ convexHull ℝ (t : Set E),
      ∃ s ∈ B.faces, (s : Set E) ⊆ convexHull ℝ (t : Set E) ∧ x ∈ convexHull ℝ (s : Set E))
    {t : Finset E} (ht : t ∈ K.faces) {x : E} (hx : x ∈ convexHull ℝ (t : Set E)) :
    ∃ s, IsConedFace K B Z c s ∧ (s : Set E) ⊆ convexHull ℝ (t : Set E) ∧
      x ∈ convexHull ℝ (s : Set E) := by
  classical
  induction t using Finset.strongInduction generalizing x with
  | H t ih =>
    by_cases hZ : convexHull ℝ (t : Set E) ⊆ Z
    · obtain ⟨s, hs, h⟩ := hB t ht hZ x hx
      exact ⟨s, .base hs, h⟩
    by_cases hxc : x = c t
    · refine ⟨{c t}, .cone ht hZ (Finset.empty_ssubset.2 (K.nonempty_of_mem_faces ht)) .empty
        (by simp) (by simp), by simpa using hc t ht, by simp [hxc]⟩
    · obtain ⟨u, hu, y, hy, hxy⟩ := exists_mem_segment hx (hc t ht) hxc
      have hu' : u ∈ K.faces :=
        K.down_closed ht hu.1 (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨y, hy⟩))
      obtain ⟨s, hs, hsu, hys⟩ := ih u hu hu' hy
      refine ⟨insert (c t) s, .cone ht hZ hu hs hsu (Finset.coe_insert _ _), ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact Set.insert_subset (hc t ht) (hsu.trans (convexHull_mono hu.1))
      · refine (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp)) ?_ hxy
        exact convexHull_mono (by simp) hys

/-- The simplices of the subdivision cover the space of `K` and lie in it. -/
theorem mem_space_iff (hc : ∀ t ∈ K.faces, c t ∈ convexHull ℝ (t : Set E))
    (hB : ∀ s ∈ B.faces, ∃ t ∈ K.faces, (s : Set E) ⊆ convexHull ℝ (t : Set E))
    (hB' : ∀ t ∈ K.faces, convexHull ℝ (t : Set E) ⊆ Z → ∀ x ∈ convexHull ℝ (t : Set E),
      ∃ s ∈ B.faces, (s : Set E) ⊆ convexHull ℝ (t : Set E) ∧ x ∈ convexHull ℝ (s : Set E))
    {x : E} : x ∈ K.space ↔ ∃ s, IsConedFace K B Z c s ∧ x ∈ convexHull ℝ (s : Set E) := by
  rw [SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨t, ht, hx⟩
    obtain ⟨s, hs, -, h⟩ := exists_isConedFace hc hB' ht hx
    exact ⟨s, hs, h⟩
  · rintro ⟨s, hs, hx⟩
    cases hs with
    | base hs =>
      obtain ⟨t, ht, h⟩ := hB s hs
      exact ⟨t, ht, convexHull_min h (convex_convexHull ℝ _) hx⟩
    | empty => simp at hx
    | cone ht hZ hu hs hsu hs' =>
      refine ⟨_, ht, convexHull_min ?_ (convex_convexHull ℝ _) hx⟩
      rw [hs']
      exact Set.insert_subset (hc _ ht) (hsu.trans (convexHull_mono hu.1))

/-- When all of `K` is subdivided already, nothing is added but the empty simplex. -/
theorem isConedFace_univ {s : Finset E} :
    IsConedFace K B Set.univ c s ↔ s = ∅ ∨ s ∈ B.faces := by
  constructor
  · intro h
    cases h with
    | base hs => exact Or.inr hs
    | empty => exact Or.inl rfl
    | cone _ hZ => exact absurd (Set.subset_univ _) hZ
  · rintro (rfl | hs)
    · exact .empty
    · exact .base hs

/-- The segment with the ends `a` and `b` and the centre `m` becomes the segment broken at `m`. -/
theorem isConedFace_realSegment {a m b : ℝ} (ham : a < m) (hmb : m < b) {c : Finset ℝ → ℝ}
    (ha : c {a} = a) (hb : c {b} = b) (hm : c {a, b} = m) {s : Finset ℝ} :
    IsConedFace (SimplicialComplex.realSegment a b (ham.trans hmb)) ⊥ ∅ c s ↔
      s = ∅ ∨ s ∈ (SimplicialComplex.realBrokenSegment a m b ham hmb).faces := by
  have hab := ham.trans hmb
  constructor
  · intro h
    cases h with
    | base hs => exact hs.elim
    | empty => exact Or.inl rfl
    | @cone t u s _ ht _ hu hs hsu hs' =>
      right
      have hs1 : ∀ {x : ℝ}, u ⊆ {x} → s ⊆ {x} := fun {x} hx => by
        have h4 := hsu.trans (convexHull_mono (Finset.coe_subset.2 hx))
        rwa [Finset.coe_singleton, convexHull_singleton, ← Finset.coe_singleton,
          Finset.coe_subset] at h4
      have hs2 : u = ∅ → s = ∅ := fun h => by
        rw [h, Finset.coe_empty, convexHull_empty, Set.subset_empty_iff, Finset.coe_eq_empty] at hsu
        exact hsu
      rw [← Finset.coe_insert, Finset.coe_inj] at hs'
      have ht2 := ht.2
      refine ⟨⟨_, hs' ▸ Finset.mem_insert_self _ _⟩, ?_⟩
      obtain rfl | rfl | rfl : t = {a} ∨ t = {b} ∨ t = {a, b} := by grind
      · rw [hs2 (by grind), ha] at hs'
        grind
      · rw [hs2 (by grind), hb] at hs'
        grind
      · rw [hm] at hs'
        obtain h4 | h4 : u ⊆ {a} ∨ u ⊆ {b} := by grind
        · exact Or.inl (by grind)
        · exact Or.inr (by grind)
  · have hZ : ∀ {t : Finset ℝ}, t.Nonempty → ¬ convexHull ℝ (t : Set ℝ) ⊆ ∅ := fun h h' =>
      (convexHull_nonempty_iff.2 (Finset.coe_nonempty.2 h)).ne_empty (Set.subset_empty_iff.1 h')
    have ha' : IsConedFace (SimplicialComplex.realSegment a b hab) ⊥ ∅ c {a} :=
      .cone (t := {a}) (u := ∅) ⟨by simp, by simp⟩ (hZ (by simp)) (by simp) .empty (by simp)
        (by simp [ha])
    have hb' : IsConedFace (SimplicialComplex.realSegment a b hab) ⊥ ∅ c {b} :=
      .cone (t := {b}) (u := ∅) ⟨by simp, by simp⟩ (hZ (by simp)) (by simp) .empty (by simp)
        (by simp [hb])
    have hm' : ∀ {s' u : Finset ℝ}, u ⊂ {a, b} →
        IsConedFace (SimplicialComplex.realSegment a b hab) ⊥ ∅ c s' → s' ⊆ u →
        IsConedFace (SimplicialComplex.realSegment a b hab) ⊥ ∅ c (insert m s') :=
      fun {s' u} hu hs' hsu => .cone (t := {a, b}) (u := u) ⟨by simp, subset_rfl⟩ (hZ (by simp)) hu
        hs' ((Finset.coe_subset.2 hsu).trans (subset_convexHull ℝ _)) (by simp [hm])
    rintro (rfl | ⟨hne, h | h⟩)
    · exact .empty
    · obtain rfl | rfl | rfl | rfl : s = ∅ ∨ s = {a} ∨ s = {m} ∨ s = {a, m} := by grind
      · simp at hne
      · exact ha'
      · exact hm' (u := {a}) (by grind) .empty (by simp)
      · exact Finset.pair_comm m a ▸ hm' (u := {a}) (by grind) ha' subset_rfl
    · obtain rfl | rfl | rfl | rfl : s = ∅ ∨ s = {m} ∨ s = {b} ∨ s = {m, b} := by grind
      · simp at hne
      · exact hm' (u := {a}) (by grind) .empty (by simp)
      · exact hb'
      · exact hm' (u := {b}) (by grind) hb' subset_rfl

end Published3.ConedSubdivisionSanity
