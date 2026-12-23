/-
The cell system of a listed surface.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.CellSystem
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.CutArcs

/-!
# The cell system of a listed surface

The inner triangles and, at each vertex, the cell where its height is at most one are closed
discs; they meet along the arcs of `CutArc` and form a cell system.

## Main results

* `NormalSurfaces.Conjugacy.exists_cellSystem`: the cell system.
-/

open Set Metric Topology Canon

namespace NormalSurfaces.Conjugacy

variable {c : ℕ × List (List ℕ)}
  (hM : TopManifold.IsTopologicalManifold 2 (listComplex c).space)
include hM

/-- The rim of the cell of a vertex is covered by arcs. -/
theorem exists_arcPoint_of_star_rim (v : Vertex c) (x : (listComplex c).space)
    (hx1 : cellHeight v.1 (x : _ → ℝ) ≤ 1)
    (hrim : cellHeight v.1 (x : _ → ℝ) = 1 ∨ ∃ t a, IsTriangle c t ∧ v.1 ∈ t ∧ a ∈ t ∧ a ≠ v.1 ∧
      IsBoundarySide c t a ∧ ∀ i ∉ t.erase a, (x : _ → ℝ) i = 0) :
    ∃ k, ∃ s : unitInterval, arcPoint k s = (x : Fin (c.1 + 1) → ℝ) := by
  rcases hrim with h1 | ⟨t, b, ht, -, hb, -, hbd, hsupp⟩
  · obtain ⟨t, ht, hxt⟩ := exists_isTriangle hM x.2
    have hvt := mem_of_cellHeight_le_one x.2 hxt hx1
    obtain ⟨a, w, haw, he⟩ := Finset.card_eq_two.1
      (show (t.erase v.1).card = 2 by rw [Finset.card_erase_of_mem hvt, ht.1])
    wlog hwa : (x : _ → ℝ) w ≤ (x : _ → ℝ) a generalizing a w
    · exact this w a haw.symm (by rw [he, Finset.pair_comm]) (le_of_not_ge hwa)
    obtain ⟨hav, hat⟩ := Finset.mem_erase.1 (by simp [he] : a ∈ t.erase v.1)
    obtain ⟨hwv, hwt⟩ := Finset.mem_erase.1 (by simp [he] : w ∈ t.erase v.1)
    have huniv : ∀ i ∈ t, i = v.1 ∨ i = a ∨ i = w := fun i hi => by
      rcases eq_or_ne i v.1 with h | h
      · exact Or.inl h
      · have : i ∈ t.erase v.1 := Finset.mem_erase.2 ⟨h, hi⟩
        rw [he, Finset.mem_insert, Finset.mem_singleton] at this
        exact Or.inr this
    have hsum := sum_eq_one x.2 hxt
    rw [← Finset.add_sum_erase t _ hvt, he, Finset.sum_pair haw] at hsum
    have hA : otherMax v.1 (x : _ → ℝ) = (x : _ → ℝ) a := by
      refine le_antisymm (otherMax_le (nonneg_of_mem x.2 a) fun i hi => ?_) (le_otherMax hav)
      by_cases hit : i ∈ t
      · rcases huniv i hit with h | h | h
        exacts [absurd h hi, h ▸ le_rfl, h ▸ hwa]
      · rw [hxt i hit]
        exact nonneg_of_mem x.2 a
    have h0 := nonneg_of_mem x.2 w
    rw [cellHeight, hA] at h1
    have hle1 := (le_max_left _ _).trans_eq h1
    have hle2 := (le_max_right _ _).trans_eq h1
    rcases max_choice (1 - (x : _ → ℝ) v.1 + (x : _ → ℝ) a)
      (6 * (1 - (x : _ → ℝ) v.1 - (x : _ → ℝ) a)) with hm | hm <;> rw [hm] at h1
    · refine ⟨.inl ⟨(t, w), ht, hwt⟩, ⟨6 * (x : _ → ℝ) w, by linarith, by linarith⟩,
        funext fun i => ?_⟩
      show trianglePoint t w w _ _ _ i = _
      by_cases hi : i ∈ t
      · rcases huniv i hi with rfl | rfl | rfl
        · rw [trianglePoint_other hi hwv.symm hwv.symm]
          linarith
        · rw [trianglePoint_other hi haw haw]
          linarith
        · rw [trianglePoint_fst hi]
          ring
      · rw [trianglePoint_off hi, hxt i hi]
    · refine ⟨.inr (.inl ⟨(t, v.1, w), ht, hvt, hwt, hwv.symm⟩),
        ⟨4 * (2 / 3 - (x : _ → ℝ) v.1), by linarith, by linarith⟩,
        funext fun i => ?_⟩
      show trianglePoint t v.1 w _ _ _ i = _
      by_cases hi : i ∈ t
      · rcases huniv i hi with rfl | rfl | rfl
        · rw [trianglePoint_fst hi]
          ring
        · rw [trianglePoint_other hi hav haw]
          linarith
        · rw [trianglePoint_snd hi hwv.symm]
          linarith
      · rw [trianglePoint_off hi, hxt i hi]
  · obtain ⟨p, s, hs, he⟩ := exists_mem_arcPoint x.2 ⟨t, b, ht, hb, hbd, hsupp⟩
    exact ⟨_, ⟨s, hs⟩, he⟩

/-- **The cell system of a listed surface.** -/
theorem exists_cellSystem :
    ∃ C : CellSystem (listComplex c).space (Vertex c ⊕ Triangle c) (CutArc c),
      (∀ k s, (C.arc k s : Fin (c.1 + 1) → ℝ) = arcPoint k s) ∧
      (∀ t x, x ∈ range (C.cell (.inr t)) ↔ (x : _ → ℝ) ∈ innerTriangle c t.1) ∧
      ∀ v x, x ∈ range (C.cell (.inl v)) ↔ cellHeight v.1 (x : _ → ℝ) ≤ 1 := by
  classical
  choose δv hδv hrv hov hsv using fun v : Vertex c => exists_star_cell hM v.2
  choose δt hδt hrt hot using fun t : Triangle c => exists_inner_disc t.2
  -- a point of an arc at a parameter strictly between the ends
  have hmid : ∀ s : unitInterval, s ≠ 0 → s ≠ 1 → 0 < (s : ℝ) ∧ (s : ℝ) < 1 :=
    fun s h0 h1 => ⟨s.2.1.lt_of_ne' fun h => h0 (Subtype.ext h),
      s.2.2.lt_of_ne fun h => h1 (Subtype.ext h)⟩
  let arc : CutArc c → C(unitInterval, (listComplex c).space) := fun k =>
    ⟨fun s => ⟨arcPoint k s, arcPoint_mem k s.2.1 s.2.2⟩, Continuous.subtype_mk (by
      have : (fun s : unitInterval => arcPoint k s) = fun s : unitInterval =>
          (1 - (s : ℝ)) • arcPoint k 0 + (s : ℝ) • arcPoint k 1 := funext fun s => arcPoint_eq k s
      rw [this]
      fun_prop) _⟩
  refine ⟨{
    cell := Sum.elim δv δt
    arc := arc
    injective_cell := fun i => by rcases i with v | t; exacts [hδv v, hδt t]
    injective_arc := fun k => ?_
    cover := fun x => ?_
    rim_subset := fun i z hz => ?_
    eq_of_cell_eq := fun i j z w hz h => ?_
    notMem_arc := fun i z k hz => ?_
    eq_zero_or_one := fun k k' s s' hk h => ?_
    arc_subset := fun i k s h0 h1 hmem => ?_ }, fun k s => rfl, fun t => hrt t, fun v => hrv v⟩
  · intro s s' h
    exact Subtype.ext (eq_of_arcPoint_eq_arcPoint k (congrArg Subtype.val h))
  · obtain ⟨t, ht, hxt⟩ := exists_isTriangle hM x.2
    by_cases hall : ∀ i ∈ t, 1 / 6 ≤ (x : _ → ℝ) i
    · exact ⟨.inr ⟨t, ht⟩, (hrt _ x).2 ⟨x.2, hxt, hall⟩⟩
    · push Not at hall
      obtain ⟨k, hk, hsmall⟩ := hall
      obtain ⟨v, hv, hmax⟩ := t.exists_max_image (fun i => (x : _ → ℝ) i) ⟨k, hk⟩
      exact ⟨.inl ⟨v, t, ht, hv⟩,
        (hrv _ x).2 (cellHeight_le_one x.2 ht hxt hv hmax hk hsmall.le)⟩
  · rcases i with v | t
    · obtain ⟨k, s, hs⟩ := exists_arcPoint_of_star_rim hM v (δv v z)
        ((hrv v _).1 (mem_range_self z)) (hsv v z hz)
      exact ⟨k, s, Subtype.ext hs⟩
    · obtain ⟨b, hb, hb6⟩ : ∃ b ∈ t.1, (δt t z : _ → ℝ) b = 1 / 6 := by
        by_contra! hall
        exact hz.not_lt ((hot t z).2 fun i hi =>
          (((hrt t _).1 (mem_range_self z)).2.2 i hi).lt_of_ne' (hall i hi))
      obtain ⟨k, s, hs⟩ := exists_arcPoint_of_inner_rim t ((hrt t _).1 (mem_range_self z)) hb hb6
      exact ⟨k, s, Subtype.ext hs⟩
  · rcases i with v | t <;> rcases j with u | t'
    · by_contra hne
      have hvu : v.1 ≠ u.1 := fun he => hne (congrArg Sum.inl (Subtype.ext he))
      have h1 := (hov v z hz).1
      have h2 := (hrv u (δv u w)).1 (mem_range_self w)
      rw [show δv v z = δv u w from h] at h1
      linarith [sub_le_cellHeight (x := (δv u w : _ → ℝ)) hvu.symm,
        sub_le_cellHeight (x := (δv u w : _ → ℝ)) hvu]
    · exfalso
      obtain ⟨hK, hx0, hx6⟩ := (hrt t' (δt t' w)).1 (mem_range_self w)
      have h1 := (hov v z hz).1
      rw [show δv v z = δt t' w from h] at h1
      have := mul_le_cellHeight hK t'.2 hx0 (mem_of_cellHeight_le_one hK hx0 h1.le) hx6
      linarith
    · exfalso
      obtain ⟨hK, hx0, -⟩ := (hrt t (δt t z)).1 (mem_range_self z)
      have h2 := (hrv u (δv u w)).1 (mem_range_self w)
      rw [← show δt t z = δv u w from h] at h2
      have hv := mem_of_cellHeight_le_one hK hx0 h2
      obtain ⟨m, hm, hmin⟩ := t.1.exists_min_image (fun i => (δt t z : _ → ℝ) i) ⟨_, hv⟩
      have := mul_le_cellHeight hK t.2 hx0 hv hmin
      linarith [(hot t z).1 hz m hm]
    · obtain ⟨-, hx0', -⟩ := (hrt t' (δt t' w)).1 (mem_range_self w)
      rw [← show δt t z = δt t' w from h] at hx0'
      exact congrArg Sum.inr (Subtype.ext (eq_of_forall_pos t.2 t'.2
        (fun i hi => by linarith [(hot t z).1 hz i hi]) hx0'))
  · rintro ⟨s, hs⟩
    have hs : arcPoint k s = (Sum.elim δv δt i z : Fin (c.1 + 1) → ℝ) := congrArg Subtype.val hs
    obtain ⟨h0, h1⟩ := s.2
    rcases i with v | t
    · obtain ⟨hlt, hb⟩ := hov v z hz
      simp only [Sum.elim_inl] at hs
      rw [← hs] at hlt
      exact not_cellHeight_arcPoint_lt_one h0 h1 hlt (hs ▸ hb)
    · simp only [Sum.elim_inr] at hs
      exact not_forall_lt_arcPoint t h1 (hs ▸ (hot t z).1 hz)
  · by_contra! hne
    obtain ⟨h0, h1⟩ := hmid s hne.1 hne.2
    exact hk (eq_of_arcPoint_eq h0 h1 s'.2.1 s'.2.2 (congrArg Subtype.val h))
  · obtain ⟨h0, h1⟩ := hmid s h0 h1
    rintro _ ⟨s', rfl⟩
    rcases i with v | t
    · exact (hrv v _).2 (cellHeight_arcPoint_le_one h0 h1 s'.2.1 s'.2.2 ((hrv v _).1 hmem))
    · exact (hrt t _).2 (arcPoint_mem_innerTriangle t h0 h1 s'.2.1 s'.2.2 ((hrt t _).1 hmem))

end NormalSurfaces.Conjugacy
