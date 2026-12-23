import Canon.Lemmas.FurtherTheory.HandleCycles.Existence
import Canon.Lemmas.FurtherTheory.HandleCycles.Pattern
import Canon.Lemmas.FurtherTheory.HandleCycles.Torus
import Canon.Surface.HandleCycles

/-!
# Tests for `FurtherTheory.IsHandleCycles`

* Examples: every closed surface of genus `g` has such a disc and curves; a meridian and a longitude
  of a torus.
* The surface: without the disc it has genus `g` and one boundary circle, and the curves lie on it.
* The figure: simple closed curves; the curve round a hole crosses the two curves across it and the
  curves over the gaps beside it once; all other pairs are disjoint; the three curves of the first
  handle are one; the disc lies in the last piece, beyond the two curves across the last hole.
* Non-examples: the two curves across a later hole are not one; the curves round the holes and those
  across them cannot be exchanged.
* The notion `Surface.IsHandleCurves` follows.
-/

namespace FurtherTheory.HandleCyclesTest

open Set Surface

variable {S : Type*} [TopologicalSpace S] {g : ℕ} {U : Set S} {a b d e : Fin g → Set S}

/-- Example: every closed surface of genus `g`. -/
theorem exists_of_isOfType (h : IsOfType S g 0 0) :
    ∃ (U : Set S) (a b d e : Fin g → Set S), IsHandleCycles U a b d e :=
  exists_isHandleCycles h

/-- Example: on the torus `Circle × Circle` the circle `Circle × {w}` runs round the hole, and
`{z} × Circle` across it. -/
theorem exists_torus (z w : Circle) :
    ∃ U : Set (Circle × Circle), IsHandleCycles (g := 1) U (fun _ => {p | p.1 = z})
      (fun _ => {p | p.2 = w}) (fun _ => {p | p.1 = z}) fun _ => {p | p.1 = z} :=
  exists_isHandleCycles_torus z w

/-- The surface is closed of genus `g`, and without the disc it has one boundary circle. -/
theorem isOfType_one_hole (h : IsHandleCycles U a b d e) :
    IsOfType S g 0 0 ∧ IsOfType ↥Uᶜ g 1 0 :=
  ⟨h.isOfType, h.isOfType_compl⟩

/-- The three curves of the first handle are one. -/
theorem first_handle (h : IsHandleCycles U a b d e) (k : Fin g) (hk : (k : ℕ) = 0) :
    a k = d k ∧ e k = d k := by
  obtain ⟨F, -, h⟩ := h.exists_homeomorph
  obtain ⟨-, h1, h2, h3⟩ := h k
  rw [h1, h2, h3, if_pos hk, if_pos hk]
  exact ⟨rfl, rfl⟩

/-- All of them are simple closed curves. -/
theorem isSimpleClosedCurve (h : IsHandleCycles U a b d e) (k : Fin g) :
    IsSimpleClosedCurve (a k) ∧ IsSimpleClosedCurve (b k) ∧ IsSimpleClosedCurve (d k) ∧
      IsSimpleClosedCurve (e k) := by
  obtain ⟨F, -, h⟩ := h.exists_homeomorph
  have hF : ∀ {A : Set (standard g)}, IsSimpleClosedCurve A → IsSimpleClosedCurve (F ⁻¹' A) :=
    fun h => F.symm.image_eq_preimage_symm _ ▸ (isSimpleClosedCurve_image_homeomorph F.symm _).2 h
  obtain ⟨h0, h1, h2, h3⟩ := h k
  rw [h0, h1, h2, h3]
  refine ⟨hF ?_, hF (HandleCycles.isSimpleClosedCurve_rim k),
    hF (HandleCycles.isSimpleClosedCurve_across k (by norm_num)),
    hF (HandleCycles.isSimpleClosedCurve_across k (by split_ifs <;> norm_num))⟩
  split_ifs with hk
  exacts [HandleCycles.isSimpleClosedCurve_across k (by norm_num),
    HandleCycles.isSimpleClosedCurve_gap hk]

/-- The curve round a hole crosses the two curves across the hole and the one before it once. -/
theorem crossOnce_own (h : IsHandleCycles U a b d e) (k : Fin g) :
    CrossOnce (b k) (a k) ∧ CrossOnce (b k) (d k) ∧ CrossOnce (b k) (e k) := by
  obtain ⟨F, -, h⟩ := h.exists_homeomorph
  have hF : ∀ {A B : Set (standard g)}, CrossOnce A B → CrossOnce (F ⁻¹' A) (F ⁻¹' B) :=
    fun h => F.symm.image_eq_preimage_symm _ ▸ F.symm.image_eq_preimage_symm _ ▸
      (crossOnce_image_homeomorph F.symm).2 h
  obtain ⟨h0, h1, h2, h3⟩ := h k
  rw [h0, h1, h2, h3]
  refine ⟨hF ?_, hF (HandleCycles.crossOnce_rim_across k (by norm_num)),
    hF (HandleCycles.crossOnce_rim_across k (by split_ifs <;> norm_num))⟩
  split_ifs with hk
  exacts [HandleCycles.crossOnce_rim_across k (by norm_num), HandleCycles.crossOnce_rim_gap k]

/-- The curve round a hole crosses the curve between this hole and the next once. -/
theorem crossOnce_next (h : IsHandleCycles U a b d e) (k l : Fin g) (hkl : (k : ℕ) + 1 = l) :
    CrossOnce (b k) (a l) := by
  obtain ⟨F, -, h⟩ := h.exists_homeomorph
  rw [(h k).1, (h l).2.2.2, if_neg (by omega)]
  exact F.symm.image_eq_preimage_symm _ ▸ F.symm.image_eq_preimage_symm _ ▸
    (crossOnce_image_homeomorph F.symm).2 (HandleCycles.crossOnce_rim_pred_gap hkl)

/-- The three curves of a later handle are disjoint. -/
theorem disjoint_own (h : IsHandleCycles U a b d e) (k : Fin g) (hk : (k : ℕ) ≠ 0) :
    Disjoint (d k) (e k) ∧ Disjoint (a k) (d k) ∧ Disjoint (a k) (e k) := by
  obtain ⟨F, -, h⟩ := h.exists_homeomorph
  obtain ⟨-, h1, h2, h3⟩ := h k
  rw [h1, h2, h3, if_neg hk, if_neg hk]
  exact ⟨(HandleCycles.disjoint_across_neg k 1).preimage F,
    (HandleCycles.disjoint_across_gap k k 1).symm.preimage F,
    (HandleCycles.disjoint_across_gap k k (-1)).symm.preimage F⟩

/-- Curves of different handles are disjoint, but for the crossings of `crossOnce_next`. -/
theorem disjoint_other (h : IsHandleCycles U a b d e) (k l : Fin g) (hkl : k ≠ l) :
    Disjoint (b k) (b l ∪ d l ∪ e l) ∧ Disjoint (d k ∪ e k ∪ a k) (d l ∪ e l ∪ a l) ∧
      ((k : ℕ) + 1 ≠ l → Disjoint (b k) (a l)) := by
  obtain ⟨F, -, h⟩ := h.exists_homeomorph
  obtain ⟨h0, h1, h2, h3⟩ := h k
  obtain ⟨h0', h1', h2', h3'⟩ := h l
  have hF : ∀ {A B : Set (standard g)}, Disjoint A B → Disjoint (F ⁻¹' A) (F ⁻¹' B) :=
    fun h => h.preimage F
  have hda : ∀ (i j : Fin g) (s : ℝ), i ≠ j → Disjoint (F ⁻¹' HandleCycles.across g i s)
      (F ⁻¹' if (j : ℕ) = 0 then HandleCycles.across g j 1 else HandleCycles.gap g j) :=
    fun i j s hij => hF (by
      split_ifs
      exacts [HandleCycles.disjoint_across hij _ _, HandleCycles.disjoint_across_gap _ _ _])
  rw [h0, h1, h2, h3, h0', h1', h2', h3']
  refine ⟨?_, ?_, fun hk => hF ?_⟩
  · exact disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨hF (HandleCycles.disjoint_rim hkl),
      (hF (HandleCycles.disjoint_across_rim hkl.symm _)).symm⟩,
      (hF (HandleCycles.disjoint_across_rim hkl.symm _)).symm⟩
  · simp only [disjoint_union_left, disjoint_union_right]
    refine ⟨⟨⟨⟨hF (HandleCycles.disjoint_across hkl _ _),
      hF (HandleCycles.disjoint_across hkl _ _)⟩, (hda l k _ hkl.symm).symm⟩,
      ⟨hF (HandleCycles.disjoint_across hkl _ _), hF (HandleCycles.disjoint_across hkl _ _)⟩,
      (hda l k _ hkl.symm).symm⟩, ⟨hda k l _ hkl, hda k l _ hkl⟩, hF ?_⟩
    split_ifs
    exacts [HandleCycles.disjoint_across hkl _ _, HandleCycles.disjoint_across_gap _ _ _,
      (HandleCycles.disjoint_across_gap _ _ _).symm, HandleCycles.disjoint_gap hkl]
  · split_ifs
    exacts [(HandleCycles.disjoint_across_rim hkl.symm _).symm,
      (HandleCycles.disjoint_gap_rim hkl.symm hk).symm]

/-- The curves lie on the surface with one hole, away from its boundary. -/
theorem disjoint_closure (h : IsHandleCycles U a b d e) (k : Fin g) :
    Disjoint (closure U) (a k ∪ b k ∪ d k ∪ e k) := by
  obtain ⟨F, hU, h⟩ := h.exists_homeomorph
  obtain ⟨h0, h1, h2, h3⟩ := h k
  have hr := holeRadius_pos k
  refine disjoint_left.2 fun p hp hp' => (hU p hp k).not_ge ?_
  have hd : ∀ s, F p ∈ HandleCycles.across g k s →
      (F p : EuclideanSpace ℝ (Fin 3)) 0 ≤ holeCentre g k + holeRadius g :=
    fun s hs => by linarith [hs.1]
  rw [h0, h1, h2, h3] at hp'
  rcases hp' with ((hp' | hp') | hp') | hp'
  · rw [mem_preimage] at hp'
    split_ifs at hp'
    exacts [hd _ hp', by linarith [hp'.2.2]]
  · have := hp'.2
    nlinarith [sq_nonneg ((F p : EuclideanSpace ℝ (Fin 3)) 1)]
  · exact hd _ hp'
  · exact hd _ hp'

/-- The disc lies beyond the two curves across the last hole: the piece that they cut off with it
meets no curve across a hole or over a gap, and of the curves round the holes only the last. -/
theorem disjoint_last (h : IsHandleCycles U a b d e) {m : Fin g} (hm : (m : ℕ) + 1 = g) {x : S}
    (hx : x ∈ U) (k : Fin g) :
    Disjoint (connectedComponentIn (d m ∪ e m)ᶜ x) (a k ∪ d k ∪ e k) ∧
      (k ≠ m → Disjoint (connectedComponentIn (d m ∪ e m)ᶜ x) (b k)) := by
  have hxm := connectedComponentIn_subset (d m ∪ e m)ᶜ x
  rcases Nat.eq_zero_or_pos (m : ℕ) with hm0 | hm0
  · have hk : k = m := Fin.ext (by omega)
    refine ⟨?_, fun h => absurd hk h⟩
    rw [hk, (first_handle h m hm0).1, union_self]
    exact disjoint_left.2 hxm
  · obtain ⟨F, hU, h⟩ := h.exists_homeomorph
    have hr := holeRadius_pos m
    have hc : Continuous fun p => (F p : EuclideanSpace ℝ (Fin 3)) 0 :=
      (HandleCycles.continuous_coord 0).comp F.continuous
    have hk : holeCentre g k ≤ holeCentre g m :=
      HandleCycles.holeCentre_le_of_le (Fin.le_def.2 (by omega))
    have hmem : ∀ p, (F p : EuclideanSpace ℝ (Fin 3)) 0 = holeCentre g m → p ∈ d m ∪ e m := by
      intro p hp
      rw [(h m).2.1, (h m).2.2.1, if_neg hm0.ne']
      rcases (HandleCycles.coord_ne m _ hp).lt_or_gt with h | h
      exacts [.inr ⟨hp, by linarith⟩, .inl ⟨hp, by linarith⟩]
    have hx0 := hU x (subset_closure hx) m
    have hxd : x ∉ d m ∪ e m := by
      rw [(h m).2.1, (h m).2.2.1]
      rintro (h | h) <;> linarith [h.1]
    have hC : ∀ p ∈ connectedComponentIn (d m ∪ e m)ᶜ x,
        holeCentre g m < (F p : EuclideanSpace ℝ (Fin 3)) 0 := fun _ hp =>
      (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
        (isOpen_lt continuous_const hc)
        ⟨x, mem_connectedComponentIn hxd,
          (by linarith : holeCentre g m < (F x : EuclideanSpace ℝ (Fin 3)) 0)⟩ fun p hp =>
          (closure_lt_subset_le continuous_const hc hp.1).lt_of_ne
            fun hp' => hxm hp.2 (hmem p hp'.symm)) hp
    obtain ⟨h0, h1, h2, h3⟩ := h k
    rw [h0, h1, h2, h3]
    refine ⟨disjoint_left.2 fun p hp hp' => (hC p hp).not_ge (le_trans ?_ hk),
      fun hkm => disjoint_left.2 fun p hp hp' => (hC p hp).not_ge ?_⟩
    · rcases hp' with (hp' | hp') | hp'
      · rw [mem_preimage] at hp'
        split_ifs at hp'
        exacts [hp'.1.le, hp'.2.2.le]
      · exact hp'.1.le
      · exact hp'.1.le
    · have h6 := HandleCycles.six_radius_le (lt_of_le_of_ne (Fin.le_def.2 (by omega)) hkm)
      have := hp'.2
      nlinarith [sq_nonneg ((F p : EuclideanSpace ℝ (Fin 3)) 1)]

/-- The two curves across a later hole are not one, though they are isotopic on the closed surface
at the last hole. -/
theorem not_isHandleCycles_same (k : Fin g) (hk : (k : ℕ) ≠ 0) : ¬ IsHandleCycles U a b d d :=
  fun h => by
    obtain ⟨γ, -, hγ⟩ := (isSimpleClosedCurve h k).2.2.1
    have := disjoint_self.1 (disjoint_own h k hk).1
    rw [this] at hγ
    exact (range_nonempty γ).ne_empty hγ

/-- The curves round the holes and those across them cannot be exchanged. -/
theorem not_isHandleCycles_swap (k : Fin g) (h : IsHandleCycles U a b d e) :
    ¬ IsHandleCycles U a d b e := fun h' => by
  have h0 : ((⟨0, k.pos⟩ : Fin g) : ℕ) = 0 := rfl
  have := (crossOnce_own h ⟨0, k.pos⟩).1
  rw [(first_handle h' _ h0).1] at this
  exact not_crossOnce_self _ this

/-- They are handle curves of the closed surface in the sense of `Surface.IsHandleCurves`. -/
theorem isHandleCurves {n : ℕ} {a b d e : Fin (n + 1) → Set S} (h : IsHandleCycles U a b d e) :
    IsHandleCurves d b (fun j : Fin n => a j.succ) e :=
  h.isHandleCurves

end FurtherTheory.HandleCyclesTest
