import Canon.Lemmas.Links3.Surface.FlagSurfaceComponents
import Canon.Published3.Surface.FlagSurface.Sanity
import Canon.Published3.Surface.FlagSurfaceBoundary.Sanity
import Canon.Published3.Surface.FlagSurfaceGenus

/-!
# Tests for the Euler genus of a surface given by flags

* The Euler genus of a connected surface without boundary is `2 - χ`; for an oriented surface of
  genus `g` it is `2 g`, for the projective plane `1`.
* A disc and an annulus have Euler genus `0`, a Möbius band has `1`.
* A surface is spherical exactly when all of its components have Euler characteristic `2`.
-/

namespace Published3.FlagSurfaceGenusSanity

open Published3.FlagSurface

variable {Φ : Type*} [Finite Φ]

/-- **Connected surfaces.**  The Euler genus of a connected surface without boundary is two minus
its Euler characteristic. -/
theorem eulerGenus_of_connected (S : FlagSurface Φ) (x : Φ) (h : S.component x = Set.univ)
    (hS : ∀ y, S.switch 2 y ≠ y) : S.eulerGenus = 2 - S.eulerChar := by
  rw [eulerGenus, ncard_range_component S h, card_boundaryComponent_eq_zero S hS]
  simp

/-- **Discs** have Euler genus zero, but they are not spheres. -/
theorem eulerGenus_of_isDisc (S : FlagSurface Φ) (h : S.IsDisc) :
    S.eulerGenus = 0 ∧ ¬ S.IsSpherical := by
  obtain ⟨x, hx, hc⟩ := h.1
  refine ⟨?_, fun hs => (Set.ext_iff.1 hs.1 x).1 hx⟩
  rw [eulerGenus, ncard_range_component S hc, h.2,
    FlagSurfaceBoundarySanity.card_boundaryComponent_of_isDisc S h]
  simp

/-- **Oriented surfaces.**  A combinatorial map of genus `g` gives a surface of Euler genus `2 g`,
which is a sphere exactly when `g = 0`. -/
theorem eulerGenus_of_combinatorialMap {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F)
    (g : ℕ) (h : M.HasGenus g) :
    ∃ S : FlagSurface (D × Bool),
      (∀ d, S.switch 0 (d, true) = (M.flip d, false)) ∧
      (∀ d, S.switch 1 (d, true) = (M.rot d, false)) ∧
      (∀ d, S.switch 2 (d, true) = (d, false)) ∧
      S.eulerGenus = 2 * g ∧ (S.IsSpherical ↔ g = 0) := by
  obtain ⟨S, h0, h1, h2, hχ⟩ := FlagSurfaceSanity.closed_oriented M
  obtain ⟨⟨d₀⟩, hc, hg⟩ := h
  have h2' : ∀ d, S.switch 2 (d, false) = (d, true) := fun d => by rw [← h2, S.switch_switch]
  have hS : ∀ y, S.switch 2 y ≠ y := by
    rintro ⟨d, _ | _⟩ <;> simp [h2, h2']
  have hall : ∀ s ∈ Subgroup.closure {M.rot, M.flip}, ∀ d,
      (s d, true) ∈ S.component (d₀, true) ↔ (d, true) ∈ S.component (d₀, true) := by
    intro s hs
    induction hs using Subgroup.closure_induction with
    | mem s hs =>
      intro d
      obtain rfl | rfl := hs
      · rw [← h2' (M.rot d), ← h1, switch_mem_component_iff, switch_mem_component_iff]
      · rw [← h2' (M.flip d), ← h0, switch_mem_component_iff, switch_mem_component_iff]
    | one => exact fun d => Iff.rfl
    | mul s t _ _ hs ht => exact fun d => (hs (t d)).trans (ht d)
    | inv s _ hs => exact fun d => by simpa using (hs (s⁻¹ d)).symm
  have hconn : S.component (d₀, true) = Set.univ := by
    refine Set.eq_univ_of_forall fun ⟨d, b⟩ => ?_
    obtain ⟨s, hs, rfl⟩ := hc d₀ d
    have := (hall s hs d₀).2 (MulAction.mem_orbit_self _)
    cases b
    · rw [← h2]
      exact switch_mem_component_iff.2 this
    · exact this
  have he : S.eulerGenus = 2 * g := by
    rw [eulerGenus_of_connected S _ hconn hS, hχ, hg]
    ring
  refine ⟨S, h0, h1, h2, he, ?_⟩
  rw [IsSpherical, he]
  constructor
  · rintro ⟨-, h⟩
    exact_mod_cast (mul_eq_zero.1 h).resolve_left two_ne_zero
  · rintro rfl
    exact ⟨Set.eq_empty_of_forall_notMem fun y => hS y, by simp⟩

/-- **The projective plane**, a polygon with two sides that the antipodal map glues, has Euler genus
one. -/
theorem eulerGenus_projective_plane :
    ∃ S : FlagSurface (Bool × Bool),
      (∀ s e, S.switch 0 (s, e) = (s, !e)) ∧ (∀ s e, S.switch 1 (s, e) = (!s, !e)) ∧
      (∀ s e, S.switch 2 (s, e) = (!s, e)) ∧ S.eulerGenus = 1 := by
  obtain ⟨S, h0, h1, h2, hχ⟩ := FlagSurfaceSanity.projective_plane
  refine ⟨S, h0, h1, h2, ?_⟩
  rw [eulerGenus_of_connected S (true, true) ?_ ?_, hχ]
  · rfl
  · have h : ∀ e, (true, e) ∈ S.component (true, true) := fun e => by
      cases e
      · exact h0 true true ▸ switch_mem_component_iff.2 (MulAction.mem_orbit_self _)
      · exact MulAction.mem_orbit_self _
    refine Set.eq_univ_of_forall fun ⟨s, e⟩ => ?_
    cases s
    · exact h2 true e ▸ switch_mem_component_iff.2 (h e)
    · exact h e
  · rintro ⟨s, e⟩
    simp [h2]

/-- **The annulus and the Möbius band.**  If the sides `1` and `3` of a square are glued then the
Euler genus is zero or one, by the direction in which they are glued. -/
theorem eulerGenus_annulus_moebius (S : FlagSurface (Fin 4 × Bool))
    (h0 : ∀ i e, S.switch 0 (i, e) = (i, !e)) (h1 : ∀ i, S.switch 1 (i, true) = (i + 1, false))
    (h2 : ∀ e, S.switch 2 (0, e) = (0, e)) (h2' : ∀ e, S.switch 2 (2, e) = (2, e))
    (h3 : ∀ e, (S.switch 2 (1, e)).1 = 3) :
    (S.switch 2 (1, true) = (3, false) → S.eulerGenus = 0) ∧
      (S.switch 2 (1, true) = (3, true) → S.eulerGenus = 1) := by
  obtain ⟨hχ, ha, hm⟩ := FlagSurfaceBoundarySanity.annulus_moebius S h0 h1 h2 h2' h3
  have he : ∀ i e, (i, true) ∈ S.component (0, true) → (i, e) ∈ S.component (0, true) :=
    fun i e hi => by
      cases e
      · exact h0 i true ▸ switch_mem_component_iff.2 hi
      · exact hi
  have hs : ∀ i, (i, true) ∈ S.component (0, true) → (i + 1, true) ∈ S.component (0, true) :=
    fun i hi => h0 (i + 1) false ▸
      switch_mem_component_iff.2 (h1 i ▸ switch_mem_component_iff.2 hi)
  have hc : S.component (0, true) = Set.univ := by
    have h : (0, true) ∈ S.component (0, true) := MulAction.mem_orbit_self _
    refine Set.eq_univ_of_forall fun ⟨i, e⟩ => he i e ?_
    fin_cases i
    exacts [h, hs 0 h, hs 1 (hs 0 h), hs 2 (hs 1 (hs 0 h))]
  rw [eulerGenus, ncard_range_component S hc, hχ]
  exact ⟨fun h => by simp [ha h], fun h => by simp [hm h]⟩

/-- **Spheres.**  A surface is spherical exactly when the Euler characteristic of each of its
components is two. -/
theorem isSpherical_iff (S : FlagSurface Φ) : S.IsSpherical ↔
    ∀ x, (S.restrict (S.component x) fun _ _ => switch_mem_component_iff).eulerChar = 2 := by
  classical
  let _ := Fintype.ofFinite (Set.range S.component)
  have hinv : ∀ C : Set.range S.component, ∀ k x, S.switch k x ∈ (C : Set Φ) ↔ x ∈ (C : Set Φ) := by
    rintro ⟨_, x, rfl⟩ k y
    exact switch_mem_component_iff
  have hsum : S.eulerChar = ∑ C : Set.range S.component, (S.restrict C (hinv C)).eulerChar := by
    simp_rw [eulerChar_restrict, eulerChar, card_cell_eq_sum]
    push_cast
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hle : ∀ C ∈ (Finset.univ : Finset (Set.range S.component)),
      (S.restrict C (hinv C)).eulerChar ≤ 2 := by
    rintro ⟨_, x, rfl⟩ -
    exact eulerChar_le_two _ (component_restrict S x ⟨x, MulAction.mem_orbit_self x⟩)
  have hcard : (2 * (Set.range S.component).ncard : ℤ) = ∑ C : Set.range S.component, 2 := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      nsmul_eq_mul, mul_comm]
  constructor
  · rintro ⟨h0, h⟩ x
    rw [eulerGenus, card_boundaryComponent_eq_zero S fun y hy => (Set.ext_iff.1 h0 y).1 hy, hcard,
      hsum, Nat.cast_zero, sub_zero, sub_eq_zero] at h
    exact (Finset.sum_eq_sum_iff_of_le hle).1 h.symm ⟨_, x, rfl⟩ (Finset.mem_univ _)
  · intro h
    have h0 : ∀ y, S.switch 2 y ≠ y := fun y hy => by
      have := eulerChar_le_one _ (component_restrict S y ⟨y, MulAction.mem_orbit_self y⟩)
        (Subtype.ext hy)
      rw [h] at this
      exact absurd this (by decide)
    refine ⟨Set.eq_empty_of_forall_notMem h0, ?_⟩
    rw [eulerGenus, card_boundaryComponent_eq_zero S h0, hcard, hsum, Nat.cast_zero, sub_zero,
      sub_eq_zero]
    refine Finset.sum_congr rfl ?_
    rintro ⟨_, x, rfl⟩ -
    exact (h x).symm

end Published3.FlagSurfaceGenusSanity
