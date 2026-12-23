/-
Tests for labellings of the arcs of a plane diagram.
-/
import Canon.Published3.Diagram.ArcLabelling
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.PlaneTrefoil

/-!
# Tests for `Published3.IsArcLabelling`

A labelling with one label always exists.  The round circle has one arc, so its labellings are the
constant functions.  The standard diagram of the trefoil has three arcs, which begin and end at its
three undercrossings: three labels can be chosen freely, and they determine the labelling.  In the
figure eight, with a single crossing, the only arc runs from the undercrossing to itself.
-/

namespace Published3.IsArcLabelling

open Diagram Diagram.Example TrefoilProjection Real

variable {n : ℕ} {X : Type*}

/-- Every diagram has the labellings with one label. -/
theorem const (D : PlaneDiagram n) (a : X) : IsArcLabelling D fun _ _ => a :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- A function of the label of an arc is again a labelling. -/
theorem comp {D : PlaneDiagram n} {f : Fin n → ℝ → X} (hf : IsArcLabelling D f) {Y : Type*}
    (φ : X → Y) : IsArcLabelling D fun i t => φ (f i t) :=
  ⟨fun i t => congrArg φ (hf.1 i t), fun i s t h => congrArg φ (hf.2 i s t h)⟩

/-- On a diagram without crossings every curve has one label. -/
theorem iff_of_crossings_eq_empty {D : PlaneDiagram n} (hD : D.crossings = ∅) (f : Fin n → ℝ → X) :
    IsArcLabelling D f ↔ ∀ i s t, f i s = f i t := by
  refine ⟨fun h i s t => h.2 i s t fun u _ hu => ?_,
    fun h => ⟨fun i t => h i _ _, fun i s t _ => h i s t⟩⟩
  have := hu.1
  rw [hD] at this
  exact this

/-- The labellings of the round circle are the constant functions. -/
theorem roundPlane_iff (f : Fin 1 → ℝ → X) :
    IsArcLabelling roundPlane f ↔ ∀ s t, f 0 s = f 0 t := by
  rw [iff_of_crossings_eq_empty roundPlane_crossings]
  exact ⟨fun h => h 0, fun h i => by rw [Subsingleton.elim i 0]; exact h⟩

/-! ### The trefoil -/

/-- The undercrossings of the standard diagram of the trefoil are at the parameters
`π / 2 + k (2π / 3)`. -/
theorem isUndercrossing_trefoilPlane_iff (t : ℝ) :
    IsUndercrossing trefoilPlane 0 t ↔ ∃ k : ℤ, t = π / 2 + k * (2 * π / 3) := by
  rw [IsUndercrossing, trefoilPlane_mem_crossings_iff, trefoilPlane_isOver_iff]
  have h1 := sin_sq_add_cos_sq (3 * t)
  have h2 : (cos (3 * t) = 0 ∧ ¬ z t = 1) ↔ sin (3 * t) = -1 := by
    constructor
    · rintro ⟨h, h'⟩
      exact (height_of_cos_eq_zero h).resolve_left h'
    · intro h
      refine ⟨by rw [h] at h1; nlinarith, ?_⟩
      simp only [z]
      rw [h]
      norm_num
  rw [h2, sin_eq_neg_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - 1, by push_cast; linarith⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, by push_cast; ring⟩

/-- **The trefoil has three arcs.**  The `k`-th arc of its standard diagram runs from the
undercrossing at `π / 2 + k (2π / 3)` to the next one, and the arcs `k` and `k + 3` are the same.
Any three labels can be given to the three arcs. -/
theorem exists_trefoilPlane (a : ZMod 3 → X) : ∃ f : Fin 1 → ℝ → X, IsArcLabelling trefoilPlane f ∧
    ∀ k : ℤ, ∀ t ∈ Set.Ioo (π / 2 + k * (2 * π / 3)) (π / 2 + (k + 1) * (2 * π / 3)),
      f 0 t = a k := by
  have hpi := pi_pos
  have hfloor : ∀ (k : ℤ) (t : ℝ), π / 2 + k * (2 * π / 3) ≤ t →
      t < π / 2 + (k + 1) * (2 * π / 3) → ⌊(t - π / 2) / (2 * π / 3)⌋ = k := by
    intro k t h1 h2
    rw [Int.floor_eq_iff, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun _ t => a (⌊(t - π / 2) / (2 * π / 3)⌋ : ℤ), ⟨fun _ t => ?_, fun i s t h => ?_⟩,
    fun k t ht => ?_⟩
  · have h1 : (t + 2 * π - π / 2) / (2 * π / 3) = (t - π / 2) / (2 * π / 3) + (3 : ℤ) := by
      field_simp
      push_cast
      ring
    have h3 : ((3 : ℤ) : ZMod 3) = 0 := rfl
    simp only [h1, Int.floor_add_intCast, Int.cast_add, h3, add_zero]
  · obtain rfl := Subsingleton.elim i 0
    -- between two points with different labels there is an undercrossing
    have key : ∀ s t : ℝ, s ≤ t → (∀ u ∈ Set.Icc s t, ¬ IsUndercrossing trefoilPlane 0 u) →
        ⌊(s - π / 2) / (2 * π / 3)⌋ = ⌊(t - π / 2) / (2 * π / 3)⌋ := by
      intro s t hst h
      have h1 := Int.floor_le ((t - π / 2) / (2 * π / 3))
      rw [le_div_iff₀ (by positivity)] at h1
      have h2 := Int.lt_floor_add_one ((t - π / 2) / (2 * π / 3))
      rw [div_lt_iff₀ (by positivity)] at h2
      refine hfloor _ s ?_ (by linarith)
      by_contra! hlt
      exact h _ ⟨hlt.le, by linarith⟩ ((isUndercrossing_trefoilPlane_iff _).2 ⟨_, rfl⟩)
    rcases le_total s t with hst | hst
    · simp only [key s t hst (by rwa [Set.uIcc_of_le hst] at h)]
    · simp only [key t s hst (by rwa [Set.uIcc_of_ge hst] at h)]
  · simp only [hfloor k t ht.1.le ht.2]

/-- A labelling of the standard diagram of the trefoil is determined by its three labels. -/
theorem exists_eq_of_trefoilPlane {f : Fin 1 → ℝ → X} (hf : IsArcLabelling trefoilPlane f) :
    ∃ a : ZMod 3 → X, ∀ k : ℤ,
      ∀ t ∈ Set.Ioo (π / 2 + k * (2 * π / 3)) (π / 2 + (k + 1) * (2 * π / 3)), f 0 t = a k := by
  have hpi := pi_pos
  refine ⟨fun k => f 0 (5 * π / 6 + (k.val : ℤ) * (2 * π / 3)), fun k t ht => ?_⟩
  have hk : (((k : ZMod 3).val : ℤ) : ℝ) = k - 3 * (k / 3 : ℤ) := by
    have h1 : (((k : ZMod 3).val : ℤ)) = k % 3 := by exact_mod_cast ZMod.val_intCast (n := 3) k
    have h2 := Int.emod_add_mul_ediv k 3
    have h3 : (k % 3 : ℤ) = k - 3 * (k / 3) := by omega
    rw [h1, h3]
    push_cast
    ring
  have h1 : f 0 (5 * π / 6 + (((k : ZMod 3).val : ℤ) : ℝ) * (2 * π / 3)) =
      f 0 (5 * π / 6 + k * (2 * π / 3)) := by
    rw [hk, ← (hf.1 0).int_mul (k / 3) (5 * π / 6 + (k - 3 * (k / 3 : ℤ)) * (2 * π / 3))]
    congr 1
    ring
  refine Eq.trans (hf.2 0 _ _ fun u hu hu' => ?_) h1.symm
  obtain ⟨m, rfl⟩ := (isUndercrossing_trefoilPlane_iff u).1 hu'
  have h2 : π / 2 + k * (2 * π / 3) < π / 2 + m * (2 * π / 3) ∧
      π / 2 + m * (2 * π / 3) < π / 2 + (k + 1) * (2 * π / 3) := by
    have hmid : 5 * π / 6 + k * (2 * π / 3) ∈
        Set.Ioo (π / 2 + k * (2 * π / 3)) (π / 2 + (k + 1) * (2 * π / 3)) :=
      ⟨by linarith, by linarith⟩
    exact Set.ordConnected_Ioo.uIcc_subset ht hmid hu
  have h3 : (k : ℝ) < m := by
    have := h2.1
    by_contra! hle
    have := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ 2 * π / 3)
    linarith
  have h4 : (m : ℝ) < k + 1 := by
    have := h2.2
    by_contra! hle
    have := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ 2 * π / 3)
    linarith
  have h3' : k < m := by exact_mod_cast h3
  have h4' : m < k + 1 := by exact_mod_cast h4
  omega

/-- A labelling of the standard diagram of the trefoil need not be constant along the curve. -/
theorem exists_trefoilPlane_ne : ∃ f : Fin 1 → ℝ → ZMod 3, IsArcLabelling trefoilPlane f ∧
    f 0 0 ≠ f 0 (2 * π / 3) := by
  have hpi := pi_pos
  obtain ⟨f, hf, h⟩ := exists_trefoilPlane (X := ZMod 3) id
  refine ⟨f, hf, ?_⟩
  rw [h (-1) 0 ⟨by push_cast; linarith, by push_cast; linarith⟩,
    h 0 (2 * π / 3) ⟨by push_cast; linarith, by push_cast; linarith⟩]
  decide

/-! ### The figure eight -/

/-- The figure eight `t ↦ (sin t, sin t cos t)`, which passes over itself at `0` and under itself at
`π`, has one arc: it begins and ends at the one undercrossing. -/
theorem kinkPlane_eq {f : Fin 1 → ℝ → X} (hf : IsArcLabelling kinkPlane f) {s t : ℝ}
    (hs : s ∈ Set.Ioo (-π) π) (ht : t ∈ Set.Ioo (-π) π) : f 0 s = f 0 t := by
  refine hf.2 0 s t fun u hu hu' => ?_
  have h1 : u ∈ Set.Ioo (-π) π := Set.ordConnected_Ioo.uIcc_subset hs ht hu
  have h2 : u = 0 :=
    (sin_eq_zero_iff_of_lt_of_lt h1.1 h1.2).1 ((kinkPlane_mem_crossings_iff 0 u).1 hu'.1)
  exact hu'.2 (h2 ▸ kinkPlane_isOver_zero 0)

end Published3.IsArcLabelling
