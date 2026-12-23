import Canon.Lemmas.Links3.Topology.ExtendHomeomorph
import Canon.Published3.FourManifold.FingerMove
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests of finger moves

The cone of height `2` over the unit disc is a finger in `ℝ⁴`.  A finger that is too short, and two
fingers at once, are excluded.  The surfaces before the move do not meet in the chart, after the
move they meet in two points, and the move is a homeomorphism of the 4-manifold which is the
identity off a compact part of the chart.
-/

namespace Published3.FourManifold.FingerMoveSanity

open Set Topology

/-- A cone of height `2` is a finger profile: it crosses the height `1` at `-1` and `1`. -/
theorem isFingerProfile_cone : IsFingerProfile fun z => max 0 (2 - ‖z‖) where
  continuous := by fun_prop
  hasCompactSupport := HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2) fun z hz => by
    rw [mem_closedBall_zero_iff, not_le] at hz
    exact max_eq_left (by linarith)
  exists_interval := by
    refine ⟨-1, 1, by norm_num, Set.ext fun x => ?_, Set.ext fun x => ?_⟩
    · simp only [mem_ofPred_eq, lt_max_iff, Complex.norm_real, Real.norm_eq_abs, mem_Ioo,
        ← abs_lt]
      constructor
      · rintro (h | h) <;> linarith
      · exact fun h => Or.inr (by linarith)
    · simp only [mem_ofPred_eq, le_max_iff, Complex.norm_real, Real.norm_eq_abs, mem_Icc,
        ← abs_le]
      constructor
      · rintro (h | h) <;> linarith
      · exact fun h => Or.inr (by linarith)

/-- A finger in `ℝ⁴`. -/
theorem isFingerChart_model {φ : ℂ → ℝ} (h : IsFingerProfile φ) :
    IsFingerChart {p : ℂ × ℂ | p.1.im = 0 ∧ p.2.re = 1} {p | p.2 = 0} {p | p.2 = φ p.1} φ id :=
  ⟨.id, h, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun p hp => (hp ⟨p, rfl⟩).elim⟩

/-- The cone pushed across a plane of `ℝ⁴`. -/
theorem isFingerChart_cone : IsFingerChart {p : ℂ × ℂ | p.1.im = 0 ∧ p.2.re = 1} {p | p.2 = 0}
    {p | p.2 = (max 0 (2 - ‖p.1‖) : ℝ)} (fun z => max 0 (2 - ‖z‖)) id :=
  isFingerChart_model isFingerProfile_cone

/-- Nothing may be added to the surface away from the chart, for instance an isolated point. -/
theorem not_isFingerChart_addPoint :
    ¬ IsFingerChart (Sum.inl '' {p : ℂ × ℂ | p.1.im = 0 ∧ p.2.re = 1}) (Sum.inl '' {p | p.2 = 0})
      (insert (Sum.inr ()) (Sum.inl '' {p | p.2 = (max 0 (2 - ‖p.1‖) : ℝ)}))
      (fun z => max 0 (2 - ‖z‖)) (Sum.inl : ℂ × ℂ → (ℂ × ℂ) ⊕ Unit) := fun h => by
  simpa using h.mem_iff_of_notMem_range (Sum.inr ()) (by simp)

/-- The chart fills an open set: the picture in `ℂ × ℂ`, put into a space of higher dimension, is no
finger move there. -/
theorem not_isFingerChart_thin :
    ¬ IsFingerChart ((·, (0 : ℂ)) '' {p : ℂ × ℂ | p.1.im = 0 ∧ p.2.re = 1})
      ((·, (0 : ℂ)) '' {p | p.2 = 0}) ((·, (0 : ℂ)) '' {p | p.2 = (max 0 (2 - ‖p.1‖) : ℝ)})
      (fun z => max 0 (2 - ‖z‖)) ((·, (0 : ℂ)) : ℂ × ℂ → (ℂ × ℂ) × ℂ) := fun h => by
  have h0 : IsOpen ((fun t : ℝ => ((0 : ℂ × ℂ), (t : ℂ))) ⁻¹'
      range ((·, (0 : ℂ)) : ℂ × ℂ → (ℂ × ℂ) × ℂ)) :=
    h.isOpenEmbedding.isOpen_range.preimage (by fun_prop)
  have h1 : (fun t : ℝ => ((0 : ℂ × ℂ), (t : ℂ))) ⁻¹'
      range ((·, (0 : ℂ)) : ℂ × ℂ → (ℂ × ℂ) × ℂ) = {0} := by
    ext t
    simp [eq_comm]
  rw [h1] at h0
  exact not_isOpen_singleton 0 h0

/-- A finger that only touches the line is too short. -/
theorem not_isFingerProfile_short : ¬ IsFingerProfile fun z => max 0 (1 - ‖z‖) := by
  rintro ⟨-, -, a, b, hab, h, -⟩
  obtain ⟨x, hx⟩ := exists_between hab
  have hx' : 1 < max 0 (1 - ‖(x : ℂ)‖) := h.superset hx
  rcases lt_max_iff.1 hx' with h0 | h0
  · linarith
  · linarith [norm_nonneg (x : ℂ)]

/-- Two fingers at once are not one finger. -/
theorem not_isFingerProfile_two :
    ¬ IsFingerProfile fun z => max 0 (2 - ‖z - 5‖) + max 0 (2 - ‖z + 5‖) := by
  rintro ⟨-, -, a, b, -, h, -⟩
  have key : ∀ x : ℝ, 1 < max 0 (2 - |x - 5|) + max 0 (2 - |x + 5|) ↔ a < x ∧ x < b := fun x => by
    have := Set.ext_iff.1 h x
    simpa only [mem_ofPred_eq, mem_Ioo, ← Complex.ofReal_ofNat, ← Complex.ofReal_sub,
      ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] using this
  have h5 := (key 5).1 (by norm_num)
  have h5' := (key (-5)).1 (by norm_num)
  have h0 := (key 0).2 ⟨by linarith, by linarith⟩
  norm_num at h0

variable {M : Type*} [TopologicalSpace M] {A B C : Set M} {φ : ℂ → ℝ} {e : ℂ × ℂ → M}

/-- The guiding arc `z = 0`, `0 ≤ w ≤ 1` runs from the surface that is moved to the other one and
does not meet the surfaces in between. -/
theorem guidingArc (h : IsFingerChart A B C φ e) :
    e (0, 0) ∈ B ∧ e (0, 1) ∈ A ∧ ∀ t : ℝ, 0 < t → t < 1 → e (0, t) ∉ A ∪ B := by
  refine ⟨(h.mem_before 0 0).2 rfl, (h.mem_crossed 0 1).2 ⟨rfl, rfl⟩, fun t h0 h1 => ?_⟩
  rw [mem_union, h.mem_crossed, h.mem_before, Complex.ofReal_re, Complex.ofReal_eq_zero]
  rintro (⟨-, h⟩ | h) <;> linarith

/-- Before the move the surfaces do not meet in the chart. -/
theorem inter_before (h : IsFingerChart A B C φ e) : A ∩ B ∩ range e = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨⟨hA, hB⟩, ⟨z, w⟩, rfl⟩
  rw [h.mem_crossed] at hA
  rw [h.mem_before] at hB
  simp [hB] at hA

/-- After the move the surfaces meet in the chart in two points. -/
theorem inter_after (h : IsFingerChart A B C φ e) : (A ∩ C ∩ range e).encard = 2 := by
  obtain ⟨a, b, hab, hlt, hle⟩ := h.isFingerProfile.exists_interval
  have heq : ∀ x : ℝ, φ x = 1 ↔ x = a ∨ x = b := fun x => by
    have h1 : 1 < φ x ↔ a < x ∧ x < b := Set.ext_iff.1 hlt x
    have h2 : 1 ≤ φ x ↔ a ≤ x ∧ x ≤ b := Set.ext_iff.1 hle x
    constructor
    · intro hx
      by_contra hne
      push Not at hne
      have h3 := h2.1 hx.ge
      exact absurd (h1.2 ⟨lt_of_le_of_ne h3.1 hne.1.symm, lt_of_le_of_ne h3.2 hne.2⟩) (by simp [hx])
    · rintro (rfl | rfl)
      · exact le_antisymm (not_lt.1 fun hx => lt_irrefl _ (h1.1 hx).1) (h2.2 ⟨le_rfl, hab.le⟩)
      · exact le_antisymm (not_lt.1 fun hx => lt_irrefl _ (h1.1 hx).2) (h2.2 ⟨hab.le, le_rfl⟩)
  have : A ∩ C ∩ range e = {e (a, 1), e (b, 1)} := by
    ext p
    constructor
    · rintro ⟨⟨hA, hC⟩, ⟨z, w⟩, rfl⟩
      rw [h.mem_crossed] at hA
      rw [h.mem_after] at hC
      obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = z := ⟨z.re, Complex.ext rfl hA.1.symm⟩
      have h1 : φ x = 1 := by simpa [hC] using hA.2
      rw [hC, h1]
      rcases (heq x).1 h1 with rfl | rfl <;> simp
    · have hmem : ∀ x : ℝ, φ x = 1 → e (x, 1) ∈ A ∩ C ∩ range e := fun x hx =>
        ⟨⟨(h.mem_crossed _ _).2 ⟨Complex.ofReal_im x, rfl⟩, (h.mem_after _ _).2 (by simp [hx])⟩,
          _, rfl⟩
      rintro (rfl | rfl)
      · exact hmem a ((heq a).2 (Or.inl rfl))
      · exact hmem b ((heq b).2 (Or.inr rfl))
  rw [this, encard_pair fun hne => hab.ne ?_]
  simpa using h.isOpenEmbedding.injective hne

/-- The move adds two points to the intersection of the surfaces. -/
theorem encard_inter (h : IsFingerChart A B C φ e) : (A ∩ C).encard = (A ∩ B).encard + 2 := by
  have hout : (A ∩ C) \ range e = (A ∩ B) \ range e := by
    ext p
    simp only [mem_sdiff, mem_inter_iff]
    refine and_congr_left fun hp => and_congr_right fun _ => h.mem_iff_of_notMem_range p hp
  rw [← encard_sdiff_add_encard_inter (A ∩ C) (range e), inter_after h, hout,
    ← encard_sdiff_add_encard_inter (A ∩ B) (range e), inter_before h, encard_empty, add_zero]

/-- A surface is not the result of a finger move of itself. -/
theorem not_isFingerChart_self : ¬ IsFingerChart A B B φ e := fun h => by
  have h1 := inter_after h
  rw [inter_before h, encard_empty] at h1
  exact absurd h1 (by norm_num)

/-- The move is a homeomorphism of the 4-manifold which is the identity off a compact part of the
chart. -/
theorem exists_homeomorph [T2Space M] (h : IsFingerChart A B C φ e) :
    ∃ (F : M ≃ₜ M) (K : Set (ℂ × ℂ)), IsCompact K ∧ (∀ p ∉ e '' K, F p = p) ∧ F '' B = C := by
  obtain ⟨f, K, hK, hf, hφ⟩ := Links.exists_homeomorph_graph (φ := fun z => (φ z : ℂ))
    (Complex.continuous_ofReal.comp h.isFingerProfile.continuous)
    (h.isFingerProfile.hasCompactSupport.comp_left Complex.ofReal_zero)
  obtain ⟨F, hF, hoff⟩ := Links.exists_homeomorph_extend h.isOpenEmbedding f hK hf
  refine ⟨F, K, hK, hoff, Subset.antisymm ?_ fun p hp => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    by_cases hr : p ∈ range e
    · obtain ⟨⟨z, w⟩, rfl⟩ := hr
      obtain rfl := (h.mem_before z w).1 hp
      rw [hF, hφ]
      exact (h.mem_after _ _).2 rfl
    · rw [hoff p fun hp => hr (image_subset_range _ _ hp)]
      exact (h.mem_iff_of_notMem_range p hr).2 hp
  · by_cases hr : p ∈ range e
    · obtain ⟨⟨z, w⟩, rfl⟩ := hr
      obtain rfl := (h.mem_after z w).1 hp
      exact ⟨e (z, 0), (h.mem_before z 0).2 rfl, by rw [hF, hφ]⟩
    · exact ⟨p, (h.mem_iff_of_notMem_range p hr).1 hp,
        hoff p fun hp => hr (image_subset_range _ _ hp)⟩

end Published3.FourManifold.FingerMoveSanity
