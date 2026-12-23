import Canon.Lemmas.Links3.DiscEmbedding.TubingExample
import Canon.Published3.DiscEmbedding.Tubing

/-!
# Tubing a surface into a sphere: examples and properties
-/

namespace Published3

open Metric Set

variable {A B M : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace M]
  {a f : C(A, M)} {c : C(B, M)} {k : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, M)}

/-- The tubing of a flat disc into a round sphere. -/
theorem nonempty_tubing_plane :
    Nonempty (Tubing TubingExample.plane TubingExample.axis TubingExample.roundSphere
      TubingExample.tubed) := by
  open TubingExample in
  exact ⟨{
    tube := tube
    continuousOn_tube := by unfold tube; fun_prop
    injOn_tube := injective_tube.injOn
    disc := half
    continuousOn_disc := continuous_half.continuousOn
    apply_disc := fun z hz => plane_half (mem_closedBall_zero_iff.1 hz)
    mem_disc := fun x hx => by
      obtain ⟨⟨z, t⟩, ⟨hz, -⟩, h⟩ := hx
      exact ⟨z, hz, eq_half (mem_closedBall_zero_iff.1 hz) (congrArg Prod.fst h)⟩
    cap := hemisphere (-1)
    continuousOn_cap := continuousOn_hemisphere _
    apply_cap := fun z hz => roundSphere_hemisphere (mem_closedBall_zero_iff.1 hz)
    mem_cap := fun x hx => by
      obtain ⟨⟨z, t⟩, ⟨-, ht⟩, h⟩ := hx
      exact mem_hemisphere ht h
    arc := fun t => half (4 / 3 * t : ℝ)
    continuousOn_arc := (continuous_half.comp (by fun_prop)).continuousOn
    apply_arc := fun t ht => axis_half ht
    mem_arc := fun x hx => by
      obtain ⟨⟨z, t⟩, ⟨-, ht⟩, h⟩ := hx
      exact ⟨t, ht, eq_half_of_axis ht h⟩
    rest := hemisphere 1
    continuousOn_rest := continuousOn_hemisphere _
    injOn_rest := injOn_hemisphere _
    image_rest := image_hemisphere
    eq_of_notMem := fun x hx => tubed_of_notMem hx
    apply_side := fun u hu t ht => tubed_side hu ht
    apply_half := fun z hz => tubed_half (mem_closedBall_zero_iff.1 hz) }⟩

/-- The three parts of the new surface. -/
private theorem Tubing.cases (T : Tubing a c k f) (x : A) :
    (x ∉ T.disc '' ball 0 1 ∧ f x = a x) ∨
    (∃ u : ℂ, ‖u‖ = 1 ∧ ∃ t ∈ Ioo (0 : ℝ) 1, x = T.disc ((1 - t / 2 : ℝ) * u) ∧
      f x = T.tube (u, t)) ∨
    ∃ z ∈ closedBall (0 : ℂ) 1, x = T.disc (z / 2) ∧ f x = k (T.rest z) := by
  by_cases h : x ∈ T.disc '' ball 0 1
  · obtain ⟨z, hz, rfl⟩ := h
    rw [mem_ball_zero_iff] at hz
    by_cases hz' : ‖z‖ ≤ 1 / 2
    · have h1 : 2 * z ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_ofNat]
        linarith
      have h2 : z = 2 * z / 2 := by ring
      exact .inr (.inr ⟨2 * z, h1, congrArg _ h2,
        (congrArg (fun w => f (T.disc w)) h2).trans (T.apply_half _ h1)⟩)
    · push Not at hz'
      have h0 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (show ‖z‖ ≠ 0 by linarith)
      have hu : ‖z / ‖z‖‖ = 1 := by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (by linarith)]
      have ht : 2 * (1 - ‖z‖) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have h2 : z = (1 - 2 * (1 - ‖z‖) / 2 : ℝ) * (z / ‖z‖) := by
        rw [show 1 - 2 * (1 - ‖z‖) / 2 = ‖z‖ by ring, mul_div_cancel₀ _ h0]
      exact .inr (.inl ⟨_, hu, _, ht, congrArg _ h2,
        (congrArg (fun w => f (T.disc w)) h2).trans
          (T.apply_side _ hu _ (Ioo_subset_Icc_self ht))⟩)
  · exact .inl ⟨h, T.eq_of_notMem x h⟩

/-- The new surface does not meet the arc, so that the first point of the arc is no longer an
intersection. -/
theorem Tubing.apply_ne (T : Tubing a c k f) (x : A) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    f x ≠ c (T.arc t) := by
  rw [T.apply_arc t ht]
  have h0 : ((0 : ℂ), t) ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨by simp, ht⟩
  intro h
  rcases T.cases x with ⟨hx, h1⟩ | ⟨u, hu, s, hs, -, h1⟩ | ⟨z, hz, -, h1⟩ <;> rw [h1] at h
  · obtain ⟨z, hz, rfl⟩ := T.mem_disc x (h ▸ mem_image_of_mem _ h0)
    rw [T.apply_disc z hz] at h
    have h2 : z = 0 := congrArg Prod.fst (T.injOn_tube ⟨hz, by simp⟩ h0 h)
    exact hx ⟨z, by simp [h2], rfl⟩
  · have h2 : u = 0 :=
      congrArg Prod.fst (T.injOn_tube ⟨by simp [hu], Ioo_subset_Icc_self hs⟩ h0 h)
    simp [h2] at hu
  · obtain ⟨w, hw, h2⟩ := T.mem_cap (T.rest z) (h ▸ mem_image_of_mem _ h0)
    rw [← h2, T.apply_cap w hw] at h
    have h3 : w = 0 := congrArg Prod.fst (T.injOn_tube ⟨hw, by simp⟩ h0 h)
    have h4 := T.image_rest ▸ mem_image_of_mem T.rest hz
    exact h4 ⟨w, by simp [h3], h2⟩

/-- Away from the tube, the new surface consists of the old surface and the sphere. -/
theorem Tubing.range_diff (T : Tubing a c k f) :
    range f \ T.tube '' (closedBall 0 1 ×ˢ Icc 0 1) =
      (range a ∪ range k) \ T.tube '' (closedBall 0 1 ×ˢ Icc 0 1) := by
  ext m
  refine and_congr_left fun hm => ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    rcases T.cases x with ⟨-, h⟩ | ⟨u, hu, t, ht, -, h⟩ | ⟨z, -, -, h⟩
    · exact .inl ⟨x, h.symm⟩
    · exact absurd ⟨(u, t), ⟨by simp [hu], Ioo_subset_Icc_self ht⟩, h.symm⟩ hm
    · exact .inr ⟨_, h.symm⟩
  · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · refine ⟨x, T.eq_of_notMem x ?_⟩
      rintro ⟨z, hz, rfl⟩
      exact hm ⟨(z, 0), ⟨ball_subset_closedBall hz, by simp⟩,
        (T.apply_disc z (ball_subset_closedBall hz)).symm⟩
    · have hy : y ∈ T.rest '' closedBall 0 1 := by
        rw [T.image_rest]
        rintro ⟨z, hz, rfl⟩
        exact hm ⟨(z, 1), ⟨ball_subset_closedBall hz, by simp⟩,
          (T.apply_cap z (ball_subset_closedBall hz)).symm⟩
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨_, T.apply_half z hz⟩

/-- A point of the tube is not a double point of the new surface. -/
theorem Tubing.eq_of_apply_eq (T : Tubing a c k f) {x y : A} (ha : f x ∉ range a)
    (hk : f x ∉ range k) (hy : f y = f x) : y = x := by
  rcases T.cases x with ⟨-, h⟩ | ⟨u, hu, t, ht, h, h1⟩ | ⟨z, -, -, h⟩
  · exact absurd ⟨x, h.symm⟩ ha
  · rcases T.cases y with ⟨-, h2⟩ | ⟨v, hv, s, hs, h2, h3⟩ | ⟨w, -, -, h2⟩
    · exact absurd ⟨y, h2.symm.trans hy⟩ ha
    · have h4 := T.injOn_tube ⟨by simp [hv], Ioo_subset_Icc_self hs⟩
        ⟨by simp [hu], Ioo_subset_Icc_self ht⟩ (h3.symm.trans (hy.trans h1))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      exact h2.trans h.symm
    · exact absurd ⟨_, h2.symm.trans hy⟩ hk
  · exact absurd ⟨_, h.symm⟩ hk

/-- The result of a tubing along an arc of a surface is a tubed surface. -/
theorem Tubing.isTubedDisc (T : Tubing a c k f) : IsTubedDisc a k f := by
  have h0 (t : unitInterval) : ((0 : ℂ), (t : ℝ)) ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨by simp, t.2⟩
  refine ⟨⟨fun t => T.tube (0, t), T.continuousOn_tube.comp_continuous (by fun_prop) h0⟩, ⟨{
    T with
    arc := projIcc 0 1 zero_le_one
    continuousOn_arc := continuous_projIcc.continuousOn
    apply_arc := fun t ht => by
      rw [projIcc_of_mem _ ht]
      rfl
    mem_arc := fun t _ => ⟨t, t.2, projIcc_val _ t⟩ }⟩⟩

/-- The flat disc with a tube and the rest of a round sphere is a tubed disc. -/
theorem isTubedDisc_plane :
    IsTubedDisc TubingExample.plane TubingExample.roundSphere TubingExample.tubed :=
  nonempty_tubing_plane.some.isTubedDisc

/-- A surface does not arise from itself by tubing. -/
theorem not_isTubedDisc_self : ¬ IsTubedDisc a k a := by
  rintro ⟨c, ⟨T⟩⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  exact T.apply_ne (T.disc 0) h0 ((T.apply_disc 0 (by simp)).trans (T.apply_arc 0 h0).symm)

end Published3
