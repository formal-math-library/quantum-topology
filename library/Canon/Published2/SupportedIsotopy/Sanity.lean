import Canon.Lemmas.Links2.LevelIsotopy.CompactSupport
import Canon.Published2.AmbientIsotopy.Supported
import Canon.Published2.SupportedIsotopy

/-!
# Tests for isotopies with compact support
-/

namespace Published2.SupportedIsotopyTests

open Complex Metric Set SupportedIsotopy
open scoped Manifold unitInterval

variable {X : Type*} [TopologicalSpace X]

/-- **In a Hausdorff space**, for example in the plane, an isotopy with compact support in `V` is
the same as a jointly continuous family of bijections that starts at the identity and fixes, at
every time, the points outside a fixed compact subset of `V`. -/
theorem isCompactlySupportedIn_iff [T2Space X] {h : I → X → X} {V : Set X} :
    IsCompactlySupportedIn h V ↔ Continuous (fun p : I × X => h p.1 p.2) ∧
      (∀ t, (h t).Bijective) ∧ h 0 = id ∧ ∃ K ⊆ V, IsCompact K ∧ ∀ t, ∀ x ∉ K, h t x = x := by
  constructor
  · rintro ⟨hh, h0, hK⟩
    refine ⟨continuous_snd.comp hh.continuous, fun t => ⟨fun x y hxy => ?_, fun y => ?_⟩, h0, hK⟩
    · exact (Prod.mk.inj (hh.injective (a₁ := (t, x)) (a₂ := (t, y)) (Prod.ext rfl hxy))).2
    · obtain ⟨⟨s, x⟩, hx⟩ := hh.surjective (t, y)
      obtain ⟨rfl, hx'⟩ := Prod.mk.inj (show (s, h s x) = (t, y) from hx)
      exact ⟨x, hx'⟩
  · rintro ⟨hc, hb, h0, K, hKV, hK, hfix⟩
    exact ⟨isLevelIsotopy_of_isCompact hc hb hK hfix, h0, K, hKV, hK, hfix⟩

/-- **A twist of the plane.**  In the time `t` the circle of radius `r < 1` around the origin turns
by the angle `t * (1 - r)`.  This isotopy has compact support in the disc of radius `2`. -/
theorem isCompactlySupportedIn_twist :
    IsCompactlySupportedIn
      (fun t (z : ℂ) => z * exp ((t * max 0 (1 - ‖z‖) : ℝ) * Complex.I)) (ball 0 2) := by
  refine ⟨isLevelIsotopy_twist (φ := fun t r => t * max 0 (1 - r)) (R := 1) (by fun_prop)
    fun t r hr => ?_, ?_, closedBall 0 1, closedBall_subset_ball one_lt_two,
    isCompact_closedBall 0 1, fun t z hz => ?_⟩
  · simp [hr.le]
  · ext z
    simp
  · have : 1 ≤ ‖z‖ := by
      rw [mem_closedBall_zero_iff, not_le] at hz
      exact hz.le
    simp [this]

/-- A translation of the line does not have compact support, even if it ends where it began. -/
theorem isCompactlySupportedIn_translation_iff {c : I → ℝ} :
    IsCompactlySupportedIn (fun t x => x + c t) univ ↔ c = 0 := by
  constructor
  · rintro ⟨-, -, K, -, hK, hfix⟩
    obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem K).1 hK.ne_univ
    ext t
    simpa using hfix t x hx
  · rintro rfl
    refine ⟨?_, ?_, ∅, empty_subset _, isCompact_empty, fun t x _ => add_zero x⟩
    · have : (fun p : I × ℝ => (p.1, p.2 + (0 : I → ℝ) p.1)) = id := by
        ext p <;> simp
      exact (congrArg IsHomeomorph this).mpr IsHomeomorph.id
    · ext x
      exact add_zero x

/-- **The compact set is the same for all times.**  In the time `t` the circles around the origin
with radii between `t` and `3 t` turn.  No stage moves the points near the origin, but for small
times the points that move come close to it: the isotopy does not have compact support in the plane
without the origin. -/
theorem not_isCompactlySupportedIn_compl_zero :
    ¬ IsCompactlySupportedIn
      (fun t (z : ℂ) => z * exp ((max 0 (t - |‖z‖ - 2 * t|) : ℝ) * Complex.I)) {0}ᶜ := by
  rintro ⟨-, -, K, hKV, hK, hfix⟩
  obtain ⟨ε, hε, h⟩ := isOpen_iff.1 hK.isClosed.isOpen_compl 0 fun h0 => hKV h0 rfl
  have ht : 0 < min (ε / 4) 1 := lt_min (by positivity) one_pos
  set t : I := ⟨min (ε / 4) 1, ht.le, min_le_right _ _⟩ with ht'
  have hz : ‖(2 * t : ℂ)‖ = 2 * t := by simp [abs_of_pos ht, ht']
  have h1 := hfix t (2 * t) (h (by
    rw [mem_ball_zero_iff, hz, ht']
    linarith [min_le_left (ε / 4) 1]))
  have h2 : exp (t * Complex.I) = 1 := by
    beta_reduce at h1
    rw [hz, sub_self, abs_zero, sub_zero, max_eq_right ht.le] at h1
    have : (2 * t : ℂ) ≠ 0 := by
      rw [← norm_ne_zero_iff, hz]
      exact (mul_pos two_pos ht).ne'
    exact mul_left_cancel₀ this (h1.trans (mul_one _).symm)
  have h3 := congrArg im h2
  rw [exp_ofReal_mul_I_im, one_im] at h3
  exact (Real.sin_pos_of_pos_of_lt_pi ht
    ((min_le_right _ _).trans_lt (one_lt_two.trans_le Real.two_le_pi))).ne' h3

/-- An isotopy that does not move in time is the identity. -/
theorem eq_id_of_isCompactlySupportedIn {f : X → X} {V : Set X}
    (h : IsCompactlySupportedIn (fun _ => f) V) : f = id :=
  h.2.1

/-- **Smooth isotopies.**  The stages of a smooth ambient isotopy of a manifold that is compactly
supported in `V` form, for the times from `0` to `1`, an isotopy with compact support in `V`. -/
theorem isCompactlySupportedIn_stage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : AmbientIsotopy J M} {V : Set M} (hF : F.IsCompactlySupportedIn V) :
    IsCompactlySupportedIn (fun t x => F.stage t x) V := by
  have hc : Continuous fun p : I × M => ((p.1 : ℝ), p.2) := by fun_prop
  let e : I × M ≃ₜ I × M :=
    { toFun := fun p => (p.1, F.stage p.1 p.2)
      invFun := fun p => (p.1, (F.stage p.1).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun :=
        continuous_fst.prodMk (continuous_snd.comp (F.track.continuous.comp hc))
      continuous_invFun :=
        continuous_fst.prodMk (continuous_snd.comp (F.track.symm.continuous.comp hc)) }
  obtain ⟨K, hKV, hK, hfix⟩ := hF
  refine ⟨e.isHomeomorph, ?_, K, hKV, hK, fun t => hfix t⟩
  ext x
  exact congrArg Prod.snd (F.track_zero x)

end Published2.SupportedIsotopyTests
