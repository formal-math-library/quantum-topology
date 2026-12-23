/-
Checks for framed tangles in standard form near their ends.
-/
import Canon.Published3.Tangle.StandardEnds
import Canon.Tangle.FramedElementary
import Canon.Lemmas.Links3.Tangle.StandardEnds

/-!
# Framed tangles with standard ends: checks

The elementary framed tangles of the library, parallel strands, crossings, caps, cups and the ribbon
with full turns, have standard ends.  The speed on arrival and the framing on the way do not matter.
A slanted strand, and a strand that becomes vertical only at its end points, do not have standard
ends.  Every framed tangle is isotopic, with fixed end points, to one with standard ends.
-/

namespace Published3.FramedTangle.StandardEndsSanity

open Set Filter Topology
open scoped ContDiff

/-- The condition is the one of the library on the ends of tangles that are stacked. -/
theorem hasStandardEnds_iff_hasVerticalEnds {a c : ℕ} (T : FramedTangleB a c) :
    HasStandardEnds T ↔ T.toTangleB.HasVerticalEnds :=
  forall_congr' fun _ => StandardEnds.eventually_ends_iff

/-- An arc that runs vertically at unit speed near its end points is perpendicular to the planes. -/
theorem hasStandardEnds_of_isStraightNearEnds {a c : ℕ} {T : FramedTangleB a c}
    (h : StandardEnds.IsStraightNearEnds T) : HasStandardEnds T := fun i e he =>
  (h i e he).mono fun t ht => by
    rcases ht.1 with h1 | h1 <;> rw [h1] <;> exact ⟨rfl, rfl⟩

/-- The velocity of a curve that runs vertically near a parameter. -/
theorem deriv_eq_of_eventually {γ : ℝ → ℝ × ℝ × ℝ} {x z k t : ℝ}
    (h : γ =ᶠ[𝓝 t] fun s => (x, 0, z + k * s)) : deriv γ t = (0, 0, k) := by
  have h1 : HasDerivAt (fun s : ℝ => z + k * s) k t := by
    simpa using ((hasDerivAt_id t).const_mul k).const_add z
  exact (((hasDerivAt_const t x).prodMk
    ((hasDerivAt_const t (0 : ℝ)).prodMk h1)).congr_of_eventuallyEq h).deriv

/-- Parallel vertical strands have standard ends. -/
theorem strands_hasStandardEnds (w : List Bool) : HasStandardEnds (FramedTangleB.strands w) := by
  refine hasStandardEnds_of_isStraightNearEnds fun i =>
    StandardEnds.eventually_ends_iff.2 ⟨1, one_pos, fun t _ => ⟨?_, rfl⟩⟩
  change deriv (TangleB.Curve.strand _ _ _) t = _ ∨ deriv (TangleB.Curve.strand _ _ _) t = _
  rw [TangleB.Curve.deriv_strand]
  cases w.get i <;> simp

/-- A curve that runs vertically at unit speed up to the parameter `1/3` and from `2/3` on does so
near its ends when it is run forwards or backwards. -/
theorem deriv_directed (fwd : Bool) {γ : ℝ → ℝ × ℝ × ℝ} {x₀ x₁ z₀ z₁ k₀ k₁ : ℝ}
    (hk₀ : k₀ = 1 ∨ k₀ = -1) (hk₁ : k₁ = 1 ∨ k₁ = -1)
    (h₀ : ∀ t : ℝ, t ≤ 1 / 3 → γ t = (x₀, 0, z₀ + k₀ * t))
    (h₁ : ∀ t : ℝ, 2 / 3 ≤ t → γ t = (x₁, 0, z₁ + k₁ * t)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (1 / 4) ∪ Icc (1 - 1 / 4) 1) :
    deriv (TangleB.Curve.directed fwd γ) t = (0, 0, 1) ∨
      deriv (TangleB.Curve.directed fwd γ) t = (0, 0, -1) := by
  have key : ∀ x z k : ℝ, (k = 1 ∨ k = -1) →
      (TangleB.Curve.directed fwd γ =ᶠ[𝓝 t] fun s => (x, 0, z + k * s)) →
      deriv (TangleB.Curve.directed fwd γ) t = (0, 0, 1) ∨
        deriv (TangleB.Curve.directed fwd γ) t = (0, 0, -1) := by
    intro x z k hk h
    rw [deriv_eq_of_eventually h]
    rcases hk with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hneg : ∀ {k : ℝ}, k = 1 ∨ k = -1 → -k = 1 ∨ -k = -1 := by
    rintro k (rfl | rfl)
    · exact Or.inr rfl
    · exact Or.inl (neg_neg 1)
  rcases ht with ht | ht
  · have hn : Iio (1 / 3 : ℝ) ∈ 𝓝 t := Iio_mem_nhds (by linarith [ht.2])
    cases fwd
    · refine key x₁ (z₁ + k₁) (-k₁) (hneg hk₁) ?_
      filter_upwards [hn] with s hs
      have hs : s < 1 / 3 := hs
      change γ (1 - s) = _
      rw [h₁ _ (by linarith)]
      ring_nf
    · refine key x₀ z₀ k₀ hk₀ ?_
      filter_upwards [hn] with s hs
      exact h₀ s (le_of_lt hs)
  · have hn : Ioi (2 / 3 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds (by linarith [ht.1])
    cases fwd
    · refine key x₀ (z₀ + k₀) (-k₀) (hneg hk₀) ?_
      filter_upwards [hn] with s hs
      have hs : 2 / 3 < s := hs
      change γ (1 - s) = _
      rw [h₀ _ (by linarith)]
      ring_nf
    · refine key x₁ z₁ k₁ hk₁ ?_
      filter_upwards [hn] with s hs
      exact h₁ s (le_of_lt hs)

/-- The crossings, in all directions, have standard ends. -/
theorem crossing_hasStandardEnds (pos up₀ up₁ : Bool) :
    HasStandardEnds (FramedTangleB.crossing pos up₀ up₁) := by
  have key : ∀ (fwd : Bool) (a d e : ℝ), ∀ t ∈ Icc (0 : ℝ) (1 / 4) ∪ Icc (1 - 1 / 4) 1,
      deriv (TangleB.Curve.directed fwd (TangleB.Curve.crossArc a d e)) t = (0, 0, 1) ∨
        deriv (TangleB.Curve.directed fwd (TangleB.Curve.crossArc a d e)) t = (0, 0, -1) :=
    fun fwd a d e t ht => deriv_directed fwd (x₀ := a) (x₁ := a + d) (z₀ := 0) (z₁ := 0)
      (Or.inl rfl) (Or.inl rfl)
      (fun s hs => by rw [TangleB.Curve.crossArc_of_le a d e hs]; simp)
      (fun s hs => by rw [TangleB.Curve.crossArc_of_ge a d e hs]; simp) ht
  exact hasStandardEnds_of_isStraightNearEnds <| Fin.forall_fin_two.2
    ⟨StandardEnds.eventually_ends_iff.2
      ⟨1 / 4, by norm_num, fun t ht => ⟨key up₀ _ _ _ t ht, rfl⟩⟩,
    StandardEnds.eventually_ends_iff.2
      ⟨1 / 4, by norm_num, fun t ht => ⟨key up₁ _ _ _ t ht, rfl⟩⟩⟩

/-- The caps have standard ends: one end is run upwards, the other downwards. -/
theorem cap_hasStandardEnds (rightward : Bool) :
    HasStandardEnds (FramedTangleB.cap rightward) :=
  hasStandardEnds_of_isStraightNearEnds fun _ => StandardEnds.eventually_ends_iff.2
    ⟨1 / 4, by norm_num, fun t ht => ⟨deriv_directed rightward
      (γ := TangleB.Curve.bendArc (1 / 2) 1 false) (x₀ := 1 / 2) (x₁ := 1 / 2 + 1)
      (z₀ := 0) (z₁ := 1) (Or.inl rfl) (Or.inr rfl)
      (fun s hs => by rw [TangleB.Curve.bendArc_of_le _ _ _ hs]; simp)
      (fun s hs => by rw [TangleB.Curve.bendArc_of_ge _ _ _ hs]; simp; ring) ht, rfl⟩⟩

/-- The ribbon with `n` full turns has standard ends. -/
theorem twist_hasStandardEnds (n : ℤ) : HasStandardEnds (FramedTangleB.twist n) := by
  refine fun i e _ => Eventually.of_forall fun t => ?_
  change (deriv (TangleB.Curve.strand _ _ _) t).1 = 0 ∧
    (deriv (TangleB.Curve.strand _ _ _) t).2.1 = 0
  rw [TangleB.Curve.deriv_strand]
  exact ⟨rfl, rfl⟩

/-- A strand that arrives at the boundary planes at an angle does not have standard ends. -/
theorem not_hasStandardEnds_slanted :
    ¬ HasStandardEnds (StandardEnds.segment 1 1 ⟨zero_le_one, le_rfl⟩ one_pos (fun _ => 0)
      contDiff_const rfl rfl) := by
  intro h
  obtain ⟨ε, hε, h⟩ := StandardEnds.eventually_ends_iff.1 (h 0)
  have h1 := (h 0 (Or.inl ⟨le_rfl, hε.le⟩)).1
  change (deriv (fun t : ℝ => ((1 / 2 + 1 * t, 0, 1 * t) : ℝ × ℝ × ℝ)) 0).1 = 0 at h1
  rw [StandardEnds.deriv_line] at h1
  exact one_ne_zero h1

/-- A vertical strand has standard ends whatever its speed and its framing between the end points.
-/
theorem hasStandardEnds_segment (h : ℝ) (hh : 0 < h) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (f0 : f 0 = 0) (f1 : f 1 = 0) :
    HasStandardEnds (StandardEnds.segment 0 h ⟨le_rfl, zero_le_one⟩ hh f hf f0 f1) := by
  refine fun i e _ => Eventually.of_forall fun t => ?_
  change (deriv (fun t : ℝ => ((1 / 2 + 0 * t, 0, h * t) : ℝ × ℝ × ℝ)) t).1 = 0 ∧
    (deriv (fun t : ℝ => ((1 / 2 + 0 * t, 0, h * t) : ℝ × ℝ × ℝ)) t).2.1 = 0
  rw [StandardEnds.deriv_line]
  exact ⟨rfl, rfl⟩

/-- The strand `(1/2 + t² (1 - t)², 0, t)`, which is vertical at its end points but not near them,
does not have standard ends. -/
theorem not_hasStandardEnds_bent :
    ¬ HasStandardEnds (StandardEnds.graph (fun t => (t * (1 - t)) ^ 2) (by fun_prop)
      StandardEnds.sq_mem_Icc 1 one_pos (fun _ => 0) contDiff_const rfl rfl) := by
  intro h
  obtain ⟨ε, hε, h⟩ := StandardEnds.eventually_ends_iff.1 (h 0)
  have h0 : 0 < min ε (1 / 3) := lt_min hε (by norm_num)
  have h1 := (h (min ε (1 / 3)) (Or.inl ⟨h0.le, min_le_left _ _⟩)).1
  have h2 : min ε (1 / 3) ≤ (1 / 3 : ℝ) := min_le_right _ _
  change (deriv (fun t : ℝ => ((1 / 2 + (t * (1 - t)) ^ 2, 0, 1 * t) : ℝ × ℝ × ℝ)) _).1 = 0 at h1
  rw [StandardEnds.deriv_graph (by fun_prop), StandardEnds.deriv_sq] at h1
  generalize min ε (1 / 3) = t at *
  have h3 : 0 < t * (1 - t) := mul_pos h0 (by linarith)
  have h4 : 0 < 2 * (t * (1 - t)) * (1 - 2 * t) := mul_pos (by linarith) (by linarith)
  exact h4.ne' h1

/-- Every framed tangle can be brought into a framed tangle with standard ends by an isotopy that
fixes the end points. -/
theorem exists_fixedEndIsotopic_hasStandardEnds {a c : ℕ} (T : FramedTangleB a c) :
    ∃ S : FramedTangleB a c, T.FixedEndIsotopic S ∧ HasStandardEnds S := by
  obtain ⟨S, hS, h⟩ := StandardEnds.exists_fixedEndIsotopic T
  exact ⟨S, hS, hasStandardEnds_of_isStraightNearEnds h⟩

end Published3.FramedTangle.StandardEndsSanity
