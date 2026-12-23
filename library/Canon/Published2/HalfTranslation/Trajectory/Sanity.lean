/-
Tests for straight segments.
-/
import Canon.Published2.HalfTranslation.Trajectory
import Canon.Published2.HalfTranslation.Basic.Sanity
import Mathlib.Topology.Perfect

/-!
# Tests for straight segments

In the plane the straight segments are those of the lines, at unit speed in either direction. The
horizontal and the vertical segments are the straight ones in these directions.
-/

namespace Published2.HalfTranslation.TrajectorySanity

open Filter Set Complex
open Links.HalfTranslation (plane)
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {F : FlatStructure X}

/-- Horizontal segments are straight. -/
theorem isHorizontal_iff_isStraight {J : Set ℝ} {γ : ℝ → X} :
    F.IsHorizontal J γ ↔ F.IsStraight 1 J γ := by
  simp [FlatStructure.IsHorizontal, FlatStructure.IsStraight]

/-- Vertical segments are straight. -/
theorem isVertical_iff_isStraight {u : Circle} (hu : (u : ℂ) = I) {J : Set ℝ} {γ : ℝ → X} :
    F.IsVertical J γ ↔ F.IsStraight u J γ := by
  rw [FlatStructure.IsVertical, FlatStructure.IsStraight, hu]

/-- The lines of the plane are straight. -/
theorem isStraight_plane (u : Circle) (b : ℂ) :
    plane.IsStraight u univ fun s : ℝ => (s : ℂ) * u + b :=
  fun _ _ => ⟨_, rfl, 1, b, Eventually.of_forall fun s => ⟨mem_univ _, by simp⟩⟩

/-- A straight segment of the plane in the direction `u` is `s ↦ ± s u + c`. -/
theorem exists_eq_of_isStraight {J : Set ℝ} (hJ : IsPreconnected J) (hJ' : Preperfect J)
    {u : Circle} {γ : ℝ → ℂ} (hγ : plane.IsStraight u J γ) :
    ∃ (σ : ℤˣ) (c : ℂ), ∀ s ∈ J, γ s = ((σ : ℤ) : ℂ) * (s * u) + c := by
  have hloc : ∀ t : J, ∃ p : ℤˣ × ℂ, ∀ᶠ s in 𝓝[J] (t : ℝ),
      γ s = ((p.1 : ℤ) : ℂ) * (s * u) + p.2 := by
    intro t
    obtain ⟨e, (rfl : e = _), σ, c, hev⟩ := hγ t t.2
    exact ⟨(σ, c), hev.mono fun s hs => by simpa using hs.2⟩
  choose p hp using hloc
  have hlc : IsLocallyConstant p := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    have h1 : ∀ᶠ v in 𝓝[J] (t : ℝ), ∀ᶠ s in 𝓝[J] v,
        γ s = (((p t).1 : ℤ) : ℂ) * (s * u) + (p t).2 := eventually_eventually_nhdsWithin.2 (hp t)
    rw [nhds_subtype_eq_comap_nhdsWithin]
    filter_upwards [preimage_mem_comap h1] with v hv
    have hv' : ∀ᶠ s in 𝓝[J] (v : ℝ), γ s = (((p t).1 : ℤ) : ℂ) * (s * u) + (p t).2 := hv
    have hboth := hv'.and (hp v)
    obtain ⟨w, ⟨hwv, hwJ⟩, hw⟩ := ((accPt_iff_frequently.1 (hJ' v v.2)).and_eventually
      (eventually_nhdsWithin_iff.1 hboth)).exists
    obtain ⟨h2, h3⟩ := hboth.self_of_nhdsWithin v.2
    obtain ⟨h4, h5⟩ := hw hwJ
    have hσ : (((p v).1 : ℤ) : ℂ) = (((p t).1 : ℤ) : ℂ) := by
      have hne : ((w : ℂ) - (v : ℝ)) * u ≠ 0 :=
        mul_ne_zero (sub_ne_zero.2 (ofReal_injective.ne hwv)) u.coe_ne_zero
      refine mul_right_cancel₀ hne ?_
      linear_combination h3 - h2 + h4 - h5
    refine Prod.ext (Units.ext (by exact_mod_cast hσ)) ?_
    rw [hσ] at h3
    linear_combination h2 - h3
  rcases J.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨1, 0, fun s hs => absurd hs (notMem_empty s)⟩
  have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.1 hJ
  refine ⟨(p ⟨t₀, ht₀⟩).1, (p ⟨t₀, ht₀⟩).2, fun s hs => ?_⟩
  rw [← hlc.apply_eq_of_preconnectedSpace ⟨s, hs⟩ ⟨t₀, ht₀⟩]
  exact (hp ⟨s, hs⟩).self_of_nhdsWithin hs

/-- The lines parallel to the real axis are horizontal. -/
theorem isHorizontal_plane (b : ℂ) :
    plane.IsHorizontal univ fun s : ℝ => (s : ℂ) + b :=
  fun _ _ => ⟨_, rfl, 1, b, Eventually.of_forall fun s => ⟨mem_univ _, by simp⟩⟩

/-- The lines parallel to the imaginary axis are vertical. -/
theorem isVertical_plane (b : ℂ) :
    plane.IsVertical univ fun s : ℝ => (s : ℂ) * I + b :=
  fun _ _ => ⟨_, rfl, 1, b, Eventually.of_forall fun s => ⟨mem_univ _, by simp⟩⟩

/-- A half turn of the plane is a natural parameter. -/
theorem isNaturalParameter_neg :
    plane.IsNaturalParameter univ fun z : ℂ => -z :=
  fun _ _ => ⟨_, rfl, -1, 0, Eventually.of_forall fun s => ⟨mem_univ _, by simp⟩⟩

/-- The map `z ↦ 2 z` is no natural parameter of the plane. -/
theorem not_isNaturalParameter_two_mul :
    ¬ plane.IsNaturalParameter univ fun z : ℂ => 2 * z := fun h => by
  obtain ⟨e, he, σ, c, hev⟩ := h 0 (mem_univ _)
  have he : e = OpenPartialHomeomorph.refl ℂ := he
  subst he
  rw [nhdsWithin_univ] at hev
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have h0 := congrArg re (hball (y := 0) (by simpa using hε)).2
  have h1 := congrArg re (hball (y := ((ε / 2 : ℝ) : ℂ)) (by
    rw [dist_zero_right, norm_real, Real.norm_of_nonneg (by linarith)]
    linarith)).2
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at h0 h1 <;> linarith

/-- No line parallel to the real axis is vertical. -/
theorem not_isVertical_plane (b : ℂ) :
    ¬ plane.IsVertical univ fun s : ℝ => (s : ℂ) + b := fun h => by
  obtain ⟨e, he, σ, c, hev⟩ := h 0 (mem_univ _)
  have he : e = OpenPartialHomeomorph.refl ℂ := he
  subst he
  rw [nhdsWithin_univ] at hev
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have h0 := congrArg re (hball (y := 0) (by simpa using hε)).2
  have h1 := congrArg re (hball (y := ε / 2) (by
    rw [dist_zero_right, Real.norm_of_nonneg (by linarith)]
    linarith)).2
  simp at h0 h1
  linarith

/-- A natural parameter maps segments parallel to the real axis to horizontal ones. -/
theorem isHorizontal_of_isNaturalParameter {D : Set ℂ} {f : ℂ → X} (hf : F.IsNaturalParameter D f)
    {J : Set ℝ} {b : ℂ} (hJ : ∀ s ∈ J, (s : ℂ) + b ∈ D) : F.IsHorizontal J fun s => f (s + b) := by
  intro t ht
  obtain ⟨e, he, σ, c, hev⟩ := hf _ (hJ t ht)
  refine ⟨e, he, σ, ((σ : ℤ) : ℂ) * b + c, ?_⟩
  have hc : Tendsto (fun s : ℝ => (s : ℂ) + b) (𝓝[J] t) (𝓝[D] ((t : ℂ) + b)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.add continuous_const).continuousWithinAt,
      eventually_mem_nhdsWithin.mono fun s hs => hJ s hs⟩
  filter_upwards [hc.eventually hev] with s hs
  exact ⟨hs.1, by rw [hs.2]; ring⟩

/-- A natural parameter maps segments parallel to the imaginary axis to vertical ones. -/
theorem isVertical_of_isNaturalParameter {D : Set ℂ} {f : ℂ → X} (hf : F.IsNaturalParameter D f)
    {J : Set ℝ} {b : ℂ} (hJ : ∀ s ∈ J, (s : ℂ) * I + b ∈ D) :
    F.IsVertical J fun s => f (s * I + b) := by
  intro t ht
  obtain ⟨e, he, σ, c, hev⟩ := hf _ (hJ t ht)
  refine ⟨e, he, σ, ((σ : ℤ) : ℂ) * b + c, ?_⟩
  have hc : Tendsto (fun s : ℝ => (s : ℂ) * I + b) (𝓝[J] t) (𝓝[D] ((t : ℂ) * I + b)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_ofReal.mul continuous_const).add
      continuous_const).continuousWithinAt, eventually_mem_nhdsWithin.mono fun s hs => hJ s hs⟩
  filter_upwards [hc.eventually hev] with s hs
  exact ⟨hs.1, by rw [hs.2]; ring⟩

/-- Horizontal segments avoid the cone points. -/
theorem notMem_singular {J : Set ℝ} {γ : ℝ → X} (hγ : F.IsHorizontal J γ) {t : ℝ} (ht : t ∈ J) :
    γ t ∉ F.singular := by
  obtain ⟨e, he, σ, c, hev⟩ := hγ t ht
  exact disjoint_left.1 (BasicSanity.disjoint_singular F e he) (hev.self_of_nhdsWithin ht).1

/-- Horizontal segments are continuous. -/
theorem continuousOn_of_isHorizontal {J : Set ℝ} {γ : ℝ → X} (hγ : F.IsHorizontal J γ) :
    ContinuousOn γ J := by
  intro t ht
  obtain ⟨e, he, σ, c, hev⟩ := hγ t ht
  have ht' := hev.self_of_nhdsWithin ht
  have hc : ContinuousWithinAt (fun s : ℝ => e.symm (((σ : ℤ) : ℂ) * s + c)) J t := by
    refine ContinuousAt.comp_continuousWithinAt (g := e.symm) ?_
      ((continuous_const.mul continuous_ofReal).add continuous_const).continuousWithinAt
    exact e.continuousAt_symm (ht'.2 ▸ e.map_source ht'.1)
  refine hc.congr_of_eventuallyEq (hev.mono fun s hs => ?_) ?_
  · show γ s = e.symm (((σ : ℤ) : ℂ) * s + c)
    rw [← hs.2, e.left_inv hs.1]
  · show γ t = e.symm (((σ : ℤ) : ℂ) * t + c)
    rw [← ht'.2, e.left_inv ht'.1]

end Published2.HalfTranslation.TrajectorySanity
