/-
Tests for loops around a given puncture.
-/
import Canon.Surface.PeripheralAround
import Canon.Surface.Peripheral.Sanity
import Canon.Surface.Curve.Sanity
import Canon.Lemmas.Surface.Disc
import Canon.Lemmas.Skein.FiniteGeneration.EndCharts
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.Basic.Witnesses.Invariants
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Tests for `Surface.IsPeripheralLoopAround`

Round circles of the plane are loops around the only puncture they enclose; a circle
enclosing two punctures, or none, is not.  Every puncture of a finitely punctured plane has
loops around it in any given disc about it, and so does every puncture of every
closed surface with finitely many punctures, in any given neighbourhood: small loops around a
puncture exist.  The torus with one puncture is an instance.
A loop around `v` is a simple closed curve
which bounds a disc and misses the punctures, and `v` is a puncture.  In the plane the puncture
is determined by the loop, but on the twice-punctured sphere the equator is peripheral around
both punctures.  For a compact Hausdorff space with a finite set of punctures, the
loops that are peripheral around some puncture are exactly the peripheral loops of the
punctured space.
-/

namespace Surface.PeripheralAroundSanity

open Topology Set Metric Filter OnePoint

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Examples in the plane -/

/-- Round circles: if the closed disc of centre `c` and radius `r > 0` contains no point of `V`
other than its centre `c`, then the circle of centre `c` and radius `r` is a peripheral loop
around `c`. -/
theorem isPeripheralLoopAround_sphere {V : Set ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hV : closedBall c r ∩ V = {c}) : IsPeripheralLoopAround V c (sphere c r) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine isPeripheralLoopAround_iff.2 ⟨fun h => ?_, fun z => c + r * (z : ℂ), ?_, ?_, ?_⟩
  · rw [mem_sphere, dist_self] at h
    exact hr.ne h
  · exact ((Homeomorph.mulLeft₀ (r : ℂ) hr').trans (Homeomorph.addLeft c)).isEmbedding.comp
      IsEmbedding.subtypeVal
  · ext w
    simp only [mem_image, mem_ofPred_eq, mem_sphere_iff_norm]
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp [hz, abs_of_pos hr]
    · intro hw
      refine ⟨⟨(w - c) / r, ?_⟩, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_div, hw]
        simp [abs_of_pos hr, hr.ne']
      · show ‖(w - c) / r‖ = 1
        rw [norm_div, hw]
        simp [abs_of_pos hr, hr.ne']
      · show c + r * ((w - c) / r) = w
        rw [mul_div_cancel₀ _ hr']
        ring
  · have hrange :
        range (fun z : closedBall (0 : ℂ) 1 => c + r * (z : ℂ)) = closedBall c r := by
      ext w
      simp only [mem_range, mem_closedBall_iff_norm]
      constructor
      · rintro ⟨z, rfl⟩
        have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
        simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr]
        nlinarith
      · intro hw
        refine ⟨⟨(w - c) / r, ?_⟩, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_div]
          simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
          exact div_le_one_of_le₀ hw hr.le
        · show c + r * ((w - c) / r) = w
          rw [mul_div_cancel₀ _ hr']
          ring
    rw [hrange, hV]

/-- The unit circle is a loop around the origin of the plane punctured at the
origin. -/
theorem isPeripheralLoopAround_unit_circle :
    IsPeripheralLoopAround ({0} : Set ℂ) 0 (sphere (0 : ℂ) 1) :=
  isPeripheralLoopAround_sphere one_pos (by simp)

/-- In the plane with punctures `0` and `1` (a sphere with three punctures, the third one at
infinity), the circle of radius `1 / 2` about `0` is a loop around `0`. -/
theorem isPeripheralLoopAround_thrice_punctured_sphere :
    IsPeripheralLoopAround ({0, 1} : Set ℂ) 0 (sphere (0 : ℂ) (1 / 2)) := by
  refine isPeripheralLoopAround_sphere (by norm_num) ?_
  ext w
  simp only [mem_inter_iff, mem_closedBall_zero_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hw, rfl | rfl⟩
    · rfl
    · norm_num at hw
  · rintro rfl
    simp

/-- Small loops around a puncture exist: in the plane with a finite set `V` of punctures, every
puncture `v` has a loop around it inside any given disc about `v`. -/
theorem exists_isPeripheralLoopAround_subset_ball {V : Set ℂ} (hV : V.Finite) {v : ℂ}
    (hv : v ∈ V) {ε : ℝ} (hε : 0 < ε) : ∃ C ⊆ ball v ε, IsPeripheralLoopAround V v C := by
  have hclosed : IsClosed (V \ {v}) := (hV.subset sdiff_subset).isClosed
  have hmem : (V \ {v})ᶜ ∈ 𝓝 v := hclosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hmem
  have hr : 0 < min δ ε / 2 := by positivity
  refine ⟨sphere v (min δ ε / 2), fun w hw => ?_, isPeripheralLoopAround_sphere hr ?_⟩
  · rw [mem_sphere] at hw
    rw [mem_ball, hw]
    linarith [min_le_right δ ε]
  · ext w
    simp only [mem_inter_iff, mem_closedBall, mem_singleton_iff]
    constructor
    · rintro ⟨hw, hwV⟩
      by_contra hne
      have : w ∈ ball v δ := by
        rw [mem_ball]
        linarith [min_le_left δ ε]
      exact hball this ⟨hwV, hne⟩
    · rintro rfl
      exact ⟨by simpa using hr.le, hv⟩

/-! ### Non-examples in the plane -/

/-- A circle that encloses two punctures is not a loop around either of them: in the
plane with punctures `0` and `2`, the circle of radius `3` about `0` is not a peripheral loop
around `0`. -/
theorem not_isPeripheralLoopAround_two_punctures :
    ¬ IsPeripheralLoopAround ({0, 2} : Set ℂ) 0 (sphere (0 : ℂ) 3) := by
  intro h
  obtain ⟨-, f, hf, hC, hV⟩ := isPeripheralLoopAround_iff.1 h
  have hrange := Surface.Disc.range_eq_closedBall hf.continuous hf.injective (by norm_num) hC
  have h2 : (2 : ℂ) ∈ range f ∩ ({0, 2} : Set ℂ) := by
    refine ⟨?_, by simp⟩
    rw [hrange, mem_closedBall_zero_iff]
    norm_num
  rw [hV] at h2
  norm_num at h2

/-- A circle that encloses no puncture is not a peripheral loop: in the plane punctured at `0`,
the circle of radius `1` about `3` is not a loop around `0`. -/
theorem not_isPeripheralLoopAround_no_puncture :
    ¬ IsPeripheralLoopAround ({0} : Set ℂ) 0 (sphere (3 : ℂ) 1) := by
  intro h
  obtain ⟨-, f, hf, hC, hV⟩ := isPeripheralLoopAround_iff.1 h
  have hrange := Surface.Disc.range_eq_closedBall hf.continuous hf.injective one_pos hC
  have h0 : (0 : ℂ) ∈ range f ∩ ({0} : Set ℂ) := by
    rw [hV]
    exact mem_singleton 0
  rw [hrange, mem_inter_iff, mem_closedBall, dist_eq_norm] at h0
  norm_num at h0

/-- A circle through a puncture is not a loop around it: the unit circle is not a
loop around `1`. -/
theorem not_isPeripheralLoopAround_through_puncture :
    ¬ IsPeripheralLoopAround ({1} : Set ℂ) 1 (sphere (0 : ℂ) 1) := by
  intro h
  exact (isPeripheralLoopAround_iff.1 h).1 (by simp)

/-- The unit circle of the plane with punctures `0` and `5` is a loop around `0`
but not around `5`. -/
theorem not_isPeripheralLoopAround_other_puncture :
    IsPeripheralLoopAround ({0, 5} : Set ℂ) 0 (sphere (0 : ℂ) 1) ∧
      ¬ IsPeripheralLoopAround ({0, 5} : Set ℂ) 5 (sphere (0 : ℂ) 1) := by
  constructor
  · refine isPeripheralLoopAround_sphere one_pos ?_
    ext w
    simp only [mem_inter_iff, mem_closedBall_zero_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hw, rfl | rfl⟩
      · rfl
      · norm_num at hw
    · rintro rfl
      simp
  · intro h
    obtain ⟨-, f, hf, hC, hV⟩ := isPeripheralLoopAround_iff.1 h
    have hrange := Surface.Disc.range_eq_closedBall hf.continuous hf.injective one_pos hC
    have h5 : (5 : ℂ) ∈ range f ∩ ({0, 5} : Set ℂ) := by
      rw [hV]
      exact mem_singleton 5
    rw [hrange, mem_inter_iff, mem_closedBall_zero_iff] at h5
    norm_num at h5

/-! ### First properties -/

/-- The point that a peripheral loop goes around is a puncture. -/
theorem mem_of_isPeripheralLoopAround {V : Set X} {v : X} {C : Set X}
    (h : IsPeripheralLoopAround V v C) : v ∈ V := by
  obtain ⟨-, f, -, -, hV⟩ := isPeripheralLoopAround_iff.1 h
  have : v ∈ range f ∩ V := by
    rw [hV]
    exact mem_singleton v
  exact this.2

/-- A peripheral loop contains no puncture: it is a curve on the punctured surface. -/
theorem disjoint_of_isPeripheralLoopAround {V : Set X} {v : X} {C : Set X}
    (h : IsPeripheralLoopAround V v C) : Disjoint C V := by
  obtain ⟨hv, f, -, rfl, hV⟩ := isPeripheralLoopAround_iff.1 h
  rw [Set.disjoint_left]
  intro x hx hxV
  have : x ∈ range f ∩ V := ⟨image_subset_range _ _ hx, hxV⟩
  rw [hV, mem_singleton_iff] at this
  exact hv (this ▸ hx)

/-- A loop around a puncture bounds a disc of the closed surface. -/
theorem boundsDisk_of_isPeripheralLoopAround {V : Set X} {v : X} {C : Set X}
    (h : IsPeripheralLoopAround V v C) : BoundsDisk C := by
  obtain ⟨-, f, hf, hC, -⟩ := isPeripheralLoopAround_iff.1 h
  exact ⟨f, hf, hC⟩

/-- A loop around a puncture is a simple closed curve. -/
theorem isSimpleClosedCurve_of_isPeripheralLoopAround {V : Set X} {v : X} {C : Set X}
    (h : IsPeripheralLoopAround V v C) : IsSimpleClosedCurve C :=
  CurveSanity.isSimpleClosedCurve_of_boundsDisk (boundsDisk_of_isPeripheralLoopAround h)

/-- A curve which bounds no disc is not a peripheral loop: the meridian of the torus is not a
loop around any point, whatever the set of punctures. -/
theorem not_isPeripheralLoopAround_torus_meridian (V : Set (Circle × Circle))
    (v : Circle × Circle) : ¬ IsPeripheralLoopAround V v {p : Circle × Circle | p.2 = 1} :=
  fun h => CurveSanity.not_boundsDisk_torus_meridian (boundsDisk_of_isPeripheralLoopAround h)

/-- Without punctures there are no peripheral loops. -/
theorem not_isPeripheralLoopAround_empty (v : X) (C : Set X) :
    ¬ IsPeripheralLoopAround (∅ : Set X) v C :=
  fun h => mem_of_isPeripheralLoopAround h

/-- Forgetting punctures other than `v` keeps a loop peripheral around `v`. -/
theorem isPeripheralLoopAround_of_subset {V V' : Set X} {v : X} {C : Set X} (hV : V' ⊆ V)
    (hv : v ∈ V') (h : IsPeripheralLoopAround V v C) : IsPeripheralLoopAround V' v C := by
  obtain ⟨hvC, f, hf, hC, hfV⟩ := isPeripheralLoopAround_iff.1 h
  refine isPeripheralLoopAround_iff.2 ⟨hvC, f, hf, hC, Subset.antisymm ?_ ?_⟩
  · rw [← hfV]
    exact inter_subset_inter_right _ hV
  · rw [singleton_subset_iff]
    have : v ∈ range f ∩ V := by
      rw [hfV]
      exact mem_singleton v
    exact ⟨this.1, hv⟩

/-- A homeomorphism carries loops around `v` to loops around the image
of `v`, relative to the image of the set of punctures. -/
theorem isPeripheralLoopAround_image_homeomorph (e : X ≃ₜ Y) {V : Set X} {v : X} {C : Set X}
    (h : IsPeripheralLoopAround V v C) : IsPeripheralLoopAround (e '' V) (e v) (e '' C) := by
  obtain ⟨hvC, f, hf, rfl, hfV⟩ := isPeripheralLoopAround_iff.1 h
  refine isPeripheralLoopAround_iff.2
    ⟨fun hv => hvC ?_, e ∘ f, e.isEmbedding.comp hf, image_comp e f _, ?_⟩
  · obtain ⟨x, hx, hxv⟩ := hv
    exact e.injective hxv ▸ hx
  · rw [range_comp, ← image_inter e.injective, hfV, image_singleton]

/-- In the plane, a round circle is a loop around at most one puncture: the disc that
it bounds is unique. -/
theorem eq_of_isPeripheralLoopAround_sphere {V : Set ℂ} {v w c : ℂ} {r : ℝ} (hr : 0 < r)
    (hv : IsPeripheralLoopAround V v (sphere c r))
    (hw : IsPeripheralLoopAround V w (sphere c r)) : v = w := by
  obtain ⟨-, f, hf, hC, hfV⟩ := isPeripheralLoopAround_iff.1 hv
  obtain ⟨-, g, hg, hC', hgV⟩ := isPeripheralLoopAround_iff.1 hw
  have h1 := Surface.Disc.range_eq_closedBall hf.continuous hf.injective hr hC
  have h2 := Surface.Disc.range_eq_closedBall hg.continuous hg.injective hr hC'
  rw [h1] at hfV
  rw [h2, hfV] at hgV
  exact singleton_eq_singleton_iff.1 hgV

/-- Peripheral loops pass to a larger space: if `e` embeds `X` in `Y` and the punctures of `Y`
lying in the image of `X` are exactly the images of the punctures of `X`, then the image of a
loop around `v` is a loop around the image of `v`. -/
theorem isPeripheralLoopAround_image_of_isEmbedding {e : X → Y} (he : IsEmbedding e)
    {V : Set X} {W : Set Y} (hW : e ⁻¹' W = V) {v : X} {C : Set X}
    (h : IsPeripheralLoopAround V v C) : IsPeripheralLoopAround W (e v) (e '' C) := by
  obtain ⟨hv, f, hf, hC, hfV⟩ := isPeripheralLoopAround_iff.1 h
  refine isPeripheralLoopAround_iff.2
    ⟨fun ⟨c, hc, hcv⟩ => hv (he.injective hcv ▸ hc), e ∘ f, he.comp hf, ?_, ?_⟩
  · rw [image_comp, hC]
  · ext y
    simp only [mem_inter_iff, mem_range, Function.comp_apply, mem_singleton_iff]
    constructor
    · rintro ⟨⟨z, rfl⟩, hy⟩
      have hz : f z ∈ range f ∩ V := ⟨mem_range_self z, by rw [← hW]; exact hy⟩
      rw [hfV] at hz
      rw [hz]
    · rintro rfl
      have hz : v ∈ range f ∩ V := by rw [hfV]; rfl
      obtain ⟨⟨z, hz⟩, hvV⟩ := hz
      exact ⟨⟨z, by rw [hz]⟩, by rw [← hW] at hvV; exact hvV⟩

/-! ### The twice-punctured sphere -/

/-- The inversion `z ↦ 1 / z` of the plane, extended to a map into the Riemann sphere by sending
the origin to the point at infinity. -/
noncomputable def sphereInversion (z : ℂ) : OnePoint ℂ :=
  if z = 0 then ∞ else ((z⁻¹ : ℂ) : OnePoint ℂ)

/-- The inversion is continuous, also at the origin. -/
theorem continuous_sphereInversion : Continuous sphereInversion := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have h0 : sphereInversion 0 = ∞ := if_pos rfl
    rw [ContinuousAt, h0, ← nhdsNE_sup_pure, tendsto_sup]
    constructor
    · have h1 : Tendsto (fun z : ℂ => z⁻¹) (𝓝[≠] 0) (coclosedCompact ℂ) := by
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
        exact tendsto_inv₀_nhdsNE_zero
      refine (tendsto_coe_infty.comp h1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      simp [sphereInversion, show w ≠ 0 from hw]
    · rw [tendsto_pure_left]
      intro s hs
      rw [h0]
      exact mem_of_mem_nhds hs
  · have h1 : ContinuousAt (fun w : ℂ => ((w⁻¹ : ℂ) : OnePoint ℂ)) z :=
      continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    simp [sphereInversion, show w ≠ 0 from hw]

/-- The inversion is injective. -/
theorem sphereInversion_injective : Function.Injective sphereInversion := by
  intro z w h
  by_cases hz : z = 0 <;> by_cases hw : w = 0
  · rw [hz, hw]
  · simp [sphereInversion, hz, hw] at h
  · simp [sphereInversion, hz, hw] at h
  · simpa [sphereInversion, hz, hw] using h

/-- On the twice-punctured sphere, the Riemann sphere punctured at `0` and `∞`, the unit circle is
a loop around each of the two punctures: it bounds the unit disc, which contains `0`,
and the complementary disc, which contains `∞`.  So the puncture that a peripheral loop goes
around need not be unique. -/
theorem isPeripheralLoopAround_twice_punctured_sphere :
    IsPeripheralLoopAround ({((0 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ))
        ((0 : ℂ) : OnePoint ℂ) ((↑) '' sphere (0 : ℂ) 1) ∧
      IsPeripheralLoopAround ({((0 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ)) ∞
        ((↑) '' sphere (0 : ℂ) 1) := by
  constructor
  · refine isPeripheralLoopAround_image_of_isEmbedding OnePoint.isOpenEmbedding_coe.isEmbedding ?_
      (isPeripheralLoopAround_sphere (V := {0}) one_pos (by simp))
    ext z
    simp
  · refine isPeripheralLoopAround_iff.2 ⟨?_, fun z => sphereInversion (z : ℂ), ?_, ?_, ?_⟩
    · rintro ⟨z, -, hz⟩
      exact coe_ne_infty z hz
    · exact ((continuous_sphereInversion.comp continuous_subtype_val).isClosedEmbedding
        (sphereInversion_injective.comp Subtype.val_injective)).isEmbedding
    · ext w
      simp only [mem_image, mem_ofPred_eq, mem_sphere_iff_norm, sub_zero]
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hz0 : (z : ℂ) ≠ 0 := by
          intro h
          rw [h, norm_zero] at hz
          exact zero_ne_one hz
        exact ⟨(z : ℂ)⁻¹, by rw [norm_inv, hz, inv_one], by simp [sphereInversion, hz0]⟩
      · rintro ⟨u, hu, rfl⟩
        have hu0 : u ≠ 0 := by
          intro h
          rw [h, norm_zero] at hu
          exact zero_ne_one hu
        refine ⟨⟨u⁻¹, by simp [hu]⟩, by simp [hu], ?_⟩
        simp [sphereInversion, hu0]
    · ext w
      simp only [mem_inter_iff, mem_range, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨⟨z, rfl⟩, h | h⟩
        · exfalso
          by_cases hz : (z : ℂ) = 0
          · simp [sphereInversion, hz] at h
          · simp [sphereInversion, hz] at h
        · exact h
      · rintro rfl
        exact ⟨⟨⟨0, by simp⟩, by simp [sphereInversion]⟩, Or.inr rfl⟩


/-! ### Comparison with the peripheral loops of the punctured space -/

/-- Let `S` be a compact Hausdorff space and `V` a finite set of its points.  A subset of the
complement of `V` is a peripheral loop of that complement exactly when it is a peripheral loop
around some point of `V`. -/
theorem isPeripheralLoop_iff_exists_isPeripheralLoopAround {S : Type*} [TopologicalSpace S]
    [T2Space S] [CompactSpace S] {V : Set S} (hV : V.Finite) (C : Set ↥Vᶜ) :
    IsPeripheralLoop C ↔ ∃ v ∈ V, IsPeripheralLoopAround V v (Subtype.val '' C) := by
  rw [PeripheralSanity.isPeripheralLoop_iff_bounds_disc_with_one_puncture hV]
  constructor
  · rintro ⟨f, z₀, hf, hC, hfV⟩
    have hz₀ : f z₀ ∈ V := by
      have : z₀ ∈ f ⁻¹' V := by
        rw [hfV]
        exact mem_singleton z₀
      exact this
    refine ⟨f z₀, hz₀, isPeripheralLoopAround_iff.2 ⟨?_, f, hf, hC, ?_⟩⟩
    · rintro ⟨x, -, hx⟩
      exact x.2 (hx ▸ hz₀)
    · ext y
      simp only [mem_inter_iff, mem_range, mem_singleton_iff]
      constructor
      · rintro ⟨⟨z, rfl⟩, hy⟩
        have : z ∈ f ⁻¹' V := hy
        rw [hfV, mem_singleton_iff] at this
        rw [this]
      · rintro rfl
        exact ⟨⟨z₀, rfl⟩, hz₀⟩
  · rintro ⟨v, -, h⟩
    obtain ⟨-, f, hf, hC, hfV⟩ := isPeripheralLoopAround_iff.1 h
    have hv : v ∈ range f ∩ V := by
      rw [hfV]
      exact mem_singleton v
    obtain ⟨⟨z₀, rfl⟩, hz₀⟩ := hv
    refine ⟨f, z₀, hf, hC, ?_⟩
    ext z
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hz
      have : f z ∈ range f ∩ V := ⟨mem_range_self z, hz⟩
      rw [hfV, mem_singleton_iff] at this
      exact hf.injective this
    · rintro rfl
      exact hz₀

/-! ### Small loops around the punctures of a surface -/

/-- Small loops around a puncture exist on every punctured surface: in a closed surface `X` with
a finite set `V` of punctures, each puncture `v` has a loop around it inside any given
neighbourhood of `v`. -/
theorem exists_isPeripheralLoopAround_subset_of_isOfType {g : ℕ} (hX : IsOfType X g 0 0)
    {V : Set X} (hV : V.Finite) {v : X} (hv : v ∈ V) {O : Set X} (hO : O ∈ 𝓝 v) :
    ∃ C ⊆ O, IsPeripheralLoopAround V v C := by
  have := hX.t2Space
  have hW : O ∩ (V \ {v})ᶜ ∈ 𝓝 v :=
    Filter.inter_mem hO
      ((hV.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  obtain ⟨φ, hφ, h0, hsub⟩ :=
    (hX.forall_isPlanarAt_iff.2 rfl v).exists_isOpenEmbedding_complex hW
  refine ⟨φ '' sphere 0 1, ?_, ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    exact (hsub (mem_range_self z)).1
  · have hpre : φ ⁻¹' V = {0} := by
      ext z
      simp only [mem_preimage, mem_singleton_iff]
      refine ⟨fun hz => hφ.injective ?_, fun hz => by rw [hz, h0]; exact hv⟩
      rw [h0]
      by_contra hne
      exact (hsub (mem_range_self z)).2 ⟨hz, hne⟩
    rw [← h0]
    exact isPeripheralLoopAround_image_of_isEmbedding hφ.isEmbedding hpre
      isPeripheralLoopAround_unit_circle

/-- The torus with the puncture `(1, 1)` has a loop around its puncture: a simple closed curve
off the puncture which bounds a disc of the closed torus containing it. -/
theorem exists_isPeripheralLoopAround_torus :
    ∃ C : Set (Circle × Circle),
      IsPeripheralLoopAround {((1 : Circle), (1 : Circle))} ((1 : Circle), (1 : Circle)) C ∧
        ((1 : Circle), (1 : Circle)) ∉ C := by
  obtain ⟨C, -, hC⟩ := exists_isPeripheralLoopAround_subset_of_isOfType isOfType_torus
    (finite_singleton ((1 : Circle), (1 : Circle))) (mem_singleton _) univ_mem
  exact ⟨C, hC, (isPeripheralLoopAround_iff.1 hC).1⟩

/-- The sphere with four punctures has a small loop around each of them, inside any given
neighbourhood of the puncture: the four loops of the four-punctured sphere. -/
theorem exists_isPeripheralLoopAround_fourPuncturedSphere
    (v : Fin 4 → standard 0) (hv : Function.Injective v) :
    ∃ C : Fin 4 → Set (standard 0), ∀ i, IsPeripheralLoopAround (range v) (v i) (C i) ∧
      ∀ j, v j ∉ C i := by
  have hS : IsOfType (standard 0) 0 0 0 := isOfType_of_homeomorph_standard (Homeomorph.refl _)
  choose C hC using fun i => exists_isPeripheralLoopAround_subset_of_isOfType hS
    (finite_range v) (mem_range_self i) (O := univ) univ_mem
  exact ⟨C, fun i => ⟨(hC i).2, fun j hj =>
    Set.disjoint_left.1 (disjoint_of_isPeripheralLoopAround (hC i).2) hj (mem_range_self j)⟩⟩

end Surface.PeripheralAroundSanity
