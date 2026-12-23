import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Strictly star-shaped bodies are balls

A compact set around the origin of a normed space whose points, shrunk towards the origin, are
interior points is carried to the closed ball by the radial map, its frontier to the sphere.

## Main results

* `Canon.exists_homeomorph_closedBall_of_strictStar`.
-/

noncomputable section

open Set Metric Filter
open scoped Topology

namespace Canon

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set V}

/-- The largest multiple of `u` in `K`. -/
def radialExtent (K : Set V) (u : V) : ℝ := sSup {a : ℝ | 0 ≤ a ∧ a • u ∈ K}

variable (hK : IsCompact K) (h0 : (0 : V) ∈ interior K)
  (hstar : ∀ x ∈ K, ∀ a : ℝ, 0 ≤ a → a < 1 → a • x ∈ interior K)
include hK h0

omit h0 in
theorem isClosed_multiples (u : V) : IsClosed {a : ℝ | 0 ≤ a ∧ a • u ∈ K} :=
  isClosed_Ici.inter (hK.isClosed.preimage (continuous_id.smul continuous_const))

omit h0 in
theorem exists_bound_radialExtent :
    ∃ b, ∀ u : V, ‖u‖ = 1 → ∀ a : ℝ, 0 ≤ a → a • u ∈ K → a ≤ b := by
  obtain ⟨b, hb⟩ := hK.isBounded.exists_norm_le
  exact ⟨b, fun u hu a ha h => by simpa [norm_smul, hu, abs_of_nonneg ha] using hb _ h⟩

theorem radialExtent_mem {u : V} (hu : ‖u‖ = 1) :
    radialExtent K u • u ∈ K ∧ 0 < radialExtent K u ∧
      ∀ a, 0 ≤ a → a • u ∈ K → a ≤ radialExtent K u := by
  obtain ⟨b, hb⟩ := exists_bound_radialExtent hK
  have hbdd : BddAbove {a : ℝ | 0 ≤ a ∧ a • u ∈ K} := ⟨b, fun a ha => hb u hu a ha.1 ha.2⟩
  have hne : {a : ℝ | 0 ≤ a ∧ a • u ∈ K}.Nonempty :=
    ⟨0, le_rfl, by simpa using interior_subset h0⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ h0
  have hpos : δ / 2 ≤ radialExtent K u := le_csSup hbdd ⟨by linarith, interior_subset (hball (by
    rw [mem_ball_zero_iff, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    linarith))⟩
  exact ⟨((isClosed_multiples hK u).csSup_mem hne hbdd).2, lt_of_lt_of_le (half_pos hδ) hpos,
    fun a ha h => le_csSup hbdd ⟨ha, h⟩⟩

include hstar

theorem mem_interior_of_lt_radialExtent {u : V} (hu : ‖u‖ = 1) {a : ℝ} (ha : 0 ≤ a)
    (h : a < radialExtent K u) : a • u ∈ interior K := by
  obtain ⟨hm, hp, -⟩ := radialExtent_mem hK h0 hu
  have := hstar _ hm (a / radialExtent K u) (div_nonneg ha hp.le) ((div_lt_one hp).2 h)
  rwa [smul_smul, div_mul_cancel₀ _ hp.ne'] at this

/-- The extent is continuous on the sphere. -/
theorem continuousOn_radialExtent : ContinuousOn (radialExtent K) (sphere (0 : V) 1) := by
  intro u hu
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
  rw [ContinuousWithinAt, tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rcases lt_or_ge a 0 with h | h
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact h.trans (radialExtent_mem hK h0 (mem_sphere_zero_iff_norm.1 hv)).2.1
    · set a' := (a + radialExtent K u) / 2
      have hev : ∀ᶠ v in 𝓝[sphere (0 : V) 1] u, a' • v ∈ interior K :=
        (continuous_const_smul a').continuousWithinAt.eventually (isOpen_interior.mem_nhds
          (mem_interior_of_lt_radialExtent hK h0 hstar hu1 (by simp only [a']; linarith)
            (by simp only [a']; linarith)))
      filter_upwards [hev, self_mem_nhdsWithin] with v hv hv1
      exact lt_of_lt_of_le (by simp only [a']; linarith) ((radialExtent_mem hK h0
        (mem_sphere_zero_iff_norm.1 hv1)).2.2 a' (by simp only [a']; linarith)
          (interior_subset hv))
  · have h : a • u ∉ K := fun h => ha.not_ge ((radialExtent_mem hK h0 hu1).2.2 a
      ((radialExtent_mem hK h0 hu1).2.1.trans ha).le h)
    have hev : ∀ᶠ v in 𝓝[sphere (0 : V) 1] u, a • v ∉ K :=
      (continuous_const_smul a).continuousWithinAt.eventually
        (hK.isClosed.isOpen_compl.mem_nhds h)
    filter_upwards [hev, self_mem_nhdsWithin] with v hv hv1
    by_contra hle
    obtain ⟨hm, hp, -⟩ := radialExtent_mem hK h0 (mem_sphere_zero_iff_norm.1 hv1)
    rcases (not_lt.1 hle).eq_or_lt with h | h
    · exact hv (h ▸ hm)
    · exact hv (interior_subset (mem_interior_of_lt_radialExtent hK h0 hstar
        (mem_sphere_zero_iff_norm.1 hv1) ((radialExtent_mem hK h0 hu1).2.1.trans ha).le h))

/-- The radial map from the closed ball. -/
def radialExtentMap (K : Set V) (x : closedBall (0 : V) 1) : V :=
  radialExtent K (‖(x : V)‖⁻¹ • (x : V)) • (x : V)

/-- A compact set around the origin whose shrunk points are interior is a closed ball, the
points of the frontier lying over the sphere, and all points over their own rays. -/
theorem exists_homeomorph_closedBall_of_strictStar [FiniteDimensional ℝ V] :
    ∃ φ : closedBall (0 : V) 1 ≃ₜ K, (∀ x, (φ x : V) ∈ frontier K ↔ ‖(x : V)‖ = 1) ∧
      ∀ x, ∃ a : ℝ, 0 < a ∧ (φ x : V) = a • (x : V) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have hunit : ∀ x : V, x ≠ 0 → ‖‖x‖⁻¹ • x‖ = 1 := fun x hx => norm_smul_inv_norm hx
  have hmem : ∀ x : closedBall (0 : V) 1, radialExtentMap K x ∈ K := fun x => by
    by_cases hx : (x : V) = 0
    · simpa [radialExtentMap, hx] using interior_subset h0
    obtain ⟨hm, hp, -⟩ := radialExtent_mem hK h0 (hunit _ hx)
    have e : radialExtentMap K x = ‖(x : V)‖ • radialExtent K (‖(x : V)‖⁻¹ • (x : V)) •
        ‖(x : V)‖⁻¹ • (x : V) := by
      rw [radialExtentMap, smul_smul, smul_smul]
      congr 1
      field_simp [norm_ne_zero_iff.2 hx]
    rcases (mem_closedBall_zero_iff.1 x.2).eq_or_lt with h | h
    · rw [e, h, one_smul]; simpa only [h] using hm
    · exact e ▸ interior_subset (hstar _ hm _ (norm_nonneg _) h)
  obtain ⟨b, hb⟩ := exists_bound_radialExtent hK
  have hcont : Continuous (radialExtentMap K) := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : (x : V) = 0
    · rw [ContinuousAt, show radialExtentMap K x = 0 by simp [radialExtentMap, hx]]
      refine squeeze_zero_norm (a := fun y : closedBall (0 : V) 1 => |b| * ‖(y : V)‖)
        (fun y => ?_) ?_
      · by_cases hy : (y : V) = 0
        · simp [radialExtentMap, hy]
        obtain ⟨hm, hp, -⟩ := radialExtent_mem hK h0 (hunit _ hy)
        rw [radialExtentMap, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
        gcongr
        exact (hb _ (hunit _ hy) _ hp.le hm).trans (le_abs_self b)
      · have h : Continuous fun y : closedBall (0 : V) 1 => |b| * ‖(y : V)‖ := by fun_prop
        simpa [hx] using h.tendsto x
    · have hev : ∀ᶠ y : closedBall (0 : V) 1 in 𝓝 x, (y : V) ≠ 0 :=
        continuous_subtype_val.continuousAt.eventually_ne hx
      have hdir : ContinuousAt (fun y : closedBall (0 : V) 1 => ‖(y : V)‖⁻¹ • (y : V)) x :=
        ((continuous_subtype_val.norm.continuousAt).inv₀ (norm_ne_zero_iff.2 hx)).smul
          continuous_subtype_val.continuousAt
      refine ContinuousAt.smul ?_ continuous_subtype_val.continuousAt
      exact ((continuousOn_radialExtent hK h0 hstar _
        (mem_sphere_zero_iff_norm.2 (hunit _ hx))).tendsto).comp
          (tendsto_nhdsWithin_iff.2 ⟨hdir, hev.mono fun y hy =>
            mem_sphere_zero_iff_norm.2 (hunit _ hy)⟩)
  have hray : ∀ x : closedBall (0 : V) 1, ∃ a : ℝ, 0 < a ∧ radialExtentMap K x = a • (x : V) :=
    fun x => by
      by_cases hx : (x : V) = 0
      · exact ⟨1, one_pos, by simp [radialExtentMap, hx]⟩
      · exact ⟨_, (radialExtent_mem hK h0 (hunit _ hx)).2.1, rfl⟩
  have hinj : Function.Injective (radialExtentMap K) := fun x y h => by
    obtain ⟨a, ha, hax⟩ := hray x
    obtain ⟨c, hc, hcy⟩ := hray y
    by_cases hx : (x : V) = 0
    · refine Subtype.ext (hx.trans ?_)
      rw [hax, hcy, hx, smul_zero, eq_comm, smul_eq_zero] at h
      exact (h.resolve_left hc.ne').symm
    have hy : (y : V) ≠ 0 := fun e => by
      rw [hax, hcy, e, smul_zero, smul_eq_zero] at h
      exact hx (h.resolve_left ha.ne')
    have hd : ‖(x : V)‖⁻¹ • (x : V) = ‖(y : V)‖⁻¹ • (y : V) := by
      have e : (y : V) = (a / c) • (x : V) := by
        rw [div_eq_inv_mul, mul_smul, ← hax, h, hcy, inv_smul_smul₀ hc.ne']
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ha hc), smul_smul]
      congr 1
      field_simp
    simp only [radialExtentMap, hd] at h
    exact Subtype.ext (smul_right_injective V (radialExtent_mem hK h0 (hunit _ hy)).2.1.ne' h)
  have hsurj : ∀ z ∈ K, ∃ x, radialExtentMap K x = z := fun z hz => by
    by_cases hz0 : z = 0
    · exact ⟨⟨0, by simp⟩, by simp [radialExtentMap, hz0]⟩
    obtain ⟨-, hp, hmax⟩ := radialExtent_mem hK h0 (hunit _ hz0)
    have hle := hmax ‖z‖ (norm_nonneg _) (by rwa [smul_inv_smul₀ (norm_ne_zero_iff.2 hz0)])
    refine ⟨⟨(radialExtent K (‖z‖⁻¹ • z))⁻¹ • z, ?_⟩, ?_⟩
    · rwa [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp,
        inv_mul_le_iff₀ hp, mul_one]
    · have hd : ‖(radialExtent K (‖z‖⁻¹ • z))⁻¹ • z‖⁻¹ • (radialExtent K (‖z‖⁻¹ • z))⁻¹ • z =
          ‖z‖⁻¹ • z := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp, smul_smul]
        congr 1
        field_simp [hp.ne', norm_ne_zero_iff.2 hz0]
      simp only [radialExtentMap, hd, smul_inv_smul₀ hp.ne']
  let f : closedBall (0 : V) 1 → K := fun x => ⟨radialExtentMap K x, hmem x⟩
  have hbij : Function.Bijective f := ⟨fun x y h => hinj (congrArg Subtype.val h),
    fun z => (hsurj z z.2).imp fun x hx => Subtype.ext hx⟩
  refine ⟨(hcont.subtype_mk hmem).homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij),
    fun x => ?_, hray⟩
  change radialExtentMap K x ∈ frontier K ↔ _
  rw [hK.isClosed.frontier_eq, Set.mem_sdiff]
  refine ⟨fun h => ?_, fun h => ⟨hmem x, fun hi => ?_⟩⟩
  · refine (mem_closedBall_zero_iff.1 x.2).eq_or_lt.resolve_right fun hlt => h.2 ?_
    by_cases hx : (x : V) = 0
    · simpa [radialExtentMap, hx] using h0
    obtain ⟨-, hp, -⟩ := radialExtent_mem hK h0 (hunit _ hx)
    have := mem_interior_of_lt_radialExtent hK h0 hstar (hunit _ hx)
      (mul_nonneg hp.le (norm_nonneg (x : V))) (mul_lt_of_lt_one_right hp hlt)
    rwa [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), mul_one] at this
  · have hu : ‖(x : V)‖⁻¹ • (x : V) = x := by rw [h, inv_one, one_smul]
    obtain ⟨-, hp, hmax⟩ := radialExtent_mem hK h0 h
    simp only [radialExtentMap, hu] at hi
    have hev : ∀ᶠ a in 𝓝 (radialExtent K (x : V)), a • (x : V) ∈ K :=
      ((continuous_id.smul continuous_const).tendsto (radialExtent K (x : V))).eventually
        (mem_interior_iff_mem_nhds.1 hi)
    obtain ⟨a, ha, hlt⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (radialExtent K (x : V))))).exists
    exact (hmax a (hp.trans hlt).le ha).not_gt hlt

end Canon
