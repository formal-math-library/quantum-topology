/-
Tests for collars.
-/
import Canon.Published2.HalfCollar.Topological
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.NhdsSet

/-!
# Tests for collars

* The unit sphere has a collar in the closed unit ball: the shell between the radii `1 / 2` and `1`.
* A point of the line has no collar: its neighbourhoods lie on both sides.
* A collar of `B` is a neighbourhood of `B`.
* Let `P` be a compact subset of a Hausdorff space.  If the part below the level one of a collar of
  the frontier of `P` in `P` is cut off, the frontier of the rest is the level one.
-/

namespace Published2.HalfCollarSanity

open Set Topology unitInterval HalfCollar

variable {X : Type*} [TopologicalSpace X] {B : Set X} {c : B × I → X}

/-- The shell between the radii `1 / 2` and `1` is a collar of the unit sphere in the closed ball.
-/
theorem isCollar_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ c, IsCollar {x : Metric.closedBall (0 : E) 1 | ‖(x : E)‖ = 1} c ∧
      ∀ x t, (c (x, t) : E) = (1 - t / 2 : ℝ) • (x : E) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have h0 : CompactSpace {x : Metric.closedBall (0 : E) 1 | ‖(x : E)‖ = 1} :=
    isCompact_iff_compactSpace.1 (isClosed_eq (by fun_prop) continuous_const).isCompact
  have h1 : ∀ p : {x : Metric.closedBall (0 : E) 1 | ‖(x : E)‖ = 1} × I,
      ‖(1 - p.2 / 2 : ℝ) • (p.1 : E)‖ = 1 - p.2 / 2 := fun p => by
    rw [norm_smul, show ‖(p.1 : E)‖ = 1 from p.1.2, mul_one, Real.norm_of_nonneg]
    linarith [p.2.2.2]
  have h2 : ∀ p : {x : Metric.closedBall (0 : E) 1 | ‖(x : E)‖ = 1} × I,
      (1 - p.2 / 2 : ℝ) • (p.1 : E) ∈ Metric.closedBall 0 1 := fun p =>
    mem_closedBall_zero_iff.2 ((h1 p).trans_le (by linarith [p.2.2.1]))
  have h3 : Continuous fun p : {x : Metric.closedBall (0 : E) 1 | ‖(x : E)‖ = 1} × I =>
      (⟨_, h2 p⟩ : Metric.closedBall (0 : E) 1) := Continuous.subtype_mk (by fun_prop) _
  refine ⟨_, ⟨(h3.isClosedEmbedding fun p q hpq => ?_).isEmbedding, fun x => ?_, ?_⟩,
    fun x t => rfl⟩
  · have h4 : (1 - p.2 / 2 : ℝ) • (p.1 : E) = (1 - q.2 / 2 : ℝ) • (q.1 : E) :=
      congrArg Subtype.val hpq
    have h5 : p.2 = q.2 := Subtype.ext (by linarith [h1 p, h1 q, congrArg norm h4])
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) h5
    rw [h5] at h4
    exact smul_right_injective E (show (1 - q.2 / 2 : ℝ) ≠ 0 by linarith [q.2.2.2]) h4
  · exact Subtype.ext (by simp)
  · convert isOpen_lt (f := fun _ => (1 / 2 : ℝ))
      (g := fun y : Metric.closedBall (0 : E) 1 => ‖(y : E)‖) continuous_const (by fun_prop)
    refine Subset.antisymm (image_subset_iff.2 fun p hp => ?_) fun y hy => ?_
    · have h4 : (p.2 : ℝ) < 1 := hp
      exact (show (1 / 2 : ℝ) < 1 - p.2 / 2 by linarith).trans_eq (h1 p).symm
    · have h4 : 1 / 2 < ‖(y : E)‖ := hy
      have h5 : ‖(y : E)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
      have h6 : ‖(y : E)‖ ≠ 0 := by linarith
      have h7 : ‖‖(y : E)‖⁻¹ • (y : E)‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h6]
      refine ⟨(⟨⟨‖(y : E)‖⁻¹ • (y : E), mem_closedBall_zero_iff.2 h7.le⟩, h7⟩,
        ⟨2 * (1 - ‖(y : E)‖), by linarith, by linarith⟩),
          show 2 * (1 - ‖(y : E)‖) < 1 by linarith, ?_⟩
      refine Subtype.ext ?_
      simp only [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), sub_sub_cancel]
      exact smul_inv_smul₀ h6 _

/-- A point of the line has no collar. -/
theorem not_isCollar_point (c : ({0} : Set ℝ) × I → ℝ) : ¬ IsCollar {0} c := by
  intro h
  have h1 : (0 : ℝ) ≤ 1 := zero_le_one
  let f : ℝ → ℝ := fun t => c (⟨0, rfl⟩, projIcc 0 1 h1 t)
  have h2 : Continuous f :=
    h.isEmbedding.continuous.comp (continuous_const.prodMk continuous_projIcc)
  have h3 : InjOn f (Icc 0 1) := fun s hs t ht hst => by
    have h4 := congrArg (fun p => (p.2 : ℝ)) (h.isEmbedding.injective hst)
    simpa [projIcc_of_mem h1 hs, projIcc_of_mem h1 ht] using h4
  have h5 : f 0 = 0 := (congrArg (fun t => c (_, t)) (projIcc_left h1)).trans (h.apply_zero _)
  have h6 : ∀ p, c p = f p.2 := fun p => by simp [f, Subsingleton.elim _ p.1]
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 h.isOpen_image 0
    ⟨(⟨0, rfl⟩, 0), by simp, h.apply_zero _⟩
  obtain ⟨p, -, hp⟩ := hsub (show ε / 2 ∈ Metric.ball 0 ε by simpa [abs_of_pos hε] using hε)
  obtain ⟨q, -, hq⟩ := hsub (show -(ε / 2) ∈ Metric.ball 0 ε by simpa [abs_of_pos hε] using hε)
  rw [h6] at hp hq
  have h7 := left_mem_Icc.2 h1
  rcases h2.continuousOn.strictMonoOn_of_injOn_Icc' h1 h3 with h8 | h8
  · linarith [h8.monotoneOn h7 q.2.2 q.2.2.1]
  · linarith [h8.antitoneOn h7 p.2.2 p.2.2.1]

/-- A collar of `B` is a neighbourhood of `B`. -/
theorem range_mem_nhdsSet (h : IsCollar B c) : range c ∈ 𝓝ˢ B :=
  Filter.mem_of_superset (h.isOpen_image.mem_nhdsSet.2 fun x hx =>
    ⟨(⟨x, hx⟩, 0), show (0 : I) < 1 from zero_lt_one, h.apply_zero _⟩) (image_subset_range _ _)

/-- **The frontier of the rest.** If a collar of the frontier of the compact set `P` is cut off from
`P`, the frontier of the rest is the outer level of the collar. -/
theorem frontier_rest [T2Space X] {P : Set X} (hP : IsCompact P)
    {c : (Subtype.val ⁻¹' frontier P : Set P) × I → P}
    (h : IsCollar (Subtype.val ⁻¹' frontier P) c) :
    frontier (Subtype.val '' (c '' {p | p.2 < 1})ᶜ) = Subtype.val '' (c '' {p | p.2 = 1}) := by
  have h1 := hP.isClosed.isClosedEmbedding_subtypeVal
  have h2 := h1.isClosedMap _ h.isOpen_image.isClosed_compl
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP
  have : CompactSpace (Subtype.val ⁻¹' frontier P : Set P) :=
    isCompact_iff_compactSpace.1 (isClosed_frontier.preimage continuous_subtype_val).isCompact
  refine Subset.antisymm (fun x hx => ?_) ?_
  · obtain ⟨y, hy, rfl⟩ := h2.frontier_subset hx
    by_contra hn
    have h3 : (y : X) ∈ interior P := by
      by_contra hi
      exact hy ⟨(⟨y, subset_closure y.2, hi⟩, 0), show (0 : I) < 1 from zero_lt_one, h.apply_zero _⟩
    have h4 : (y : X) ∉ Subtype.val '' range c := by
      rintro ⟨_, ⟨p, rfl⟩, hp⟩
      rcases lt_or_eq_of_le p.2.2.2 with h5 | h5
      · exact hy ⟨p, h5, Subtype.ext hp⟩
      · exact hn ⟨_, ⟨p, Subtype.ext h5, rfl⟩, hp⟩
    refine hx.2 (mem_interior.2 ⟨interior P \ Subtype.val '' range c, fun z hz => ?_,
      isOpen_interior.sdiff (h1.isClosedMap _ (isCompact_range h.isEmbedding.continuous).isClosed),
      h3, h4⟩)
    exact ⟨⟨z, interior_subset hz.1⟩, fun h5 => hz.2 ⟨_, image_subset_range _ _ h5, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [frontier_eq_closure_inter_closure]
    have h3 : p.2 ∈ closure (Iio 1) := by
      rw [closure_Iio' (a := (1 : I)) ⟨0, zero_lt_one⟩]
      exact hp.le
    have h4 : p ∈ closure {q | q.2 < 1} := isOpenMap_snd.preimage_closure_subset_closure_preimage h3
    refine ⟨subset_closure ⟨_, fun ⟨q, hq, hqp⟩ => ?_, rfl⟩,
      map_mem_closure (f := fun q => (c q : X))
        (continuous_subtype_val.comp h.isEmbedding.continuous) h4
        fun q hq ⟨y, hy, hyq⟩ => hy ⟨q, hq, Subtype.ext hyq.symm⟩⟩
    exact (h.isEmbedding.injective hqp ▸ hq).ne hp

end Published2.HalfCollarSanity
