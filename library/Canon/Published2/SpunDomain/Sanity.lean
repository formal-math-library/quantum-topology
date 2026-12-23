import Canon.Published2.RegularDomain.DefiningFunction.Sanity
import Canon.Published2.SpunDomain
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Tests of spun domains

* Example: the closed unit disc gives the unit sphere.
* Properties: there is a sphere over each point of the domain and nothing over the other points; the
  product of the domain with a unit sphere parametrises the spun domain, and is collapsed just over
  the boundary of the domain; the spun domain of a compact domain is compact; if the domain is a
  regular domain then the spun domain is the frontier of one.
-/

namespace Published2.SpunDomain.Sanity

open Metric Set
open scoped ContDiff Manifold

section Points

variable {X V : Type*} [NormedAddCommGroup V] {f : X → ℝ} {p : X} {v : V}

/-- Property.  Over a point of the domain there is a sphere. -/
theorem preimage_eq_sphere (hp : f p ≤ 0) :
    {v : V | (p, v) ∈ spunDomain V f} = sphere 0 (√(-f p)) := by
  ext v
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg v) (Real.sqrt_nonneg _),
    Real.sq_sqrt (neg_nonneg.2 hp), eq_neg_iff_add_eq_zero, add_comm]
  rfl

/-- Property.  There is nothing over the other points. -/
theorem nonpos_of_mem (h : (p, v) ∈ spunDomain V f) : f p ≤ 0 := by
  have h1 : f p + ‖v‖ ^ 2 = 0 := h
  nlinarith [sq_nonneg ‖v‖]

/-- Example.  The spun domain of the closed unit disc is the unit sphere. -/
theorem mem_spunDomain_disc_iff {E : Type*} [NormedAddCommGroup E] {q : E × V} :
    q ∈ spunDomain V (fun p : E => ‖p‖ ^ 2 - 1) ↔
      WithLp.toLp 2 q ∈ sphere (0 : WithLp 2 (E × V)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    WithLp.prod_norm_sq_eq_of_L2, one_pow, ← sub_eq_zero, sub_eq_add_neg, add_right_comm]
  rfl

variable [NormedSpace ℝ V]

/-- Property.  Each point of the spun domain comes from a point of the domain that has been turned
into the direction of a unit vector. -/
theorem mem_iff_exists_eq_smul [Nontrivial V] :
    (p, v) ∈ spunDomain V f ↔ f p ≤ 0 ∧ ∃ u : V, ‖u‖ = 1 ∧ v = √(-f p) • u := by
  have h1 : f p ≤ 0 → ((p, v) ∈ spunDomain V f ↔ ‖v‖ = √(-f p)) := fun hp => by
    rw [← mem_sphere_zero_iff_norm, ← preimage_eq_sphere hp]
    rfl
  constructor
  · intro h
    have hp := nonpos_of_mem h
    refine ⟨hp, ?_⟩
    rw [← (h1 hp).1 h]
    obtain rfl | hv := eq_or_ne v 0
    · obtain ⟨u, hu⟩ := exists_norm_eq V zero_le_one
      exact ⟨u, hu, by simp⟩
    · exact ⟨‖v‖⁻¹ • v, by simp [norm_smul, hv], by simp [smul_smul, hv]⟩
  · rintro ⟨hp, u, hu, rfl⟩
    rw [h1 hp, norm_smul, hu, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Property.  The unit vector is determined over the interior of the domain and arbitrary over its
boundary. -/
theorem smul_eq_smul_iff (hp : f p ≤ 0) {u w : V} :
    √(-f p) • u = √(-f p) • w ↔ f p = 0 ∨ u = w := by
  obtain h | h := eq_or_ne (f p) 0
  · simp [h]
  · have : √(-f p) ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 (lt_of_le_of_ne hp h))).ne'
    rw [smul_right_inj this]
    simp [h]

/-- Property.  The spun domain of a compact domain is compact. -/
theorem isCompact [TopologicalSpace X] [FiniteDimensional ℝ V] (hf : Continuous f)
    (hc : IsCompact {p | f p ≤ 0}) : IsCompact (spunDomain V f) := by
  have := FiniteDimensional.proper_real V
  obtain ⟨m, hm⟩ := hc.bddBelow_image hf.continuousOn
  refine (hc.prod (isCompact_closedBall (0 : V) √(-m))).of_isClosed_subset ?_ ?_
  · exact isClosed_eq (by fun_prop) continuous_const
  · rintro ⟨p, v⟩ h
    have hp := nonpos_of_mem h
    have h1 : v ∈ sphere (0 : V) √(-f p) := (preimage_eq_sphere hp).subset h
    exact ⟨hp, mem_closedBall_zero_iff.2 ((mem_sphere_zero_iff_norm.1 h1).trans_le
      (Real.sqrt_le_sqrt (neg_le_neg (hm ⟨p, hp, rfl⟩))))⟩

end Points

/-- Property.  The spun domain of a regular domain is the frontier of a regular domain, so it is a
manifold without boundary. -/
theorem exists_isRegularSublevelSet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : E → ℝ} {D : Set E}
    (hD : RegularDomain.IsRegularSublevelSet 𝓘(ℝ, E) f 0 D) :
    ∃ W, RegularDomain.IsRegularSublevelSet 𝓘(ℝ, E × F) (fun q => f q.1 + ‖q.2‖ ^ 2) 0 W ∧
      frontier W = spunDomain F f := by
  obtain ⟨hf, hr, -⟩ := hD
  have hf' := hf.contDiff
  have hg : ContDiff ℝ ∞ fun q : E × F => f q.1 + ‖q.2‖ ^ 2 :=
    (hf'.comp contDiff_fst).add (contDiff_snd.norm_sq ℝ)
  have hW : RegularDomain.IsRegularSublevelSet 𝓘(ℝ, E × F) (fun q : E × F => f q.1 + ‖q.2‖ ^ 2) 0
      ((fun q => f q.1 + ‖q.2‖ ^ 2) ⁻¹' Iic 0) := by
    refine ⟨hg.contMDiff, fun q hq => ⟨(hg.differentiable (by simp) q).mdifferentiableAt, ?_⟩, rfl⟩
    have h1 : HasFDerivAt (fun q : E × F => f q.1 + ‖q.2‖ ^ 2)
        ((fderiv ℝ f q.1).comp (.fst ℝ E F) + (2 • innerSL ℝ q.2).comp (.snd ℝ E F)) q :=
      ((hf'.differentiable (by simp) q.1).hasFDerivAt.comp q hasFDerivAt_fst).add
        ((hasStrictFDerivAt_norm_sq q.2).hasFDerivAt.comp q hasFDerivAt_snd)
    have h2 : ∀ w : E × F, fderiv ℝ (fun q : E × F => f q.1 + ‖q.2‖ ^ 2) q w =
        fderiv ℝ f q.1 w.1 + 2 * inner ℝ q.2 w.2 := fun w => by
      rw [h1.fderiv]
      simp
    have h3 : Function.Surjective (fderiv ℝ (fun q : E × F => f q.1 + ‖q.2‖ ^ 2) q) := fun t => by
      obtain h | h := eq_or_ne q.2 0
      · have hs : Function.Surjective (fderiv ℝ f q.1) := by
          have := (hr q.1 (by simpa [h] using hq)).2
          rwa [mfderiv_eq_fderiv] at this
        obtain ⟨a, ha⟩ := hs t
        exact ⟨(a, 0), by simp [h2, ha]⟩
      · exact ⟨(0, (t / (2 * ‖q.2‖ ^ 2)) • q.2), by
          simp [h2, real_inner_smul_right]
          field_simp⟩
    rwa [mfderiv_eq_fderiv]
  exact ⟨_, hW, RegularDomain.Sanity.frontier_eq hW⟩

end Published2.SpunDomain.Sanity
