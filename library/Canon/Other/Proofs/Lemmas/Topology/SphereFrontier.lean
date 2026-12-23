import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.TietzeExtension

/-!
# Closed sets with frontier in a sphere

Maps of closed subsets of a space of low dimension to a sphere extend, as the extension to the
ambient space can be made to miss zero. So discs retreat into a closed set whose frontier lies in
a two-sphere in it: what of a disc is outside is replaced by its image in the sphere.

## Main results

* `Canon.exists_extension_unit_of_finrank_lt`
* `Canon.Chartwise.discsRetreat_of_frontier_subset_sphere`
-/

noncomputable section

open Set Metric Function Topology

namespace Canon

/-- A map to the unit sphere from a closed subset of a space of smaller dimension extends. -/
theorem exists_extension_unit_of_finrank_lt.{u, v} {V : Type u} {E : Type v} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TietzeExtension.{u} E] (hVE : Module.finrank ℝ V < Module.finrank ℝ E)
      {A : Set V} (hA : IsClosed A) {f : V → E}
    (hf : ContinuousOn f A) (h1 : ∀ x ∈ A, ‖f x‖ = 1) :
    ∃ g : V → E, Continuous g ∧ (∀ x, ‖g x‖ = 1) ∧ EqOn g f A := by
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hA
    ⟨fun x : A => f x, continuousOn_iff_continuous_domRestrict.1 hf⟩
  obtain ⟨φ, hφ, happrox, -⟩ := F.continuous.exists_contDiff_approx 1 continuous_const
    (ε := fun _ => (1 / 16 : ℝ)) fun _ => by norm_num
  obtain ⟨p, hp, hp0⟩ :=
    ((hφ.of_le le_rfl).dense_compl_range_of_finrank_lt_finrank hVE).exists_dist_lt (0 : E)
      (show (0 : ℝ) < 1 / 16 by norm_num)
  rw [dist_comm, dist_zero_right] at hp0
  let μ : V → ℝ := fun x => max 0 (min 1 (3 - 4 * ‖F x‖))
  have hμ : ∀ x, μ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let G : V → E := fun x => (1 - μ x) • F x + μ x • (φ x - p)
  have hG : Continuous G := by
    have := hφ.continuous
    fun_prop
  have hne : ∀ x, G x ≠ 0 := fun x h0 => by
    rcases eq_or_lt_of_le (hμ x).2 with h | h
    · simp only [G, h, sub_self, zero_smul, zero_add, one_smul, sub_eq_zero] at h0
      exact hp ⟨x, h0⟩
    · have hlt : 1 / 2 < ‖F x‖ := by
        by_contra hle
        exact h.ne (by simp only [μ]; rw [min_eq_left (by linarith), max_eq_right zero_le_one])
      have hd : ‖φ x - p - F x‖ ≤ 1 / 8 := by
        rw [show φ x - p - F x = (φ x - F x) - p by abel]
        refine (norm_sub_le _ _).trans ?_
        have h16 := happrox x
        rw [dist_eq_norm] at h16
        linarith
      have he : G x = F x + μ x • (φ x - p - F x) := by simp only [G]; module
      have hsmall : ‖μ x • (φ x - p - F x)‖ ≤ 1 / 8 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hμ x).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hμ x).2).trans hd
      rw [he, add_eq_zero_iff_eq_neg] at h0
      rw [h0, norm_neg] at hlt
      linarith
  refine ⟨fun x => ‖G x‖⁻¹ • G x,
    (hG.norm.inv₀ fun x => norm_ne_zero_iff.2 (hne x)).smul hG,
    fun x => by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne x))],
    fun x hx => ?_⟩
  have hFx : F x = f x := congrArg (fun g : C(A, E) => g ⟨x, hx⟩) hF
  have h0 : μ x = 0 := by simp [μ, hFx, h1 x hx]; norm_num
  simp [G, h0, hFx, h1 x hx]

/-- Discs retreat into a closed set with frontier in a two-sphere that lies in it. -/
theorem Chartwise.discsRetreat_of_frontier_subset_sphere {X : Type*} [TopologicalSpace X]
    {W S : Set X} (hW : IsClosed W) (hS : IsClosed S) (hSW : S ⊆ W) (hfr : frontier W ⊆ S)
    (e : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Chartwise.DiscsRetreat univ W := by
  classical
  intro f hf _ hfW
  set B := closedBall (0 : ℂ) 1
  -- where the disc is on the frontier, read in the sphere
  let h : ℂ → EuclideanSpace ℝ (Fin 3) := fun z => if hz : f z ∈ S then e ⟨f z, hz⟩ else 0
  have hA : IsClosed (B ∩ f ⁻¹' S) := hf.preimage_isClosed_of_isClosed isClosed_closedBall hS
  have hh : ContinuousOn h (B ∩ f ⁻¹' S) := by
    refine continuousOn_iff_continuous_domRestrict.2 (Continuous.congr
      (f := fun z : ↥(B ∩ f ⁻¹' S) => ((e ⟨f z, z.2.2⟩ : _) : EuclideanSpace ℝ (Fin 3))) ?_
      fun z => by simp [h, domRestrict, dif_pos (show f z ∈ S from z.2.2)])
    exact continuous_subtype_val.comp (e.continuous.comp
      ((continuousOn_iff_continuous_domRestrict.1 (hf.mono inter_subset_left)).subtype_mk _))
  obtain ⟨g, hg, hg1, hgh⟩ := exists_extension_unit_of_finrank_lt (f := h)
    (by rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin]; norm_num) hA hh
    fun z hz => by simp only [h, dif_pos (show f z ∈ S from hz.2), norm_eq_of_mem_sphere]
  let back : ℂ → X := fun z => e.symm ⟨g z, mem_sphere_zero_iff_norm.2 (hg1 z)⟩
  have hback : Continuous back := continuous_subtype_val.comp (e.symm.continuous.comp
    (hg.subtype_mk _))
  have hagree : ∀ z ∈ B, f z ∈ S → back z = f z := fun z hz hzS => by
    have : (⟨g z, mem_sphere_zero_iff_norm.2 (hg1 z)⟩ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =
        e ⟨f z, hzS⟩ := Subtype.ext ((hgh ⟨hz, hzS⟩).trans (dif_pos hzS))
    simp [back, this]
  let f' : ℂ → X := fun z => if f z ∈ W then f z else back z
  refine ⟨f', ?_, fun z _ => ?_, fun z hz => if_pos (hfW hz)⟩
  · have h₁ : ContinuousOn f' (B ∩ f ⁻¹' W) :=
      (hf.mono inter_subset_left).congr fun z hz => if_pos hz.2
    have h₂ : ContinuousOn f' (B ∩ f ⁻¹' closure Wᶜ) := hback.continuousOn.congr fun z hz => by
      by_cases hzW : f z ∈ W
      · rw [show f' z = f z from if_pos hzW, hagree z hz.1 (hfr ?_)]
        rw [frontier_eq_closure_inter_closure]
        exact ⟨subset_closure hzW, hz.2⟩
      · exact if_neg hzW
    have hcov : B = B ∩ f ⁻¹' W ∪ B ∩ f ⁻¹' closure Wᶜ := by
      rw [← inter_union_distrib_left, ← preimage_union,
        show W ∪ closure Wᶜ = univ from
          eq_univ_of_forall fun x => (em (x ∈ W)).imp id fun hx => subset_closure hx,
        preimage_univ, inter_univ]
    rw [hcov]
    exact h₁.union_of_isClosed h₂ (hf.preimage_isClosed_of_isClosed isClosed_closedBall hW)
      (hf.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_closure)
  · show f' z ∈ W
    by_cases hzW : f z ∈ W
    · rw [show f' z = f z from if_pos hzW]
      exact hzW
    · rw [show f' z = back z from if_neg hzW]
      exact hSW (e.symm _).2

end Canon

end
